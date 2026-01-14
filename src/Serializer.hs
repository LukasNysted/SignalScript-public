{-# LANGUAGE OverloadedStrings #-}

module Serializer
    ( encodeValue
    , decodeAeson
    , aesonToValue
    ) where

import AbsSignalScript
import Types
import qualified Data.Aeson as A
import Data.Aeson ((.=))
import qualified Data.Aeson.KeyMap as KM
import qualified Data.Aeson.Key as K
import qualified Data.Vector as V
import qualified Data.ByteString.Lazy.Char8 as BL
import qualified Data.Text as T
import Data.Char (isDigit)
import Data.Scientific (toRealFloat, floatingOrInteger, fromFloatDigits)
import Control.Monad (forM)
import ErrM
import AccessRecord (Specifier(..))
import Text.Regex.TDFA ((=~))


encodeSpecifier :: Specifier -> A.Value
encodeSpecifier (Specific s) = A.String ("(Specific " <> T.pack s <> ")")
encodeSpecifier UserDefined = A.String "(UserDefined)"
encodeSpecifier ReadFromFile = A.String "(ReadFromFile)"
encodeSpecifier ReceiveAsMessage = A.String "(ReceiveAsMessage)"

decodeSpecifier :: A.Value -> Err Specifier
decodeSpecifier (A.String s) =
    case s of
        "(UserDefined)" -> Ok UserDefined
        "(ReadFromFile)" -> Ok ReadFromFile
        "(ReceiveAsMessage)" -> Ok ReceiveAsMessage
        _ -> if "(Specific " `T.isPrefixOf` s && T.isSuffixOf ")" s
                then Ok $ Specific (T.unpack $ T.dropEnd 1 $ T.drop 10 s)
                else Bad "Invalid Specifier string"
decodeSpecifier _ = Bad "Expected a JSON string for Specifier"

-- | Encode a SignalScript Value to a JSON string envelope.
encodeValue :: Value -> Either String String
encodeValue val =
    case val of
        VBool b -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IBool, "value" .= b]
        VInt n -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IInt, "value" .= n]
        VDouble d -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IDouble, "value" .= d]
        VString s -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IString, "value" .= s]
        VVoid -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IVoid, "value" .= (A.Null :: A.Value)]
        VFun _ -> Bad "Cannot serialize function values"
        VList vals ->
            -- allow nested lists by converting elements recursively; fail if any element is unserializable
            case mapM valueToAeson vals of
                Bad err -> Bad err
                Ok aesVals -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= ("IList" :: String), "value" .= aesVals]
        VHandlerId (HandlerId n) -> Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IEventHandler, "value" .= n]
        VTuple (val1, val2) ->
            let typ1 = toType val1
                typ2 = toType val2
                typ = ITuple typ1 typ2
                val = A.Array $ V.fromList [case valueToAeson val1 of
                                                Bad err -> A.Null  -- should not happen
                                                Ok v -> v,
                                            case valueToAeson val2 of
                                                Bad err -> A.Null  -- should not happen
                                                Ok v -> v]
            in
            Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show typ, "value" .= val]
        VSigNum (PhoneNumber number, specifier) ->
            let val = A.Array $ V.fromList [A.String (T.pack number), encodeSpecifier specifier] in
            Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show ISignum, "value" .= val]
        VFilePath (FilePath path) ->
            Ok $ BL.unpack $ A.encode $ A.object ["_type" .= show IFilePath, "value" .= path]
        VSome v -> do
            let innerType = toType v
            aes <- valueToAeson v
            Ok $ BL.unpack $ A.encode $ A.object [ "_type" .= show (IOption innerType), "value" .= aes]
        VNone ->
            Ok $ BL.unpack $ A.encode $ A.object [ "_type" .= show (IOption IWildcard), "value" .= (A.Null :: A.Value)]
        VOk v -> do
            let innerType = toType v
            aes <- valueToAeson v
            Ok $ BL.unpack $ A.encode $ A.object [ "_type" .= show (IResult innerType), "value" .= aes]
        VBad str ->
            Ok $ BL.unpack $ A.encode $ A.object [ "_type" .= show (IResult IWildcard), "value" .= str]

    where
        valueToAeson :: Value -> Err A.Value
        valueToAeson (VBool b) = Ok $ A.Bool b
        valueToAeson (VInt n) = Ok $ A.Number (fromInteger n)
        valueToAeson (VDouble d) = Ok $ A.Number (fromFloatDigits d)
        valueToAeson (VString s) = Ok $ A.String (T.pack s)
        valueToAeson VVoid = Ok A.Null
        valueToAeson (VHandlerId (HandlerId n)) = Ok $ A.Number (fromInteger n)
        valueToAeson (VFun _) = Bad "Cannot serialize function values"
        valueToAeson (VList xs) =
            case mapM valueToAeson xs of
                Bad err -> Bad err
                Ok aesElems -> Ok $ A.Array (V.fromList aesElems)
        valueToAeson (VTuple (v1, v2)) = do
            aesV1 <- valueToAeson v1
            aesV2 <- valueToAeson v2
            Ok $ A.Array (V.fromList [aesV1, aesV2])
        valueToAeson (VSigNum (PhoneNumber number, specifier)) =
            Ok $ A.Array (V.fromList [A.String (T.pack number), encodeSpecifier specifier])
        valueToAeson (VFilePath (FilePath path)) = Ok $ A.String (T.pack path)
        valueToAeson (VSome v) = valueToAeson v
        valueToAeson VNone = Ok A.Null
        valueToAeson (VOk v) = valueToAeson v
        valueToAeson (VBad err) = Ok $ A.String (T.pack err)



-- | Decode raw JSON text into an Aeson Value. This does not yet map into
-- the SignalScript Value type because the type information is needed from
-- the handler's expected parameter type.
decodeAeson :: String -> Err Value
decodeAeson txt =
    case A.eitherDecode (BL.pack txt) of
        Bad err -> Bad err
        Ok v ->
            aesonToValue v


-- | Convert an Aeson Value (typically the parsed envelope or raw JSON) into
-- a SignalScript 'Value'. If the structure does not match the expected type,
-- an error is returned.
aesonToValue :: A.Value -> Err Value
aesonToValue (A.Object obj) = do
    -- Expect an envelope with "_type" and "value" keys.
    case (KM.lookup (K.fromString "_type") obj, KM.lookup (K.fromString "value") obj) of
        (Just (A.String t), Just v) ->
            let expectedType = read (T.unpack t) :: IType in
            aesonToValueHelper v expectedType
        _ -> Bad $ "Expected JSON object with '_type' and 'value' keys for decoding. Got: " ++ show obj

aesonToValue v = Bad $ "Expected JSON object for decoding, got: " ++ show v


-- Top-level helper to avoid nested-scope issues
aesonToValueHelper :: A.Value -> IType -> Err Value
aesonToValueHelper (A.Bool b) IBool = Ok $ VBool b
aesonToValueHelper (A.Number s) IInt =
    case (floatingOrInteger s :: Either Double Integer) of
        Ok i -> Ok $ VInt i
        Bad _ -> Bad "Expected integer but got floating number"
aesonToValueHelper (A.Number s) IDouble = Ok $ VDouble (toRealFloat s)
aesonToValueHelper (A.String t) IString = Ok $ VString (T.unpack t)
aesonToValueHelper (A.String t) ISignum = do
    phone <- parsePhoneNumber (T.unpack t)
    Ok $ VSigNum (PhoneNumber phone, Unspecified)
aesonToValueHelper (A.Array arr) ISignum = do
    if V.length arr /= 2 then
        Bad "Too many elements for decoding signums."
    else do
        let (A.String t) = arr V.! 0
        number <- parsePhoneNumber (T.unpack t)
        specifier <- decodeSpecifier (arr V.! 1)
        Ok $ VSigNum (PhoneNumber number, specifier)
aesonToValueHelper (A.String t) IFilePath = do
    filePath <- parseFilePath (T.unpack t)
    Ok $ VFilePath (FilePath filePath)
aesonToValueHelper A.Null IVoid = Ok VVoid
aesonToValueHelper (A.Array arr) (IList innerType) =
    -- recursively convert array elements into nested lists according to innerType
    case mapM (`aesonElementToValueHelper` innerType) (V.toList arr) of
        Bad err -> Bad err
        Ok xs -> Ok $ VList xs
aesonToValueHelper (A.Number s) IEventHandler =
    case (floatingOrInteger s :: Either Double Integer) of
        Ok i -> Ok $ VHandlerId (HandlerId i)
        Bad _ -> Bad "HandlerId must be integer"
aesonToValueHelper (A.Array arr) (ITuple type1 type2) =
    if V.length arr /= 2 then
        Bad "Expected array of length 2 for tuple"
    else do
        val1 <- aesonElementToValueHelper (arr V.! 0) type1
        val2 <- aesonElementToValueHelper (arr V.! 1) type2
        Ok $ VTuple (val1, val2)
aesonToValueHelper A.Null (IOption _) = Ok VNone
aesonToValueHelper v (IOption innerType) = do
    innerVal <- aesonElementToValueHelper v innerType
    Ok $ VSome innerVal
aesonToValueHelper (A.String err) (IResult IWildcard) = Ok $ VBad (T.unpack err)
aesonToValueHelper v (IResult innerType) = do 
    innerVal <- aesonElementToValueHelper v innerType
    Ok $ VOk innerVal
aesonToValueHelper _ expected = Bad $ "JSON value does not match expected type: " ++ show expected


aesonElementToValueHelper :: A.Value -> IType -> Err Value
aesonElementToValueHelper (A.Bool b) IBool = Ok $ VBool b
aesonElementToValueHelper (A.Number s) IInt =
    case (floatingOrInteger s :: Either Double Integer) of
        Ok i -> Ok $ VInt i
        Bad _ -> Bad "Expected integer in list element but got floating number"
aesonElementToValueHelper (A.Number s) IDouble = Ok $ VDouble (toRealFloat s)
aesonElementToValueHelper (A.String t) IString = Ok $ VString (T.unpack t)
aesonElementToValueHelper (A.String t) ISignum = do
    phone <- parsePhoneNumber (T.unpack t)
    Ok $ VSigNum (PhoneNumber phone, Unspecified)
aesonElementToValueHelper (A.Array arr) ISignum = do
    if V.length arr /= 2 then
        Bad "Too many elements for decoding signums."
    else do
        let (A.String t) = arr V.! 0
        number <- parsePhoneNumber (T.unpack t)
        specifier <- decodeSpecifier (arr V.! 1)
        Ok $ VSigNum (PhoneNumber number, specifier)
aesonElementToValueHelper (A.String t) IFilePath = do
    filePath <- parseFilePath (T.unpack t)
    Ok $ VFilePath (FilePath filePath)
aesonElementToValueHelper A.Null IVoid = Ok VVoid
aesonElementToValueHelper (A.Number s) IEventHandler =
    case (floatingOrInteger s :: Either Double Integer) of
        Ok i -> Ok $ VHandlerId (HandlerId i)
        Bad _ -> Bad "Expected integer handler id"
aesonElementToValueHelper (A.Array arr) (IList innerType) =
    case mapM (`aesonElementToValueHelper` innerType) (V.toList arr) of
        Bad err -> Bad err
        Ok xs -> Ok $ VList xs
aesonElementToValueHelper (A.Array arr) (ITuple type1 type2) =
    if V.length arr /= 2 then
        Bad "Expected array of length 2 for tuple element"
    else do
        val1 <- aesonElementToValueHelper (arr V.! 0) type1
        val2 <- aesonElementToValueHelper (arr V.! 1) type2
        Ok $ VTuple (val1, val2)
aesonElementToValueHelper A.Null (IOption _) = Ok VNone
aesonElementToValueHelper v (IOption innerType) = do
    innerVal <- aesonElementToValueHelper v innerType
    Ok $ VSome innerVal
aesonElementToValueHelper (A.String err) (IResult IWildcard) = Ok $ VBad (T.unpack err)
aesonElementToValueHelper v (IResult innerType) = do 
    innerVal <- aesonElementToValueHelper v innerType
    Ok $ VOk innerVal
aesonElementToValueHelper _ expected = Bad $ "List element does not match expected type: " ++ show expected

parsePhoneNumber :: String -> Err String
parsePhoneNumber raw =
    case raw of
        ('+':digits)
            | not (null digits) && all isDigit digits -> Ok raw
        _ -> Bad "Phone numbers must start with '+' followed by digits"

parseFilePath :: String -> Err String
parseFilePath raw =
    if raw =~ filePathRegex
        then Ok raw
        else Bad "Invalid file path"
  where
    filePathRegex :: String
    filePathRegex = "^/\\.?[-_A-Za-z0-9]+(\\.[-_A-Za-z0-9]+)*(\\/\\.?[-_A-Za-z0-9]+(\\.[-_A-Za-z0-9]+)*)*$"
