{-# LANGUAGE DeriveGeneric #-}
module AccessRecord where

import Control.Monad.Except(Except, throwError)
import GHC.Generics (Generic)
import Data.Aeson (ToJSON, FromJSON, encode, eitherDecode)
import qualified Data.ByteString.Lazy(writeFile, readFile)
import AbsSignalScript (PhoneNumber(..), FilePath(..))
import Data.Maybe (fromMaybe) 
import Data.List (stripPrefix)

type TaggedSigNum = (PhoneNumber, Specifier)

data Specifier
    = Specific String
    | UserDefined
    | ReadFromFile
    | ReceiveAsMessage
    | Unspecified
    deriving (Ord, Eq, Show, Generic)

data CheckedValue
    = CheckedPath String
    | CheckedNumbers [PhoneNumber]

instance ToJSON Specifier
instance FromJSON Specifier

data RestrictedAction
    = ReadFrom AbsSignalScript.FilePath
    | WriteTo AbsSignalScript.FilePath
    | SendTo [TaggedSigNum]
    | ReceiveFrom TaggedSigNum

data AccessRecord = AccessRecord
    { readFrom    :: Maybe String
    , writeTo     :: Maybe String
    , sendTo      :: Bool
    , receiveFrom :: Bool
    , okNumbers   :: Maybe [Specifier]
    }
    deriving (Eq, Show, Generic)

instance ToJSON AccessRecord
instance FromJSON AccessRecord

saveAccessRecordJSON :: Prelude.FilePath -> AccessRecord -> IO ()
saveAccessRecordJSON fp c = Data.ByteString.Lazy.writeFile fp (encode c)

loadAccessRecordJSON :: Prelude.FilePath -> IO (Either String AccessRecord)
loadAccessRecordJSON fp = eitherDecode <$> Data.ByteString.Lazy.readFile fp

emptyAccessRecord :: AccessRecord
emptyAccessRecord = AccessRecord
    { readFrom = Nothing
    , writeTo = Nothing
    , sendTo = False
    , receiveFrom = False
    , okNumbers = Nothing
    }

prettyStr :: Specifier -> String
prettyStr specifier =
    case specifier of
        Specific str -> "Specifically " ++ str
        UserDefined -> "Supplied by user while running program"
        ReadFromFile -> "Read from file while running program"
        ReceiveAsMessage -> "Received as a message while running program"

prettyPrint :: AccessRecord -> IO()
prettyPrint accessRecord = do
    let readFromStr =
            case readFrom accessRecord of
                Nothing -> "Program cannot read any files"
                Just p -> "Program can read (and search deeper) from: " ++ p
    let writeToStr =
            case writeTo accessRecord of
                Nothing -> "Program cannot write to any files"
                Just p -> "Program can write to files (and go deeper) at: " ++ p
    let commStr =
            case okNumbers accessRecord of
                Nothing -> "Program cannot communicate over signal"
                Just nums ->
                    let numsStr = foldl (\acc num -> acc ++ "\n- " ++ prettyStr num) "" nums in
                    case (sendTo accessRecord, receiveFrom accessRecord) of
                        (True, True) ->
                            "Program can communicate (both send and receive) with numbers that are:\n"
                            ++ numsStr
                        (True, False) ->
                            "Program cannot receive any messages, but can send to numbers that are:\n"
                            ++ numsStr
                        (False, True) ->
                            "Program cannot send any messages, but can receive from numbers that are:\n"
                            ++ numsStr
                        (False, False) ->
                            "Program cannot communicate over signal"


    putStrLn "-------------"
    putStrLn readFromStr
    putStrLn writeToStr
    putStrLn commStr
    putStrLn "-------------"

checkAllowedNums :: Maybe [Specifier] -> [TaggedSigNum] -> String -> Either String ()
checkAllowedNums allowed actual errMsg =
    case allowed of
                Nothing -> throwError "No capabilty for communication with any numbers in wallet."
                Just allowedNums ->
                    let actualSpecifiers = map snd actual
                        allowed = foldl (\b num -> elem num allowedNums || b) False actualSpecifiers
                    in
                        if allowed
                            then return ()
                            else
                                let numsStrInterim = foldl (\str (PhoneNumber num, spec) -> str ++ ", " ++ num ++ "(" ++ prettyStr spec ++ ")") "" actual
                                    numsStr =
                                        Data.Maybe.fromMaybe numsStrInterim (stripPrefix ", " numsStrInterim)
                                in throwError (errMsg ++ "\nSpecifically: " ++ numsStr)

checkAccess :: AccessRecord -> RestrictedAction -> Either String CheckedValue
checkAccess accessRecord action =
    case action of
        ReadFrom (FilePath path) ->
            case readFrom accessRecord of
                Nothing -> throwError "No capabilty for reading from files in access record."
                Just basePath -> return (CheckedPath (basePath ++ path))
        WriteTo (FilePath path) ->
            case writeTo accessRecord of
                Nothing -> throwError "No capabilty for writing to files in access record."
                Just basePath -> return (CheckedPath (basePath ++ path))
        SendTo numbers ->
            if sendTo accessRecord then do
                checkAllowedNums (okNumbers accessRecord) numbers "Trying to send to number(s) not allowed by access record."
                return (CheckedNumbers (map fst numbers))
            else
                throwError "No capabilty for sending any messages in access record."
        ReceiveFrom number ->
            if receiveFrom accessRecord then do
                checkAllowedNums (okNumbers accessRecord) [number] "Trying to receive from number(s) not allowed by access record."
                let (num, _) = number
                return (CheckedNumbers [num])
            else
                throwError "No capabilty for receiving any messages in access record."



