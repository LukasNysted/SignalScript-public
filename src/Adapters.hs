{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use newtype instead of data" #-}
module Adapters (
    Adapter(..),
    createTerminalAdapter,
    createSignalAdapter,
    SignalConfig(..),
    AdapterEnv(..)
    ) where

import Types
import System.IO
import qualified Data.ByteString.Char8 as BC
import Network.HTTP.Simple
import Data.Aeson ((.:), (.:?), (.=), FromJSON(..), ToJSON(..), Value(..), Object)
import qualified Data.Aeson as JSON
import Data.Text (Text)
import Control.Exception (try)
import qualified Data.Text as Text
import Network.HTTP.Types.Header (hContentType)
import AbsSignalScript (PhoneNumber)

-- Generic adapter type
data Adapter = Adapter
    { adapterSend :: String -> [String] -> IO ()
    , adapterReceive :: IO (Maybe (String, String))  -- Returns Nothing when no message is available
    }

-- Environment for the interpreter
data AdapterEnv = AdapterEnv
    { envSend :: Types.Value -> IO ()
    , envReceive :: IO (Maybe Types.Value)
    }

-- Terminal adapter implementation
createTerminalAdapter :: Adapter
createTerminalAdapter = do
    Adapter
        { adapterSend = \ msg _ -> putStrLn msg
        , adapterReceive = do
            hSetBuffering stdin NoBuffering
            ready <- hReady stdin
            if ready then do
                received <- getLine
                return $ Just (received, "+0")
            else return Nothing
        }

-- Signal adapter implementation
data SignalConfig = SignalConfig
    { signalUrl :: String
    , sender :: String
    }

-- Signal message types
data SignalMessage = SignalMessage
    { messageContent :: Text
    , messageNumber :: Text
    , messageRecipients :: [Text]
    }

instance ToJSON SignalMessage where
    toJSON msg = JSON.object
        [ "message" .= messageContent msg
        , "number" .= messageNumber msg
        , "recipients" .= messageRecipients msg
        ]

-- Signal API response types
data SentMessage = SentMessage
    { sentMessage :: Text
    } deriving (Show)

instance FromJSON SentMessage where
    parseJSON = JSON.withObject "SentMessage" $ \v -> SentMessage
        <$> v .: "message"

data SyncMessage = SyncMessage
    { syncSentMessage :: Maybe SentMessage
    } deriving (Show)

instance FromJSON SyncMessage where
    parseJSON = JSON.withObject "SyncMessage" $ \v -> SyncMessage
        <$> v .:? "sentMessage"

data DataMessage = DataMessage
    { dataMessage :: Maybe Text
    } deriving (Show)

instance FromJSON DataMessage where
    parseJSON = JSON.withObject "DataMessage" $ \v -> DataMessage
        <$> v .:? "message"

data Envelope = Envelope
    { envelopeSource ::  Maybe Text
    , envelopeSyncMessage :: Maybe SyncMessage
    , envelopeDataMessage :: Maybe DataMessage
    } deriving (Show)

instance FromJSON Envelope where
    parseJSON = JSON.withObject "Envelope" $ \v -> Envelope
        <$> v .:? "source"
        <*> v .:? "syncMessage"
        <*> v .:? "dataMessage"

data SignalResponse = SignalResponse
    { responseAccount :: Text
    , responseEnvelope :: Envelope
    , responseException :: Maybe JSON.Value
    } deriving (Show)

instance FromJSON SignalResponse where
    parseJSON = JSON.withObject "SignalResponse" $ \v -> SignalResponse
        <$> v .: "account"
        <*> v .: "envelope"
        <*> v .:? "exception"

createSignalAdapter :: SignalConfig -> Adapter
createSignalAdapter config = do
    let sendMessage msg toNum = do
            let request = setRequestMethod (BC.pack "POST")
                       $ setRequestHeader hContentType [BC.pack "application/json; charset=utf-8"]
                       $ setRequestBodyJSON (SignalMessage
                            { messageContent = Text.pack msg
                            , messageNumber = Text.pack $ sender config
                            , messageRecipients = map Text.pack toNum
                            })
                       $ setRequestIgnoreStatus
                       $ parseRequest_ (signalUrl config ++ "/v2/send")
            result <- try (httpNoBody request) :: IO (Either HttpException (Response ()))
            case result of
                Left e  -> putStrLn ("Signal send failed: " ++ show e)
                Right r -> return ()

    let findMsg response = 
            case response of
                [] -> Nothing
                msg:rest 
                    | responseException msg /= Nothing ->
                        Just ("Message could not be decrypted", "system")

                    | otherwise -> 
                        let envelope = responseEnvelope msg
                        in case envelopeDataMessage envelope >>= dataMessage of
                            Just txt ->
                                case envelopeSource envelope of
                                    Just src -> Just (txt, src)
                                    Nothing  -> findMsg rest   -- invalid sender
                            Nothing ->
                                case envelopeSyncMessage envelope >>= syncSentMessage of
                                    Just sent ->
                                        case envelopeSource envelope of
                                            Just src -> Just (sentMessage sent, src)
                                            Nothing  -> findMsg rest
                                    Nothing -> findMsg rest
    let receiveMessage = do
            let request = parseRequest_ $ signalUrl config ++ "/v1/receive/" ++ sender config
            resp <- httpBS request
            case JSON.eitherDecodeStrict (getResponseBody resp) of
                Left _ -> return Nothing
                Right response ->
                    case findMsg response of
                        Just (text, num) -> return $ Just (Text.unpack text, Text.unpack num)
                        Nothing -> return Nothing

    Adapter
        { adapterSend = sendMessage
        , adapterReceive = receiveMessage
        }