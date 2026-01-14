{-# LANGUAGE DeriveGeneric #-}
module Main where

import System.Environment (getArgs)
import SignalScript (signalScriptRun, signalScriptCheck, signalScriptCheckAndSec, signalScriptShowAR, signalScriptRemoveAR)
import System.IO (hSetBuffering, BufferMode(LineBuffering, NoBuffering), stdout, stderr)
import Adapters
import Data.Aeson
import qualified Data.ByteString.Lazy as BL
import GHC.Generics
import System.Directory (doesFileExist)
import Authentication (generateSecretKey)

data Config = Config
  { user                  :: String
  , access_record_storage :: String
  , signal_api            :: String
  , secret_key            :: String
  } deriving (Show, Generic)

instance FromJSON Config
instance ToJSON Config

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  hSetBuffering stderr LineBuffering
  args <- getArgs

  configExists <- doesFileExist "src/config.json"
  
  if configExists then do
    contents <- BL.readFile "src/config.json"
    let maybeConfig = decode contents :: Maybe Config
    case maybeConfig of 
      Just config -> do
        let signalConfig = SignalConfig
              { signalUrl = signal_api config
              , sender = user config
              }
            accessRecordPath = access_record_storage config
            secretKey = secret_key config
        case args of
          [filePath] -> signalScriptRun (createSignalAdapter signalConfig) filePath accessRecordPath secretKey -- Use signal adapter, with access record.
          [filePath, "--test"] -> signalScriptRun createTerminalAdapter filePath accessRecordPath secretKey -- Use terminal adapter, with access record.
          [filePath, "--check"] -> signalScriptCheck filePath  -- Only typechecking.
          [filePath, "--check-gen"] -> signalScriptCheckAndSec filePath accessRecordPath secretKey -- Typechecking + generate access record.
          [filePath, "--show-access"] -> signalScriptShowAR filePath accessRecordPath secretKey -- Only display access record for program.
          [filePath, "--remove-access"] -> signalScriptRemoveAR filePath accessRecordPath secretKey -- Delete access record for program.
          _ -> putStrLn "Usage: ./SignalScript <file-path> [--test | --check]"
  else do 
    putStrLn "In order to run any SignalScript programs (.sigs), some configurations are needed."
    putStrLn "Where is the Signal API running (usually at http://localhost:8080): "
    apiPath <- getLine
    putStrLn "What is the number you have connect the signal API to: "
    userNumber <- getLine
    putStrLn "Where can SignalScript store access records for programs: "
    accessRecordPath <- getLine 
    putStrLn "Generating secret key for access record authentication..."
    secretkey <- generateSecretKey
    let config = Config
          {signal_api = apiPath
          ,user = userNumber 
          ,access_record_storage = accessRecordPath
          ,secret_key = secretkey
          }
    BL.writeFile "src/config.json" (encode config)


