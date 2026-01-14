module SignalScript(signalScriptRun, signalScriptCheck, signalScriptCheckAndSec, signalScriptRemoveAR, signalScriptShowAR) where

import Prelude hiding (catch)
import ErrM
import ParSignalScript
import TypeChecker (typecheck)
import System.Exit
import Interpreter (interpret)
import AbsSignalScript(Program, Id)
import Adapters(Adapter)
import ARGenerator(generateAccessRecord)
import AccessRecord(AccessRecord, saveAccessRecordJSON, loadAccessRecordJSON, prettyPrint)
import System.Directory (doesFileExist, removeFile)
import System.FilePath (takeFileName, takeDirectory)
import Authentication(hashProgram, hmacToHexString)
import Data.Map (Map)
import Types(IType)
import Control.Exception
import System.IO.Error hiding (catch)


parseProg :: String -> IO Program
parseProg progStr =
    case pProgram (myLexer progStr) of
    Bad err -> do
        putStrLn "SYNTAX ERROR"
        putStrLn err
        exitFailure
    Ok tree ->
        return tree

checkProg :: Program -> IO (Map Id ([IType], IType))
checkProg prog =
    case typecheck prog of
        Bad err -> do
            putStrLn "TYPE ERROR"
            putStrLn err
            exitFailure
        Ok funMap ->
            return funMap

secureProg :: Program -> Map Id ([IType], IType) -> Either AccessRecord FilePath -> IO AccessRecord
secureProg prog funMap accessRecOrPath =
    case accessRecOrPath of
        Left accessRecord ->
            return accessRecord
        Right accessRecPath -> do
            maybeAR <- generateAccessRecord prog funMap
            case maybeAR of
                Nothing -> do
                    putStrLn "ACCESS RECORD ERROR"
                    putStrLn "Access record for program not accepted by user."
                    exitFailure
                Just accessRecord -> do
                    let accessRecFileName = takeFileName accessRecPath
                        accessRecDir = takeDirectory accessRecPath
                    putStrLn $ "Saving \'" ++ accessRecFileName ++ "\' at " ++ accessRecDir
                    saveAccessRecordJSON accessRecPath accessRecord
                    return accessRecord

runProg :: Adapter -> Program -> AccessRecord -> IO()
runProg adapter program accessRecord = do
    interpRes <- interpret adapter accessRecord program
    case interpRes of
        Bad err -> do
            putStrLn "RUNTIME ERROR"
            putStrLn err
            exitFailure
        Ok res -> do
            pure ()

check :: String -> IO (Program, Map Id ([IType], IType))
check progStr = do
    prog <- parseProg progStr
    funMap <- checkProg prog
    return (prog, funMap)

secure :: String -> Either AccessRecord FilePath -> IO (Program, AccessRecord)
secure progStr accessRecOrPath = do
    (prog, funMap) <- check progStr
    accessRec <- secureProg prog funMap accessRecOrPath
    return (prog, accessRec)

run :: Adapter -> String -> Either AccessRecord FilePath -> IO ()
run adapter progStr accessRecOrPath = do
    (prog, accessRecord) <- secure progStr accessRecOrPath
    runProg adapter prog accessRecord

getAccessRecordPath :: FilePath -> String -> String -> FilePath
getAccessRecordPath accessRecsPath contents secretKey =
    let fileHash = hashProgram secretKey contents
        fileName = hmacToHexString fileHash
    in accessRecsPath ++ "/" ++ fileName ++ ".sigacc"
    

tryValidateAccessRecord :: String -> FilePath -> String -> IO (Either AccessRecord FilePath)
tryValidateAccessRecord contents accessRecPath secretKey = do
    let fullARPath = getAccessRecordPath accessRecPath contents secretKey
    accessRecExists <- doesFileExist fullARPath
    if accessRecExists then do
        eitherAccessRec <- loadAccessRecordJSON fullARPath
        case eitherAccessRec of
            Left err -> do
                putStrLn "Invalid access record" -- Access record exists but couldn't decode.
                exitFailure
            Right accessRecord -> do
                return (Left accessRecord)
    else do
        return (Right fullARPath)

signalScriptRun :: Adapter -> FilePath -> FilePath -> String -> IO ()
signalScriptRun adapter progPath accessRecPath secretKey = do
    contents <- Prelude.readFile progPath
    accessRecOrPath <- tryValidateAccessRecord contents accessRecPath secretKey
    run adapter contents accessRecOrPath

signalScriptCheck :: FilePath -> IO ()
signalScriptCheck progPath  = do
    contents <- Prelude.readFile progPath
    check contents
    return ()

signalScriptCheckAndSec :: FilePath -> FilePath -> String -> IO ()
signalScriptCheckAndSec progPath accessRecPath secretKey = do
    contents <- Prelude.readFile progPath
    accessRecOrPath <- tryValidateAccessRecord contents accessRecPath secretKey
    secure contents accessRecOrPath
    return ()

signalScriptShowAR :: FilePath -> FilePath -> String -> IO ()
signalScriptShowAR progPath accessRecPath secretKey = do
    contents <- Prelude.readFile progPath
    accessRecOrPath <- tryValidateAccessRecord contents accessRecPath secretKey
    case accessRecOrPath of
        Left ar -> 
            prettyPrint ar 
        Right _ -> 
            putStrLn "No access record found for program."

signalScriptRemoveAR :: FilePath -> FilePath -> String -> IO ()
signalScriptRemoveAR progPath accessRecPath secretKey = do
    contents <- Prelude.readFile progPath
    accessRecOrPath <- tryValidateAccessRecord contents accessRecPath secretKey
    case accessRecOrPath of
        Left ar -> do
            let fullARPath = getAccessRecordPath accessRecPath contents secretKey
            removeFile fullARPath `catch` handleExists
                where handleExists e
                        | isDoesNotExistError e = return ()
                        | otherwise = throwIO e
        Right _ -> 
            putStrLn "No access record found for program."
