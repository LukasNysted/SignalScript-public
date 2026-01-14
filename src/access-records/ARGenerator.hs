module ARGenerator(generateAccessRecord) where

import AbsSignalScript
import AccessRecord
import Types
import Data.Map (Map)
import Data.Set(Set, singleton, union, empty, foldl)
import qualified Data.Map as Map
import Control.Monad.RWS
import System.Directory (getHomeDirectory)

data DetectedRestrictedAction
    = ReadFile
    | WriteFile
    | SendMsg
    | ReceiveMsg
    | Number Specifier
    deriving (Ord, Eq)

type CG = RWS (Map Id ([IType], IType)) (Set DetectedRestrictedAction) ()

checkExp :: Exp -> CG ()
checkExp exp =
    case exp of
        EOnReceive funExp numberExp -> do
            checkExp funExp
            checkExp numberExp
            case funExp of
                EId id -> do
                    funs <- ask
                    let fun = Map.lookup id funs
                    case fun of
                        Just ([ISignum], _) -> tell $ singleton (Number ReceiveAsMessage)
                        Just ([ISignum, _], _) -> tell $ singleton (Number ReceiveAsMessage)
                        _ -> return ()
                _ -> return ()
            tell $ singleton ReceiveMsg
        ESigNum (PhoneNumber num) ->
            let stripped = filter (/= '\'') num in
            tell $ singleton (Number (Specific stripped))
        EPromptSpec typ ->
            case typ of
                Tsignum -> tell $ singleton (Number UserDefined)
                _ -> return ()
        EReadFile exp typ -> do
            tell $ singleton ReadFile
            case typ of
                Tsignum -> tell $ singleton (Number ReadFromFile)
                _ -> return ()
            checkExp exp
        EFilePath _ -> return ()
        ESome exp -> checkExp exp
        ENone -> return ()
        EOk exp -> checkExp exp
        EBad exp -> checkExp exp
        ETrue -> return ()
        EFalse -> return ()
        EInt _ -> return ()
        EDouble _ -> return ()
        EString _ -> return ()
        ESkip -> return ()
        EId id -> return ()
        EApp exp exps -> do
            checkExp exp
            mapM_ checkExp exps
        EOnTimeOut exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EOnTimeOutArgs exp1 exp2 exps -> do
            checkExp exp1
            checkExp exp2
        EPrompt -> return ()
        ETuple exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EList exps ->
            mapM_ checkExp exps
        EIndex exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EFst exp -> checkExp exp
        ESnd exp -> checkExp exp
        ELen exp -> checkExp exp
        EIsEmpty exp -> checkExp exp
        EHead exp -> checkExp exp
        ETail exp -> checkExp exp
        ELast exp -> checkExp exp
        EInitList exp -> checkExp exp
        EReverse exp -> checkExp exp
        ERemove exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EIsSome exp -> checkExp exp
        EIsNone exp -> checkExp exp
        EGetOpt exp -> checkExp exp
        EMatchOpt exp1 exp2 exp3 -> do
            checkExp exp1
            checkExp exp2
            checkExp exp3
        EIsOk exp -> checkExp exp
        EIsBad exp -> checkExp exp
        EGetRes exp -> checkExp exp
        EGetErr exp -> checkExp exp
        EMatchRes exp1 exp2 exp3 -> do
            checkExp exp1
            checkExp exp2
            checkExp exp3
        EPIncr exp -> checkExp exp
        EPDecr exp -> checkExp exp
        EIncr exp -> checkExp exp
        EDecr exp -> checkExp exp
        ETimes exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EDiv exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EPlus exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EMinus exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EConcat exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        ECons exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        ELt exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EGt exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        ELtEq exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EGtEq exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EEq exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        ENEq exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EAnd exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
        EOr exp1 exp2 -> do
            checkExp exp1
            checkExp exp2

checkStmt :: Stmt -> CG ()
checkStmt stmt =
    case stmt of
        SExp exp -> checkExp exp
        SInit type_ id exp -> checkExp exp
        SReturn exp -> checkExp exp
        SWhile exp stmt -> do
            checkExp exp
            checkStmt stmt
        SBlock stmts -> mapM_ checkStmt stmts
        SIfElse exp stmt1 stmt2 -> do
            checkExp exp
            checkStmt stmt1
            checkStmt stmt2
        SSend exp1 exp2 -> do
            checkExp exp1
            checkExp exp2
            tell $ singleton SendMsg
        SPrint exp -> checkExp exp
        SPrintln exp -> checkExp exp
        SRemoveHandler exp -> checkExp exp
        SRef exp -> checkExp exp
        SUnref exp -> checkExp exp
        SWriteFile exp1 exp2 -> do
            tell $ singleton WriteFile
            checkExp exp1
            checkExp exp2
        SAssign exp1 exp2 -> do
            checkExp exp1
            checkExp exp2

checkBlock :: [Stmt] -> CG ()
checkBlock stmts = do
    mapM_ (\stmt -> do
            checkStmt stmt
        ) stmts

generateAccessRecord :: Program -> Map Id ([IType], IType) -> IO (Maybe AccessRecord)
generateAccessRecord (PDefs gvars gfuns) functionMap = do
    let initDetections =
            Prelude.foldl (\detections (GInit _ _ exp) ->
                let (_, newDetections) = execRWS (checkExp exp) functionMap ()
                in union detections newDetections
            ) empty gvars
    let detections =
            Prelude.foldl (\detections (GFun _ _ _ body) ->
                    let (_, newDetections) = execRWS (checkBlock body) functionMap ()
                    in union detections newDetections
                ) initDetections gfuns

    let unacceptedAccessRecord =
            Data.Set.foldl (\accRecord detection ->
                case detection of
                    ReadFile -> accRecord {readFrom = Just ""}
                    WriteFile -> accRecord {writeTo = Just ""}
                    SendMsg -> accRecord {sendTo = True}
                    ReceiveMsg -> accRecord {receiveFrom = True}
                    Number specifier ->
                        case okNumbers accRecord of
                            Nothing -> accRecord {okNumbers = Just [specifier]}
                            Just specs -> accRecord {okNumbers = Just (specs ++ [specifier])}
            ) emptyAccessRecord detections
    if unacceptedAccessRecord == emptyAccessRecord then  do
        putStrLn "Program does not require any access rights."
        print unacceptedAccessRecord
        return $ Just unacceptedAccessRecord
    else do
        let readChecked =
                case readFrom unacceptedAccessRecord of
                    Nothing -> return unacceptedAccessRecord
                    Just _ -> do
                        putStrLn "Program needs reading rights. Please specify path:"
                        path <- getLine
                        home <- getHomeDirectory
                        return $ unacceptedAccessRecord {readFrom = Just (home ++ "/" ++ path)}
        let writeChecked = do
                readChecked' <- readChecked
                case writeTo readChecked' of
                    Nothing -> return readChecked'
                    Just _ -> do
                        putStrLn "Program needs writing rights. Please specify path:"
                        path <- getLine
                        home <- getHomeDirectory
                        return $ readChecked' {writeTo = Just (home ++ "/" ++ path)}
        writeChecked' <- writeChecked
        case (sendTo writeChecked', receiveFrom writeChecked') of
            (False, False) -> return ()
            (True, False) -> do
                let (Just nums) = okNumbers writeChecked'
                putStrLn $ "Program needs sending rights to the following numbers: " ++ show nums
            (False, True) -> do
                let (Just nums) = okNumbers writeChecked'
                putStrLn $ "Program needs receiving rights to the following numbers: " ++ show nums
            (True, True) -> do
                let (Just nums) = okNumbers writeChecked'
                putStrLn $ "Program needs sending and receiving rights to the following numbers: " ++ show nums

        putStrLn "Access rights for the program is: "
        prettyPrint writeChecked'
        putStrLn "do you accept?(y/n):"
        getAnswerLoop writeChecked'

        where
            getAnswerLoop :: AccessRecord -> IO (Maybe AccessRecord)
            getAnswerLoop accessRecord = do
                answer <- getChar
                if answer == 'y' || answer == 'Y' then
                    return $ Just accessRecord
                else if answer == 'n' || answer == 'N' then
                    return Nothing
                else do
                    putStrLn "Please only input y (yes) or n (no)."
                    getAnswerLoop accessRecord
