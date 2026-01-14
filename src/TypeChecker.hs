module TypeChecker (typecheck) where

  import AbsSignalScript
  import Data.Map (Map)
  import qualified Data.Map as Map
  import ErrM
  import PrintSignalScript (printTree)
  import Control.Monad (foldM)
  import Control.Monad.RWS
  import Types(IType(..), elaborateType)

  data EventHandler =
      Receive Id [IType] IType
      deriving (Eq)

  newtype HandlerId = HandlerId Integer
    deriving (Eq, Ord)
  type Env = (Sig, Context)
  type Sig = Map Id ([IType], IType)
  type Context = (Stack, ContextMap)
  type Stack = [ContextMap]
  type ContextMap = Map Id IType
  type TC = RWST Sig () Context Err

  lookupVar :: Id -> TC IType
  lookupVar id = do
    ctx <- get
    case ctx of
      (c:cs, globalCtx) ->
        case Map.lookup id c of
            Just t  -> return t
            Nothing -> do
              put (cs, globalCtx)
              res <- lookupVar id
              put ctx
              return res
      ([], globalContext) ->
        case Map.lookup id globalContext of
          Just t -> return t
          Nothing -> lift $ Bad "Variable not found"

  lookupFun :: Id -> TC ([IType], IType)
  lookupFun id = do
    sig <- ask
    case Map.lookup id sig of
        Just t  -> return t
        Nothing -> lift $ Bad $ "Function: " ++ show id ++ " not found"

  updateVar :: Id -> IType -> TC ()
  updateVar id t = do
    ctx <- get
    case ctx of
      (c:cs, globalContext) ->
        put (Map.insert id t c:cs, globalContext)
      ([], globalContext) ->
        put ([], Map.insert id t globalContext)

  newBlock :: TC ()
  newBlock = do
    (ctxStack, globalContext) <- get
    put (Map.empty:ctxStack, globalContext)

  emptyEnv :: (Sig, Context)
  emptyEnv = (Map.empty, ([Map.empty], Map.empty))

  inferArithmBin :: Exp -> Exp -> TC IType
  inferArithmBin a b = do
    typ1 <- inferExp a
    typ2 <- inferExp b
    case (typ1, typ2) of
      (IInt, IInt) -> return IInt
      (IDouble, IDouble) -> return IDouble
      _ -> lift $ Bad "Can only do arithmetic on integers or doubles."

  inferArithmUnary :: Exp -> TC IType
  inferArithmUnary a = do
    typ <- inferExp a
    case typ of
      IInt -> return IInt
      IDouble -> return IDouble
      _ -> lift $ Bad "Can only do arithmetic on integers or doubles."

  inferListElemType :: String -> Exp -> TC IType
  inferListElemType operation exp = do
    list <- inferExp exp
    case list of
      IList typ ->
        return typ
      other ->
        lift $ Bad $ "Trying to apply list operation \"" ++ operation ++ "\" to non-list type: " ++ show other

  inferExp :: Exp -> TC IType
  inferExp exp =
    case exp of
      ETrue -> return IBool
      EFalse -> return IBool
      EInt _ -> return IInt
      EDouble _ -> return IDouble
      EString _ -> return IString
      ESigNum _ -> return ISignum
      EFilePath _ -> return IFilePath
      ESome innerExp -> do
        innerTyp <- inferExp innerExp
        return $ IOption innerTyp
      ENone ->
        return $ IOption IWildcard
      EOk innerExp -> do 
        innerTyp <- inferExp innerExp
        return $ IResult innerTyp
      EBad errExp -> do
        checkExp IString errExp
        return $ IResult IWildcard
      ESkip -> return IVoid
      ELen exp -> do
        _ <- inferListElemType "len" exp
        return IInt
      EIsEmpty exp -> do
        _ <- inferListElemType "isEmpty" exp
        return IBool
      EHead exp ->
        inferListElemType "head" exp
      ETail exp -> do
        elemTyp <- inferListElemType "tail" exp
        return $ IList elemTyp
      ELast exp ->
        inferListElemType "last" exp
      EInitList exp -> do
        elemTyp <- inferListElemType "init" exp
        return $ IList elemTyp
      EReverse exp -> do
        elemTyp <- inferListElemType "reverse" exp
        return $ IList elemTyp
      ERemove exp1 exp2 -> do
        checkExp IInt exp2
        elemTyp <- inferListElemType "remove" exp1
        return $ IList elemTyp
      EId id -> do
          sig <- ask
          ctx <- get
          let attempt = evalRWST (lookupVar id) sig ctx
          case attempt of
            Bad msg -> do
              let attempt2 = evalRWST (lookupFun id) sig ctx
              case attempt2 of
                Bad _ ->
                  lift $ Bad $ show id ++ " has not been defined."
                Ok ((argTyps, retTyp), _) ->
                  return $ IFun argTyps retTyp
            Ok (ty, _) -> return ty
      EApp exp args -> do
        funType <- inferExp exp
        case funType of
          IFun paramTypes retType -> do
            if length args /= length paramTypes then
              lift $ Bad (
                "Arity mismatch. Expected " ++ show (length paramTypes)
                ++ " no. of aguments, but got " ++ show (length args) ++ " no. of arugments.")
            else do
              mapM_ (uncurry checkExp) (zip paramTypes args)
              return retType
          _ -> lift $ Bad $ "Applying arguments to non-function " ++ show exp
      EOnReceive exp numberExp -> do
        checkExp ISignum numberExp
        case exp of
          EId id -> do
            fun <- inferExp exp
            case fun of
              IFun [typ] IVoid -> do
                  return IEventHandler
              IFun [typ, ISignum] IVoid ->
                  return IEventHandler
              _ -> lift $ Bad "onReceive handler can only take response argument and an optional signal number argument containing the senders number."
          _ -> lift $ Bad "onReceive requires function as handler."
      EOnTimeOut funExp timerExp -> do
        funTyp <- inferExp funExp
        checkExp IInt timerExp
        case funTyp of
          IFun [] IVoid -> return IEventHandler
          IFun [] _ -> lift $ Bad "Timeout function must return void."
          IFun _ _ -> lift $ Bad "Missing arguments for onTimeOut function."
          _ -> lift $ Bad "onTimeOut takes a function."
      EOnTimeOutArgs funExp timerExp argExps -> do
        checkExp IInt timerExp
        funAppTyp <- inferExp (EApp funExp argExps) -- check that funExp is a function and no. of arguments match.
        case funAppTyp of
          IVoid -> return IEventHandler
          _ -> lift $ Bad "Timeout function must return void."
      EList exps ->
        case exps of
          [] -> return $ IList IWildcard
          exp:exps' -> do
            firstExpTyp <- inferExp exp
            mapM_ (checkExp firstExpTyp) exps'
            return $ IList firstExpTyp
      EIndex exp1 exp2 -> do
        exp1typ <- inferExp exp1
        case exp1typ of
          IList typ -> do
            checkExp IInt exp2
            return typ
          _ -> lift $ Bad $ "Trying to index into non-list: " ++ show exp1
      EPIncr exp ->
        inferArithmUnary exp
      EPDecr exp ->
        inferArithmUnary exp
      EIncr exp ->
        inferArithmUnary exp
      EDecr exp ->
        inferArithmUnary exp
      ETimes exp1 exp2 ->
        inferArithmBin exp1 exp2
      EDiv exp1 exp2 ->
        inferArithmBin exp1 exp2
      EPlus exp1 exp2 -> do
        val1 <- inferExp exp1
        case val1 of
          IString -> do
            checkExp IString exp2
            return IString
          _ ->
            inferArithmBin exp1 exp2
      EMinus exp1 exp2 ->
        inferArithmBin exp1 exp2
      EConcat exp1 exp2 -> do
        exp1Type <- inferExp exp1
        case exp1Type of
          IList typ -> do
            checkExp exp1Type exp2
            return exp1Type
          _ -> lift $ Bad $ "Trying to concatenate non-list: " ++ show exp1
      ECons exp1 exp2 -> do
        elemTyp <- inferListElemType "cons" exp2
        checkExp elemTyp exp1
        return $ IList elemTyp
      ELt exp1 exp2 -> do
        _ <- inferArithmBin exp1 exp2
        return IBool
      EGt exp1 exp2 -> do
        _ <- inferArithmBin exp1 exp2
        return IBool
      ELtEq exp1 exp2 -> do
        _ <- inferArithmBin exp1 exp2
        return IBool
      EGtEq exp1 exp2 -> do
        _ <- inferArithmBin exp1 exp2
        return IBool
      EEq exp1 exp2 -> do
        typ1 <- inferExp exp1
        checkExp typ1 exp2
        return IBool
      ENEq exp1 exp2 -> do
        typ1 <- inferExp exp1
        typ2 <- inferExp exp2
        return IBool
      EAnd exp1 exp2 -> do
        t1 <- inferExp exp1
        t2 <- inferExp exp2
        case (t1, t2) of
          (IBool, IBool) -> return IBool
          _              -> lift $ Bad "And requires boolean types"
      EOr exp1 exp2 -> do
        t1 <- inferExp exp1
        t2 <- inferExp exp2
        case (t1, t2) of
          (IBool, IBool) -> return IBool
          _              -> lift $ Bad "Or requires boolean types"
      ETuple exp1 exp2 -> do
        typ1 <- inferExp exp1
        typ2 <- inferExp exp2
        return $ ITuple typ1 typ2
      EFst exp -> do
        typ <- inferExp exp
        case typ of
          ITuple t1 _ ->
            return t1
          _ -> lift $ Bad $ "fst operation must be applied to a tuple, but is here applied to something of type " ++ show typ
      ESnd exp -> do
        typ <- inferExp exp
        case typ of
          ITuple _ t2 ->
            return t2
          _ -> lift $ Bad $ "snd operation must be applied to a tuple, but is here applied to something of type " ++ show typ
      EPrompt ->
        return IString
      EPromptSpec typ ->
        case typ of
          Tvoid ->
            lift $ Bad "Cannot prompt for void type, as void is not a an actual value."
          _ -> return $ IResult (elaborateType typ)
      EReadFile pathExp typ -> do
        case typ of
          Tvoid ->
            lift $ Bad "Cannot read file into void type, as void is not a an actual value."
          _ -> do
            checkExp IFilePath pathExp
            return $ IResult (elaborateType typ)
      EIsSome exp -> do
        typ <- inferExp exp
        case typ of
          IOption innerTyp ->
            return IBool
          _ -> lift $ Bad $ "isSome operation must be applied to an option type, but is here applied to something of type " ++ show typ
      EIsNone exp -> do
        typ <- inferExp exp
        case typ of
          IOption innerTyp ->
            return IBool
          _ -> lift $ Bad $ "isNone operation must be applied to an option type, but is here applied to something of type " ++ show typ
      EGetOpt exp -> do
        typ <- inferExp exp
        case typ of
          IOption IWildcard ->
            lift $ Bad "Cannot getOpt of none option instance."
          IOption innerTyp ->
            return innerTyp
          _ -> lift $ Bad $ "getOpt operation must be applied to an option type, but is here applied to something of type " ++ show typ
      EMatchOpt opt noneFun someFun -> do
        typ <- inferExp opt
        case typ of
          IOption innerTyp -> do
            noneFunTyp <- inferExp noneFun
            case noneFunTyp of
              IFun [] retTyp -> do
                someFunTyp <- inferExp someFun
                case someFunTyp of
                  IFun [innerTyp] retTyp2 -> do
                    if retTyp == retTyp2 then
                      return retTyp
                    else
                      lift $ Bad "Return types of some and none functions in matchOpt must be the same."
                  _ -> lift $ Bad "Some function in matchOpt must take one argument of the inner option type."
              _ -> lift $ Bad "None function in matchOpt must take no arguments."
          _ -> lift $ Bad $ "matchOpt operation must be applied to an option type, but is here applied to something of type " ++ show typ
      EIsOk exp -> do
        typ <- inferExp exp
        case typ of
          IResult innerTyp ->
            return IBool
          _ -> lift $ Bad $ "isOk operation must be applied to a result type, but is here applied to something of type " ++ show typ
      EIsBad exp -> do
        typ <- inferExp exp
        case typ of
          IResult innerTyp ->
            return IBool
          _ -> lift $ Bad $ "isBad operation must be applied to a result type, but is here applied to something of type " ++ show typ
      EGetRes exp -> do
        typ <- inferExp exp
        case typ of
          IResult IWildcard ->
            lift $ Bad "Cannot getRes of bad result instance."
          IResult innerTyp ->
            return innerTyp
          _ -> lift $ Bad $ "getRes operation must be applied to a result type, but is here applied to something of type " ++ show typ
      EGetErr exp -> do
        typ <- inferExp exp
        case typ of
          IResult _ ->
            return IString
          _ -> lift $ Bad $ "getRes operation must be applied to a result type, but is here applied to something of type " ++ show typ
      EMatchRes opt badFun okFun -> do
        typ <- inferExp opt
        case typ of
          IResult innerTyp -> do
            badFunTyp <- inferExp badFun
            case badFunTyp of
              IFun [IString] retTyp -> do
                okFunTyp <- inferExp okFun
                case okFunTyp of
                  IFun [innerTyp] retTyp2 -> do
                    if retTyp == retTyp2 then
                      return retTyp
                    else
                      lift $ Bad "Return types of ok and bad functions in matchRes must be the same."
                  _ -> lift $ Bad "Ok function in matchRes must take one argument of the inner result type."
              _ -> lift $ Bad "Bad function in matchRes must take one argument of type string."
          _ -> lift $ Bad $ "matchRes operation must be applied to an result type, but is here applied to something of type " ++ show typ

  checkExp :: IType -> Exp -> TC ()
  checkExp typ exp =
    case (typ, exp) of
      (IList _, EList []) -> return ()
      (IOption _, ENone) -> return ()
      (IOption innerTyp, ESome innerExp) -> do checkExp innerTyp innerExp
      (IResult _, EBad _) -> return ()
      (IResult innerTyp, EOk innerExp) -> do checkExp innerTyp innerExp
      _ -> do
        typ2 <- inferExp exp
        if typ2 == typ then
          return ()
        else
          lift $ Bad $ "type of " ++ printTree exp ++ " is " ++ show typ2 ++ ", expected " ++ show typ

  checkStmt :: IType -> Stmt -> TC IType
  checkStmt defType x = case x of
    SExp exp -> do
      inferExp exp
    SWhile exp stmt -> do
      checkExp IBool exp
      checkStmt defType stmt
    SInit typ id exp -> do
      case typ of
        Tvoid ->
          lift $ Bad "Cannot declare variable of type void, as void is not a an actual value."
        _ -> do
          checkExp (elaborateType typ) exp
          updateVar id (elaborateType typ)
          return IVoid
    SReturn exp -> do
      checkExp defType exp
      return defType
    SBlock stmts -> do
      newBlock
      foldM (\accTyp stmt -> checkStmt defType stmt) IVoid stmts
    SIfElse exp stmt1 stmt2 -> do
      checkExp IBool exp
      newBlock
      typ1 <- checkStmt defType stmt1
      typ2 <- checkStmt defType stmt2
      if typ1 == typ2 then
        return typ1
      else
        lift $ Bad $ "If-statement type mismatch. " ++ show stmt1 ++ " and " ++ show stmt2 ++ " has mismatching types."
    SSend exp1 exp2 -> do
      typ1 <- inferExp exp1
      checkExp ISignum exp2
      case typ1 of
        IFun _ _ -> lift $ Bad "Functions cannot be be encoded, and thus not sent."
        _ ->
          return IVoid
    SPrint exp -> do
      inferExp exp
      return IVoid
    SPrintln exp -> do 
      inferExp exp
      return IVoid
    SRemoveHandler exp ->
      case exp of
        EId id -> do
          checkExp IEventHandler exp
          modify (\(stack, global) ->
                let newStack = removeFromStack id stack in
                if stack == newStack then
                  (stack, Map.delete id global)
                else
                  (newStack, global)
            )
          return IVoid
        _ ->
          lift $ Bad $ "Expected id reffering to handler for removeHandler, but got " ++ printTree exp
      where
        removeFromStack id stack =
          case stack of
            c:rest ->
              let newC = Map.delete id c in
              if newC == c then
                c:removeFromStack id rest
              else
                newC:rest
            [] -> []
    SRef exp -> do
      checkExp IEventHandler exp
      return IVoid
    SUnref exp -> do
      checkExp IEventHandler exp
      return IVoid
    SWriteFile contentExp pathExp -> do
      contentTyp <- inferExp contentExp
      checkExp IFilePath pathExp
      case contentTyp of
        IFun _ _ -> lift $ Bad "Functions cannot be be encoded, and thus not written to file."
        _ ->
          return IVoid
    SAssign exp1 exp2 -> do
        case exp1 of
          EId _ -> do
            varType <- inferExp exp1
            checkExp varType exp2
          EIndex _ _ -> do
            varType <- inferExp exp1
            checkExp varType exp2
          _ ->
            lift $ Bad $ "Expected id or index on left side of assignment, but got " ++ printTree exp1
        return IVoid

  checkDef :: GlobalFun -> TC ()
  checkDef def =
    case def of
      GFun id args resType body -> do
        let resIType = elaborateType resType
        newBlock
        mapM_ (\(ADecl typ id) -> updateVar id (elaborateType typ)) args
        bodyTyp <- foldM (\accTyp stmt -> checkStmt resIType stmt) IVoid body
        if bodyTyp == resIType then
          return ()
        else
          lift $ Bad $ "Function " ++ show id ++ " returned with type " ++ show bodyTyp ++ " but was expected to return with type " ++ show resType

  makeSig :: [GlobalFun] -> Err Sig
  makeSig =
    foldM (\sigAcc gFun ->
      case gFun of
        GFun id args typ _ ->
          if Map.member id sigAcc then
            Bad $ "Function names must be distinct. There already exists a function with name: " ++ show id
          else
            let paramTypes = map (\(ADecl typ _) -> elaborateType typ) args
            in return $ Map.insert id (paramTypes, elaborateType typ) sigAcc
    ) Map.empty

  makeGlobalCtx :: [GlobalVar] -> TC ContextMap
  makeGlobalCtx =
    foldM (\ctxAcc gVar ->
      case gVar of
        GInit typ id exp -> do
          let iTyp = elaborateType typ
          checkExp iTyp exp
          return $ Map.insert id iTyp ctxAcc
    ) Map.empty

  typecheck :: Program -> Err Sig
  typecheck (PDefs gVars gFuns) = do
    let globalContext = evalRWST (makeGlobalCtx gVars) Map.empty ([], Map.empty)
    sig <- makeSig gFuns
    case globalContext of
      Bad e -> Bad e
      Ok (globalContext, _) -> do
        case Map.lookup (Id "main") sig of 
          Just ([], _) -> do
            mapM_ (\def -> do
              evalRWST (checkDef def) sig ([], globalContext)) gFuns -- maybe fold to keep handlers?
            return sig
          Just _ -> 
            Bad "main function cannot take any arguments."
          _ -> Bad "No main function."
