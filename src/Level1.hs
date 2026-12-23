-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad.Except (MonadError, throwError)
import Data.Bifunctor (bimap)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam name body -> do
    arg <- fresh
    result <- fresh
    bodyEq <- equations (Env (Map.insert name arg types)) body result
    pure ((expected, arg :-> result) : bodyEq)
  App f arg -> do
    argTy <- fresh
    left <- equations env f (argTy :-> expected)
    right <- equations env arg argTy
    pure (left ++ right)
  If cond yes no -> do
    condEq <- equations env cond TBool
    yesEq <- equations env yes expected
    noEq <- equations env no expected
    pure (condEq ++ yesEq ++ noEq)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify lhs rhs
  | lhs == rhs = pure mempty
unify (TVar name) ty
  | Set.member name (freeTVars ty) =
      throwError ("Типовая переменная " <> name <> " входит в тип " <> show ty)
  | otherwise = pure (substTyOf [(name, ty)])
unify ty (TVar name) = unify (TVar name) ty
unify (a :-> b) (c :-> d) = do
  s1 <- unify a c
  s2 <- unify (appSubstTy s1 b) (appSubstTy s1 d)
  pure (s2 <> s1)
unify lhs rhs = throwError ("Несовместимые типы: " <> show lhs <> " и " <> show rhs)


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve [] = pure mempty
solve ((lhs, rhs) : rest) = do
  s1 <- unify lhs rhs
  let apply = appSubstTy s1
  s2 <- solve (map (bimap apply apply) rest)
  pure (s2 <> s1)


-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
  expected <- fresh
  eqs <- equations (envOf []) term expected
  subst <- solve eqs
  pure (appSubstTy subst expected)
