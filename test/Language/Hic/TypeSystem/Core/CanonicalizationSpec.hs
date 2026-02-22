{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
module Language.Hic.TypeSystem.Core.CanonicalizationSpec (spec) where

import           Test.Hspec
import           Test.QuickCheck

import           Data.Fix                                      (Fix (..))
import           Data.Foldable                                 (toList)
import qualified Language.Cimple                               as C
import           Language.Hic.TypeSystem.Core.Base             (Phase (..),
                                                                StdType (..),
                                                                TemplateId (..),
                                                                pattern BuiltinType,
                                                                pattern Pointer,
                                                                pattern Template)
import qualified Language.Hic.TypeSystem.Core.Base             as TS
import           Language.Hic.TypeSystem.Core.Canonicalization
import           Language.Hic.TypeSystem.Core.Lattice          (subtypeOf)
import           Language.Hic.TypeSystem.Core.TypeGraph        (fromTypeInfo,
                                                                toTypeInfo)

genRecursiveType :: Gen (TS.TypeInfo 'Global)
genRecursiveType = TS.normalizeType <$> sized (go 0)
  where
    go :: Int -> Int -> Gen (TS.TypeInfo 'Global)
    go depth n
        | n <= 0 = oneof $
            [ BuiltinType <$> arbitrary
            , return TS.Unconstrained
            , return TS.Conflict
            ] ++ [ return (Template (TIdRec d) Nothing) | d <- [0 .. depth - 1] ]
        | otherwise = frequency $
            [ (3, BuiltinType <$> arbitrary)
            , (4, Pointer <$> go (depth + 1) (n - 1))
            , (3, TS.Qualified <$> arbitrary <*> oneof
                [ BuiltinType <$> arbitrary
                , Pointer <$> go (depth + 1) (n - 1)
                , TS.Array . Just <$> go (depth + 1) (n - 1) <*> return []
                ])
            , (3, TS.Array . Just <$> go (depth + 1) (n - 1) <*> return [])
            , (4, TS.Function <$> go (depth + 1) (n `div` 2) <*> oneof
                [ return []
                , (:[]) <$> go (depth + 1) (n `div` 2)
                , (\a b -> [a, b]) <$> go (depth + 1) (n `div` 2) <*> go (depth + 1) (n `div` 2)
                ])
            ] ++ [ (5, (\d -> Template (TIdRec d) Nothing) <$> choose (0, depth - 1)) | depth > 0 ]

hasRec :: TS.TypeInfo p -> Bool
hasRec (Fix f) = case f of
    TS.TemplateF (TS.FullTemplate (TIdRec _) Nothing) -> True
    _                                                 -> any hasRec (toList f)

-- | Shift free 'TIdRec' indices in a subtree by @delta@ above cutoff @cutoff@.
shiftRec :: Int -> Int -> TS.TypeInfo p -> TS.TypeInfo p
shiftRec delta = go
  where
    go cutoff (Fix f) = case f of
        TS.TemplateF (TS.FullTemplate (TIdRec i) Nothing)
            | i >= cutoff -> Template (TIdRec (i + delta)) Nothing
            | otherwise   -> Fix f
        TS.QualifiedF qs inner -> Fix (TS.QualifiedF qs (go cutoff inner))
        TS.SizedF inner l      -> Fix (TS.SizedF (go cutoff inner) l)
        TS.VarF l inner        -> Fix (TS.VarF l (go cutoff inner))
        _                      -> Fix (fmap (go (cutoff + 1)) f)

-- | Depth-limited equi-recursive unrolling aligned with 'TypeGraph' binders
-- (wrappers like 'Qualified' belong to the enclosing rigid node).
unrollOnce :: TS.TypeInfo p -> TS.TypeInfo p
unrollOnce = go [] (0 :: Int)
  where
    go stack depth node@(Fix f)
        | depth > 4 = node
        | otherwise = case f of
            TS.TemplateF (TS.FullTemplate (TS.TIdRec i) Nothing)
                | i >= 0 && i < length stack -> shiftRec (i + 1) 0 (stack !! i)
            TS.QualifiedF{} -> goWrapped node stack depth node
            TS.SizedF{}     -> goWrapped node stack depth node
            TS.VarF{}       -> goWrapped node stack depth node
            _               -> Fix $ fmap (go (node : stack) (depth + 1)) f

    goWrapped whole stack depth (Fix f) = case f of
        TS.QualifiedF qs inner -> Fix (TS.QualifiedF qs (goWrapped whole stack depth inner))
        TS.SizedF inner l      -> Fix (TS.SizedF (goWrapped whole stack depth inner) l)
        TS.VarF l inner        -> Fix (TS.VarF l (goWrapped whole stack depth inner))
        TS.TemplateF (TS.FullTemplate (TS.TIdRec i) Nothing)
            | i >= 0 && i < length stack -> shiftRec (i + 1) 0 (stack !! i)
        _ -> Fix $ fmap (go (whole : stack) (depth + 1)) f

spec :: Spec
spec = do
    let intTy = BuiltinType S32Ty
    let pInt = Pointer intTy

    it "minimises a simple concrete type to itself" $ do
        minimize intTy `shouldBe` intTy
        minimize pInt `shouldBe` pInt

    it "identifies semantically equivalent unrolled types" $ do
        -- G1: T = Pointer T  =>  0: Pointer 0
        let recursive = Pointer (Template (TIdRec 0) Nothing)

        -- G2: T = Pointer (Pointer T) => 0: Pointer 1, 1: Pointer 0
        let unrolled = Pointer (Pointer (Template (TIdRec 0) Nothing))

        bisimilar recursive unrolled `shouldBe` True

    it "minimises unrolled recursive types to a compact form" $ do
        let recursive = Pointer (Template (TIdRec 0) Nothing)
        let unrolled = Pointer (Pointer (Pointer (Template (TIdRec 0) Nothing)))

        let m1 = minimize recursive
        let m2 = minimize unrolled
        m1 `shouldBe` m2

    it "minimises mutual recursion to a simple cycle" $ do
        -- G1: A -> B, B -> A  (2-node cycle)
        -- A = Pointer B, B = Pointer A
        -- In our tree representation with TIdRec:
        -- A = Pointer (Pointer (TIdRec 0))
        let mutual = Pointer (Pointer (Template (TIdRec 0) Nothing))
        -- G2: C -> C (1-node cycle)
        -- C = Pointer C
        let simple = Pointer (Template (TIdRec 0) Nothing)

        minimize mutual `shouldBe` minimize simple

    it "minimises branching recursion" $ do
        -- T = Pair(T, T)
        -- represented as a function for testing branching
        let branch = TS.Function (Template (TIdRec 0) Nothing) [Template (TIdRec 0) Nothing]
        let unrolled = TS.Function branch [branch]

        bisimilar branch unrolled `shouldBe` True
        minimize unrolled `shouldBe` minimize branch

    it "ignores source positions during minimisation" $ do
        let l1 = C.L (C.AlexPn 10 1 10) C.IdSueType (TS.TIdName "S")
        let l2 = C.L (C.AlexPn 20 2 20) C.IdSueType (TS.TIdName "S")
        let t1 = TS.TypeRef TS.StructRef l1 []
        let t2 = TS.TypeRef TS.StructRef l2 []

        let m1 = minimize t1
        let m2 = minimize t2
        m1 `shouldBe` m2

    describe "properties" $ do
        it "is idempotent" $ property $ \t ->
            minimize (minimize (t :: TS.TypeInfo 'Global)) == minimize t

        it "preserves semantic equivalence after unrolling cycles" $ property $ forAll genRecursiveType $ \t ->
            cover 40 (hasRec t) "contains TIdRec" $
                bisimilar (unrollOnce t) t

        it "round-trips recursive types through TypeGraph" $ property $ forAll genRecursiveType $ \t ->
            cover 40 (hasRec t) "contains TIdRec" $
                bisimilar (toTypeInfo (fromTypeInfo t)) t

        it "is a congruence" $ property $ \t1 ->
            -- If we take a type and minimise it, they are bisimilar by definition.
            -- Wrapping them both in Pointer should preserve bisimilarity.
            let t2 = minimize t1
            in bisimilar (Pointer (t1 :: TS.TypeInfo 'Global)) (Pointer t2)

        it "preserves subtype relationships" $ property $ \t1 t2 ->
            let m1 = minimize (t1 :: TS.TypeInfo 'Global)
                m2 = minimize (t2 :: TS.TypeInfo 'Global)
            in subtypeOf t1 t2 == subtypeOf m1 m2
