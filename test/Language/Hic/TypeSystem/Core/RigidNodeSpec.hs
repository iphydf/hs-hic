{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
module Language.Hic.TypeSystem.Core.RigidNodeSpec (spec) where

import           Language.Hic.TypeSystem.Core.Base          (Phase (..),
                                                             StdType (..),
                                                             TypeInfo,
                                                             pattern BuiltinType,
                                                             pattern Const,
                                                             pattern Nonnull,
                                                             pattern Pointer)
import           Language.Hic.TypeSystem.Core.Qualification (Constness (..),
                                                             Nullability (..),
                                                             Ownership (..))
import           Language.Hic.TypeSystem.Core.RigidNode
import           Test.Hspec

spec :: Spec
spec = do
    let int = BuiltinType S32Ty :: TypeInfo 'Local

    it "round-trips simple types" $
        (fromRigid id <$> toRigid int) `shouldBe` Just int

    it "round-trips pointers" $
        (fromRigid id <$> toRigid (Pointer int)) `shouldBe` Just (Pointer int)

    it "puts all qualifiers in one node" $
        toRigid (Const (Nonnull (Pointer int))) `shouldBe` Just (RValue (VPointer int QNonnull' QNonOwned') QConst' Nothing)
