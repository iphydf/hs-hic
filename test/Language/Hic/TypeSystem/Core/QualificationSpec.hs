{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.TypeSystem.Core.QualificationSpec (spec) where

import           Language.Hic.TypeSystem.Core.Qualification
import           Test.Hspec

spec :: Spec
spec = do
    describe "stepQual" $ do
        it "transitions from Top correctly" $ do
            stepQual QualTop True `shouldBe` QualLevel1Const
            stepQual QualTop False `shouldBe` QualLevel1Mutable

        it "transitions from Level1 correctly" $ do
            stepQual QualLevel1Const True `shouldBe` QualShielded
            stepQual QualLevel1Const False `shouldBe` QualShieldable
            stepQual QualLevel1Mutable True `shouldBe` QualShielded
            stepQual QualLevel1Mutable False `shouldBe` QualShieldable

        it "stays shielded if const" $ do
            stepQual QualShielded True `shouldBe` QualShielded
            stepQual QualShielded False `shouldBe` QualShieldable

        it "leaves a level that isn't const shieldable only once" $ do
            stepQual QualShieldable True `shouldBe` QualUnshielded
            stepQual QualShieldable False `shouldBe` QualUnshielded

        it "stays unshielded" $ do
            stepQual QualUnshielded True `shouldBe` QualUnshielded
            stepQual QualUnshielded False `shouldBe` QualUnshielded
