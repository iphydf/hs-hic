{-# LANGUAGE GADTs             #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.PrettySpec (spec) where

import qualified Data.IntMap.Strict             as IntMap
import           Data.Text                      (Text)
import           Language.Hic.Core.Pretty       (renderPlain)
import           Language.Hic.Refined.Arbitrary (dummyL)
import           Language.Hic.Refined.Pretty    (ppAnyRefinedType,
                                                 ppRefinedType)
import           Language.Hic.Refined.Types
import           Prettyprinter                  (pretty)
import           Test.Hspec

renderAny :: AnyRigidNodeF TemplateId Text -> Text
renderAny = renderPlain . ppAnyRefinedType pretty

spec :: Spec
spec = describe "Language.Hic.Refined.Pretty" $ do
    it "renders builtins, singletons, and qualifiers" $ do
        let plain = Quals False False
        renderAny (AnyRigidNodeF (RObject (VBuiltin BoolTy) plain)) `shouldBe` "bool"
        renderAny (AnyRigidNodeF (RObject (VBuiltin CharTy) plain)) `shouldBe` "char"
        renderAny (AnyRigidNodeF (RObject (VBuiltin U08Ty) plain)) `shouldBe` "uint8_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin S08Ty) plain)) `shouldBe` "int8_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin U16Ty) plain)) `shouldBe` "uint16_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin S16Ty) plain)) `shouldBe` "int16_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin U32Ty) plain)) `shouldBe` "uint32_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin S32Ty) plain)) `shouldBe` "int32_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin U64Ty) plain)) `shouldBe` "uint64_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin S64Ty) plain)) `shouldBe` "int64_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin SizeTy) plain)) `shouldBe` "size_t"
        renderAny (AnyRigidNodeF (RObject (VBuiltin F32Ty) plain)) `shouldBe` "float"
        renderAny (AnyRigidNodeF (RObject (VBuiltin F64Ty) plain)) `shouldBe` "double"
        renderAny (AnyRigidNodeF (RObject (VBuiltin NullPtrTy) plain)) `shouldBe` "nullptr_t"
        renderAny (AnyRigidNodeF (RObject (VSingleton S32Ty 42) (Quals True False))) `shouldBe` "const int32_t=42"
        renderAny (AnyRigidNodeF (RObject (VBuiltin U08Ty) (Quals True True))) `shouldBe` "phys const uint8_t"

    it "renders nominals, enums, variables, indices, existentials, variants, properties, and size expressions" $ do
        let plain = Quals False False
        renderAny (AnyRigidNodeF (RObject (VNominal (dummyL (TIdName "Foo")) ["int", "char"]) plain))
            `shouldBe` "struct Foo<int, char>"
        renderAny (AnyRigidNodeF (RObject (VEnum (dummyL (TIdName "Color"))) plain))
            `shouldBe` "enum Color"
        renderAny (AnyRigidNodeF (RObject (VVar (TIdName "T") (Just (ILit 3))) plain))
            `shouldBe` "T[3]"
        renderAny (AnyRigidNodeF (RObject (VVar (TIdParam PLocal 1 Nothing) (Just (IVar (TIdSkolem 0 0 2)))) plain))
            `shouldBe` "P1[S2]"
        renderAny (AnyRigidNodeF (RObject (VVar (TIdParam PGlobal 0 (Just "Elem")) Nothing) plain))
            `shouldBe` "Elem"
        renderAny (AnyRigidNodeF (RObject (VVar (TIdInstance 7) Nothing) plain))
            `shouldBe` "I7"
        renderAny (AnyRigidNodeF (RObject (VExistential [TIdDeBruijn 0] "Body") plain))
            `shouldBe` "∃D0. Body"
        renderAny (AnyRigidNodeF (RObject (VVariant (IntMap.fromList [(0, "A"), (1, "B")])) plain))
            `shouldBe` "Refined Union {0 -> A, 1 -> B}"
        renderAny (AnyRigidNodeF (RObject (VProperty "T" PSize) plain))
            `shouldBe` "sizeof(T)"
        renderAny (AnyRigidNodeF (RObject (VProperty "T" PAlign) plain))
            `shouldBe` "alignof(T)"
        renderAny (AnyRigidNodeF (RObject (VProperty "S" (POffset "x")) plain))
            `shouldBe` "offsetof(S, x)"
        renderAny (AnyRigidNodeF (RObject (VSizeExpr [("n", 2), ("m", 1)]) plain))
            `shouldBe` "Σ(2 * n+ 1 * m)"

    it "renders references, functions, and terminals" $ do
        let plain = Quals False False
        renderAny (AnyRigidNodeF (RReference (Ptr (TargetObject "int")) QNonnull' QOwned' plain))
            `shouldBe` "int* Nonnull Owner"
        renderAny (AnyRigidNodeF (RReference (Ptr (TargetOpaque (TIdName "T"))) QNullable' QNonOwned' plain))
            `shouldBe` "T* Nullable"
        renderAny (AnyRigidNodeF (RReference (Ptr (TargetFunction ["int", "float"] (RetVal "bool"))) QUnspecified QNonOwned' plain))
            `shouldBe` "bool (*(int, float))"
        renderAny (AnyRigidNodeF (RReference (Arr "uint8_t" ["16"]) QNonnull' QNonOwned' plain))
            `shouldBe` "uint8_t[16] Nonnull"
        renderPlain (ppRefinedType pretty (RFunction ["int" :: Text] RetVoid))
            `shouldBe` "void(int)"
        renderAny (AnyRigidNodeF (RTerminal SBottom)) `shouldBe` "Bottom"
        renderAny (AnyRigidNodeF (RTerminal SAny)) `shouldBe` "Any"
        renderAny (AnyRigidNodeF (RTerminal SConflict)) `shouldBe` "Conflict"
        renderAny (AnyRigidNodeF (RTerminal (STerminal "leaf"))) `shouldBe` "leaf"
