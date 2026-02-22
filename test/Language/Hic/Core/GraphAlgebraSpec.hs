{-# LANGUAGE DeriveTraversable   #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE FlexibleInstances   #-}
{-# LANGUAGE ScopedTypeVariables #-}
module Language.Hic.Core.GraphAlgebraSpec (spec) where

import qualified Data.IntMap.Strict             as IntMap
import           Language.Hic.Core.GraphAlgebra
import           Test.Hspec
import           Test.QuickCheck

-- | A simple functor for testing graph algorithms.
data TestF a = Leaf Int | Branch a a deriving (Show, Eq, Ord, Functor, Foldable, Traversable)

instance Arbitrary a => Arbitrary (TestF a) where
    arbitrary = oneof
        [ Leaf <$> arbitrary
        , Branch <$> arbitrary <*> arbitrary
        ]

instance Arbitrary (Graph TestF) where
    arbitrary = do
        numNodes <- choose (1, 5)
        let genNode = oneof
                [ Leaf <$> arbitrary
                , Branch <$> choose (0, numNodes - 1) <*> choose (0, numNodes - 1)
                ]
        nodesList <- vectorOf numNodes genNode
        let nodes = IntMap.fromList (zip [0..] nodesList)
        root <- choose (0, numNodes - 1)
        return $ Graph nodes root

spec :: Spec
spec = do
    describe "minimize" $ do
        it "minimises a simple tree" $ do
            let nodes = IntMap.fromList
                    [ (0, Branch 1 2)
                    , (1, Leaf 10)
                    , (2, Leaf 10)
                    ]
                g = Graph nodes 0
                g' = minimize IntMap.empty [] g
            -- Nodes 1 and 2 are identical, so they should be merged.
            IntMap.size (gNodes g') `shouldBe` 2
            gRoot g' `shouldBe` 0 -- New root index after minimisation

        it "minimises a cyclic graph" $ do
            let nodes = IntMap.fromList
                    [ (0, Branch 1 1)
                    , (1, Branch 0 0)
                    ]
                g = Graph nodes 0
                g' = minimize IntMap.empty [] g
            -- Both nodes point to branches of the same structure, they are bisimilar.
            IntMap.size (gNodes g') `shouldBe` 1

        it "produces a canonical normal form (idempotence)" $ do
            let nodes = IntMap.fromList
                    [ (0, Branch 1 2)
                    , (1, Leaf 10)
                    , (2, Leaf 10)
                    ]
                g = Graph nodes 0
                gMin = minimize IntMap.empty [] g
                gMinMin = minimize IntMap.empty [] gMin
            gMin `shouldBe` gMinMin

        it "produces identical graphs for isomorphic inputs" $ do
            let g1 = Graph (IntMap.fromList [(0, Branch 1 2), (1, Leaf 10), (2, Leaf 10)]) 0
                g2 = Graph (IntMap.fromList [(10, Branch 20 30), (20, Leaf 10), (30, Leaf 10)]) 10
            minimize IntMap.empty [] g1 `shouldBe` minimize IntMap.empty [] g2

        it "preserves terminal nodes" $ do
            let terminals = [-1, -2]
                nodes = IntMap.fromList
                    [ (0, Branch (-1) (-2))
                    ]
                g = Graph nodes 0
                g' = minimize IntMap.empty terminals g
            gNodes g' `shouldBe` IntMap.fromList [(0, Branch (-1) (-2))]

    describe "properties" $ do
        it "numbers a graph the same whatever its node ids" $ do
            let g1 = Graph (IntMap.fromList [(0, Branch 1 2), (1, Leaf 7), (2, Branch 1 1)]) 0
                g2 = Graph (IntMap.fromList [(5, Leaf 7), (3, Branch 5 5), (9, Branch 5 3)]) 9
            canonical g1 `shouldBe` canonical g2

        it "minimize is idempotent" $ property $ \(g :: Graph TestF) ->
            canonical (minimize IntMap.empty [] (minimize IntMap.empty [] g)) == canonical (minimize IntMap.empty [] g)

        it "merges a regular node into a structured terminal if bisimilar" $ do
            -- Terminal -1 has structure Leaf 10
            let termStructs = IntMap.fromList [(-1, Leaf 10)]
                -- Graph has a regular node 0 with structure Leaf 10
                g = Graph (IntMap.fromList [(0, Leaf 10)]) 0
                gMin = minimize termStructs [] g
            -- Root should now be -1
            gRoot gMin `shouldBe` (-1)
            IntMap.null (gNodes gMin) `shouldBe` True
