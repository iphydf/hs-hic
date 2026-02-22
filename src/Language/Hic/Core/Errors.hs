{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE DeriveGeneric     #-}
{-# LANGUAGE KindSignatures    #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards   #-}
module Language.Hic.Core.Errors
    ( Context(..)
    , MismatchReason(..)
    , Qualifier(..)
    , MismatchContext(..)
    , MismatchDetail(..)
    , Provenance(..)
    , TypeError(..)
    , NullUse(..)
    , ListBreak(..)
    , CountBreak(..)
    , ErrorInfo(..)
    ) where

import           Data.Aeson                    (ToJSON (..), object, (.=))
import           Data.Text                     (Text)
import qualified Data.Text                     as T
import           GHC.Generics                  (Generic)
import           Language.Cimple               (Lexeme (..), Node)
import           Language.Hic.Core.TypeSystem  (ArbitraryTemplateId (..),
                                                Phase (..), Qualifier (..),
                                                TypeInfo)
import           Prettyprinter                 (Doc, defaultLayoutOptions,
                                                layoutPretty, unAnnotate)
import           Prettyprinter.Render.Terminal (AnsiStyle)
import qualified Prettyprinter.Render.Text     as TR
import           Test.QuickCheck               (Arbitrary (..), oneof, scale)

-- | Context in which type checking is occurring
data Context (p :: Phase)
    = InFile FilePath
    | InFunction Text
    | InMacro Text
    | InMemberAccess Text
    | InExpr (Node (Lexeme Text))
    | InStmt (Node (Lexeme Text))
    | InInitializer (Node (Lexeme Text))
    | InUnification (TypeInfo p) (TypeInfo p) MismatchReason
    deriving (Show, Eq, Ord, Generic)

instance ArbitraryTemplateId p => Arbitrary (Context p) where
    arbitrary = oneof
        [ InFile <$> arbitrary
        , InFunction . T.pack <$> arbitrary
        , InMacro . T.pack <$> arbitrary
        , InMemberAccess . T.pack <$> arbitrary
        , InUnification <$> scale (\x -> x - 1) arbitrary <*> scale (\x -> x - 1) arbitrary <*> arbitrary
        ]

instance ToJSON (Context p)

-- | Reason for a type mismatch
data MismatchReason
    = GeneralMismatch
    | ReturnMismatch
    | ArgumentMismatch Int -- Index
    | AssignmentMismatch
    | InitializerMismatch
    | CastMismatch
    deriving (Show, Eq, Ord, Generic)

instance Arbitrary MismatchReason where
    arbitrary = oneof
        [ return GeneralMismatch
        , return ReturnMismatch
        , ArgumentMismatch <$> arbitrary
        , return AssignmentMismatch
        , return InitializerMismatch
        , return CastMismatch
        ]

instance ToJSON MismatchReason

data MismatchContext
    = InPointer
    | InArray
    | InFunctionReturn
    | InFunctionParam Int
    deriving (Show, Eq, Ord, Generic)

instance Arbitrary MismatchContext where
    arbitrary = oneof
        [ return InPointer
        , return InArray
        , return InFunctionReturn
        , InFunctionParam <$> arbitrary
        ]

instance ToJSON MismatchContext

data MismatchDetail (p :: Phase)
    = MismatchDetail
        { mismatchExpected :: TypeInfo p
        , mismatchActual   :: TypeInfo p
        , mismatchReason   :: MismatchReason
        , mismatchInner    :: Maybe (MismatchContext, MismatchDetail p)
        }
    | MissingQualifier Qualifier (TypeInfo p) (TypeInfo p)
    | UnexpectedQualifier Qualifier (TypeInfo p) (TypeInfo p)
    | BaseMismatch (TypeInfo p) (TypeInfo p)
    | ArityMismatch Int Int -- Expected, Actual
    deriving (Show, Eq, Ord, Generic)

instance ToJSON (MismatchDetail p)

-- | Origin of a type or binding
data Provenance (p :: Phase)
    = FromDefinition Text (Maybe (Lexeme Text)) -- Symbol name and definition site
    | FromContext (ErrorInfo p)                     -- Context where binding happened
    | FromInference (Node (Lexeme Text))         -- Expression that caused inference
    | Builtin                                   -- Language builtin
    deriving (Show, Generic)

-- instance ToJSON Provenance -- ErrorInfo doesn't have ToJSON yet, might be complex due to Doc

-- | Structured type error
data TypeError (p :: Phase)
    = TypeMismatch (TypeInfo p) (TypeInfo p) MismatchReason (Maybe (MismatchDetail p))
    | UndefinedVariable Text
    | UndefinedType Text
    | MemberNotFound Text (TypeInfo p)
    | NotAStruct (TypeInfo p)
    | TooManyArgs { expectedCount :: Int, actualCount :: Int }
    | TooFewArgs { expectedCount :: Int, actualCount :: Int }
    | NotALValue
    | CallingNonFunction Text (TypeInfo p)
    | SwitchConditionNotIntegral (TypeInfo p)
    | DereferencingNonPointer (TypeInfo p)
    | ArrayAccessNonArray (TypeInfo p)
    | MacroArgumentMismatch Text Int Int -- Name, expected, actual
    | MissingReturnValue (TypeInfo p)
    | InfiniteType Text (TypeInfo p)
    | UnhandledConstruct Text
    | CustomError Text
    | RefinedVariantMismatch
    | RefinedNullabilityMismatch
    | RefinedCastMismatch -- ^ A cast between incompatible types.
    | ArgumentTooShort Text Int Integer (Maybe Integer)
      -- ^ Call argument cannot be proved to have enough elements for its array
      -- parameter: function name, 1-based argument index, elements required,
      -- and known element count.
    | ArgumentTooSmall Text Int Integer (Maybe Integer)
      -- ^ Integer call argument fails the function minimum (e.g. a buffer
      -- length): function name, 1-based argument index, required lower bound,
      -- and known lower bound.
    | ArgumentTooBig Text Int Integer (Maybe Integer)
      -- ^ Integer call argument cannot be proved within the function maximum
      -- (e.g. a length copied into an internal buffer): function name,
      -- 1-based argument index, required upper bound, and known upper bound.
    | PointeeTooBig Text Int Integer (Maybe Integer)
      -- ^ Pointed-to integer fails the function entry maximum (e.g. an
      -- incremented count): function name, 1-based argument index, required
      -- upper bound and known upper bound.
    | ArgumentsUnbalanced Text [(Integer, Int)] Integer (Maybe Integer)
      -- ^ Integer call arguments may fail a callee linear inequality: function
      -- name, (coefficient, 1-based argument index) terms and constant that
      -- must sum to >= 0, and known lower bound.
    | SignedOverflow (Maybe Integer) (Maybe Integer) Integer Integer
      -- ^ Signed arithmetic result cannot be proved to fit in its type
      -- (undefined behaviour): known result bounds (min, max) and type bounds
      -- (min, max).
    | DivisionByZero Text
      -- ^ Divisor cannot be proved non-zero: divisor expression as written.
    | DivisionOverflow Text
      -- ^ Signed division or remainder may evaluate @INT_MIN / -1@: expression
      -- as written.
    | InvalidShift Text (Maybe Integer) (Maybe Integer) Integer
      -- ^ Shift has a possibly negative operand or a count outside
      -- @[0, width - 1]@: expression as written, shift-count bounds (min, max),
      -- and promoted left-operand minimum bit width.
    | AssertMayFail Text
      -- ^ Unproved assertion at this point: condition expression as
      -- written.
    | PreconditionMayFail Text Text
      -- ^ Call site cannot be proved to satisfy a callee entry assertion:
      -- callee name and asserted condition with arguments substituted for
      -- parameters.
    | PlatformOutsideItsLayer Text
      -- ^ OS-specific type or function used outside the platform layer
      -- (@os_@ files): symbol name.
    | NegativeToUnsigned Text Text (Maybe Integer)
      -- ^ Signed value converted to an unsigned type cannot be proved
      -- non-negative (which would wrap): expression as written, target type,
      -- and known lower bound.
    | TooBigForSigned Text Text (Maybe Integer)
      -- ^ Unsigned value converted to a signed type cannot be proved to fit
      -- (which would change its value): expression as written, target type,
      -- and known upper bound.
    | IndexOutOfBounds Text Text (Maybe Integer) (Maybe Integer) (Maybe Integer)
      -- ^ Array or pointer index cannot be proved in bounds: base expression
      -- and index as written, known element count, and index bounds
      -- (min, max).
    | PointerPastEnd Text Text (Maybe Integer) (Maybe Integer) (Maybe Integer)
      -- ^ Pointer arithmetic offset cannot be proved to keep the pointer
      -- within its buffer or one past the end: pointer and offset as written,
      -- known element count, and offset bounds (min, max).
    | MayBeNull Text NullUse Bool
      -- ^ Pointer cannot be proved non-null where a non-null pointer is
      -- required: expression as written, usage context, and whether it is
      -- definitely null.
    | MayBeUnset Text
      -- ^ Read of a pointer that nothing was stored in yet. The field is the
      -- place as written.
    | MayBeFreed Text NullUse
      -- ^ Pointer may refer to freed memory at a use site: expression as
      -- written and usage context.
    | LeftFreed Text Text
      -- ^ Location may still point to freed memory when a function returns,
      -- with no other check covering it: location and function name.
    | FreedInside Text
      -- ^ Memory freed through a pointer that may not point to its start, or that
      -- wasn't allocated: pointer as written.
    | WrongObject Text Text Text Text
      -- ^ Object of the wrong type passed as @void *@. The fields are the
      -- pointer as written, the type of the object, the function with the cast,
      -- and the type in the cast.
    | FreesAsValue Text
      -- ^ Library function that frees, used as a value instead of called.
    | MacroUnread Text
      -- ^ Call of a macro that can't be written out, so its body isn't checked.
    | FreedOnList Text Text
      -- ^ Node freed while it may still be linked on a list: pointer and list
      -- membership flag as written.
    | BreaksCount Text Text Text Text CountBreak
      -- ^ Statement that may violate an object-count invariant (e.g. freeing
      -- an uncounted object or leaking across holders): statement as written,
      -- count field, allocator function, releaser function, and failure kind.
    | BreaksList Text Text ListBreak
      -- ^ Statement that may violate a flag-tracked intrusive list invariant:
      -- statement as written, list head field, and failure kind.
    | ArgumentShorterThanLength Text Int Int (Maybe Integer) (Maybe Integer)
      -- ^ Buffer argument cannot be proved to have as many elements as its
      -- paired length argument: function name, 1-based buffer and length
      -- argument indices, known buffer size, and known length upper bound.
    | PointersShorterThanNeeded Text Int (Maybe Integer) (Maybe Integer)
      -- ^ Array-of-pointers argument may contain a pointer to fewer elements
      -- than the callee requires: function name, 1-based argument index,
      -- known pointee element count, and maximum count the callee may need.
    | ArgumentShorterThanNeeded Text Int (Maybe Integer) (Maybe Integer)
      -- ^ Buffer argument cannot be proved to have as many elements as the
      -- callee accesses: function name, 1-based argument index, known buffer
      -- size, and maximum count the callee may need.
    | BufferShorterThanLength Text Text (Maybe Integer) (Maybe Integer)
      -- ^ Buffer paired with a length (struct fields or out-parameter
      -- pointees) cannot be proved to have at least as many elements as the
      -- length when exposed: buffer and length as written, known buffer size,
      -- and known length upper bound.
    | CountAboveCapacity Text Text
      -- ^ Array count field cannot be proved at most its capacity field when
      -- exposed: count and capacity as written.
    | HeldIndexOutOfBounds Text Text Text (Maybe Integer) (Maybe Integer)
      -- ^ Value stored into a lookup table of indices into a buffer cannot be
      -- proved in bounds: value, table, and buffer as written, and value
      -- bounds (min, max).
    | HeldNotFollowed Text Text Text
      -- ^ Lookup table of buffer indices passed somewhere its contents cannot
      -- be tracked: callee name (or empty if not a call), table, and buffer.
    | HeldBufferShrinks Text Text Text
      -- ^ Length of a buffer indexed by a lookup table may shrink,
      -- invalidating held indices: length, table, and buffer as written.
    deriving (Show, Generic)

instance ToJSON (TypeError p)

-- | Context in which a pointer is used (must be non-null and live).
data NullUse
    = Dereferenced
    | Offset
      -- ^ Used as the base of pointer arithmetic.
    | Called
    | ArgumentOf Text Int
      -- ^ Passed to a @_Nonnull@ parameter: function name and 1-based argument
      -- index.
    | StoredIn Text
      -- ^ Value stored into a @_Nonnull@ target expression.
    | ReturnedFrom Text
      -- ^ Returned from a function with a @_Nonnull@ return type.
    | UsedBy Text
      -- ^ Passed indirectly (by pointer) to a function that dereferences it.
    deriving (Show, Eq, Ord, Generic)

instance ToJSON NullUse

-- | Ways a statement may violate a tracked object-count invariant.
data CountBreak
    = NotCounted
      -- ^ Object freed or stored in a tracked container is not known to have
      -- been allocated by the maker for the same holder.
    | OtherHolder
      -- ^ Object is stored in a container belonging to a different holder.
    | MayMove
      -- ^ Struct containing counted objects is assigned wholesale to a
      -- location that may belong to another holder.
    | NotLetGo
      -- ^ Final call in the releaser is not known to free the object.
    | Lost
      -- ^ The last known pointer to the object goes away before it's released.
    deriving (Show, Eq, Ord, Generic)

instance ToJSON CountBreak

-- | Ways a statement may violate a flag-tracked intrusive list invariant.
data ListBreak
    = ClearsFlag
      -- ^ Node membership flag is assigned a value other than true.
    | StoresLink
      -- ^ Link field is assigned a node not pushed onto the list.
    | TakesAddress
      -- ^ List field used with address-of, increment or decrement.
    | Overwrites
      -- ^ Entire node struct is overwritten by assignment.
    | LinksFreed
      -- ^ A link may point to a freed node, or may not be set.
    | LinksTwice
      -- ^ A link may point to a node that another link points to as well.
    | NotTheLast
      -- ^ The pointer to the last node may point to something else.
    deriving (Show, Eq, Ord, Generic)

instance ToJSON ListBreak

-- | Error information with context
data ErrorInfo (p :: Phase) = ErrorInfo
    { errLoc         :: Maybe (Lexeme Text)
    , errContext     :: [Context p]
    , errType        :: TypeError p
    , errExplanation :: [Doc AnsiStyle]
    }
    deriving (Show, Generic)

instance ToJSON (ErrorInfo p) where
    toJSON ErrorInfo{..} = object
        [ "loc" .= errLoc
        , "context" .= errContext
        , "type" .= errType
        , "explanation" .= map (TR.renderStrict . layoutPretty defaultLayoutOptions . unAnnotate) errExplanation
        ]
