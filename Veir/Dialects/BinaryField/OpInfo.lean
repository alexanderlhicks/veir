module

public import Veir.IR.Simp
public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
meta import Veir.Meta.OpCode

/-!
# The `binary_field` dialect

The operation `add` on the elements of a type `!binary_field.elem<n, f>`, the ring
`GF(2)[x]/(x^n + f)`. `add` takes two elements of one type and returns an element of that type.
This file defines the opcode, its flags and its verifier, which rejects a type of degree 0.
-/

namespace Veir

public section

/-- The opcodes of the `binary_field` dialect. -/
@[opcodes]
inductive Binary_Field where
/-- Two operands and one result, all of one binary-field type. -/
| add
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, single_eq, properties_of]
def Binary_Field.propertiesOf (op : Binary_Field) : Type :=
match op with
| .add => Unit

@[single_eq]
def Binary_Field.fromAttrDict
    (op : Binary_Field) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Binary_Field.propertiesOf op) :=
  match op with
  | .add => expectNoProperties "binary_field.add" attrDict

@[single_eq]
def Binary_Field.toAttrDict
    (op : Binary_Field) (_props : Binary_Field.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .add => Std.HashMap.emptyWithCapacity 0

@[get_effects]
def Binary_Field.getEffects
    (_op : Binary_Field) (_props : Binary_Field.propertiesOf _op) : MemoryEffects :=
  .none

@[single_eq]
def Binary_Field.isCommutative : Binary_Field → Bool
  | .add => true

def Binary_Field.isConstantLike (_op : Binary_Field) : Bool :=
  false

def Binary_Field.hasSSADominance (_op : Binary_Field) (_index : Nat) : Bool :=
  true

#generate_dialect Binary_Field

instance : IsOpCode Binary_Field where
  fromName := Binary_Field.fromName
  name := Binary_Field.name
  propertiesOf := Binary_Field.propertiesOf
  fromAttrDict := Binary_Field.fromAttrDict
  toAttrDict := Binary_Field.toAttrDict

/-- Verify that a type is a binary-field element type of positive degree. -/
def TypeAttr.verifyBinaryFieldType (ty : TypeAttr) (msg : String) :
    Except String BinaryFieldType :=
  match ty.val with
  | .binaryFieldType type => do
    if type.degree = 0 then
      throw s!"{msg} of positive degree, but found {type} instead"
    pure type
  | type => throw s!"{msg}, but found {type} instead"

/-- Verify `binary_field.add`: two operands and one result, all of one binary-field type of
positive degree, and no regions or successors. -/
def OperationPtr.verifyBinaryFieldBinOp {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 2 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  let _ ← operandType.verifyBinaryFieldType
    s!"{instrName}: Expected operands to have BinaryFieldType"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

/--
Verify the local invariants of a `binary_field` operation in any operation-info type containing
the `binary_field` dialect.
-/
@[single_eq]
def Binary_Field.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Binary_Field] (opType : Binary_Field) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) : Except String PUnit :=
  match opType with
  | .add => op.verifyBinaryFieldBinOp ctx opIn

instance : HasOpInfo Binary_Field where
  verifyLocalInvariants := Binary_Field.verifyLocalInvariants
  getEffects := Binary_Field.getEffects
  isConstantLike := Binary_Field.isConstantLike
  isCommutative := Binary_Field.isCommutative
  hasSSADominance := Binary_Field.hasSSADominance

end

end Veir
