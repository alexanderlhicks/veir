import Veir.Dialects.ResultsConform
import Veir.Dialects.Monotonicity
import Veir.Verifier
import Veir.Interpreter.Evaluate
import Veir.Dialects.BinaryField.Lemmas

/-!
# Tests of the `binary_field` dialect

The flags of the operations, the `exponent` property of `pow`, the interpreter on `constant`, on
poison and on operands that the verifier rejects, and the axioms of the instances of the opcodes.
The verifier checks that the value of a constant is normalized for its width and that its degree
is at most 16777215.
-/

namespace Veir

/-! ## Flags -/

-- No operation has a memory effect, and `add` and `mul` are commutative.
#guard OpCode.getEffects (.binary_field .add) (default : Unit) == .none
#guard OpCode.getEffects (.binary_field .constant) (default : BinaryFieldConstantProperties)
  == .none
#guard OpCode.getEffects (.binary_field .inv) (default : Unit) == .none
#guard OpCode.getEffects (.binary_field .mul) (default : Unit) == .none
#guard OpCode.getEffects (.binary_field .pow) (default : BinaryFieldPowProperties) == .none
#guard OpCode.getEffects (.binary_field .square) (default : Unit) == .none
#guard OpCode.isCommutative (.binary_field .add)
#guard OpCode.isCommutative (.binary_field .mul)
-- `constant` is constant-like, and `add` is not.
#guard OpCode.isConstantLike (.binary_field .constant)
#guard !OpCode.isConstantLike (.binary_field .add)

/-! ## Properties -/

-- The values `2 ^ 64` and `-1` are not normalized for `ui64`, and no text input gives them to
-- `fromAttrDict`. The `exponent` of `pow` is the value of its attribute modulo `2 ^ 64`, and
-- `exponentAttr` holds that exponent as a natural number.
#guard ([(2 ^ 64, 0), (-1, 2 ^ 64 - 1)] : List (Int × Nat)).all
  fun (value, exponent) =>
    let attrDict := (Std.HashMap.emptyWithCapacity 1).insert "exponent".toUTF8
      (Attribute.integerAttr ⟨value, IntegerType.unsigned 64⟩)
    match BinaryFieldPowProperties.fromAttrDict attrDict with
    | .ok props => props.exponent.toNat == exponent && props.exponentAttr.value == exponent
    | .error _ => false

/-! ## Interpreter -/

-- `foldEvaluate` runs `constant` on one binary-field result type `!binary_field.elem<n, f>` and
-- returns one integer of bitwidth `n`, the low `n` bits of the `value` in two's complement. It
-- fails on a result type that is not a binary-field type, on no result type and on two result
-- types.
#guard match foldEvaluate (.binary_field .constant)
    (⟨⟨-1, .signless 8⟩⟩ : BinaryFieldConstantProperties) #[BinaryFieldType.mk 8 0x1b#8] #[] with
  | .ok results => results == #[.int 8 (.val 0xff#8)]
  | _ => false
#guard (foldEvaluate (.binary_field .constant) (⟨⟨1, .signless 8⟩⟩ : BinaryFieldConstantProperties)
  #[IntegerType.signless 8] #[]).isFail
#guard (foldEvaluate (.binary_field .constant) (⟨⟨1, .signless 8⟩⟩ : BinaryFieldConstantProperties)
  #[] #[]).isFail
#guard (foldEvaluate (.binary_field .constant) (⟨⟨1, .signless 8⟩⟩ : BinaryFieldConstantProperties)
  #[BinaryFieldType.mk 8 0x1b#8, BinaryFieldType.mk 8 0x1b#8] #[]).isFail

/-- Run `foldEvaluate` on a `binary_field.constant` of value 1 and type
`!binary_field.elem<width, 0x0>`. The tail `0x0` is built with `ofNatLT`, as the parser does. -/
def foldBinaryFieldConstant (width : Nat) : Interp (Array RuntimeValue) :=
  foldEvaluate (.binary_field .constant) (⟨⟨1, .signless width⟩⟩ : BinaryFieldConstantProperties)
    #[BinaryFieldType.mk width (.ofNatLT 0 (Nat.two_pow_pos width))] #[]

-- `foldEvaluate` runs `constant` at degree 16777215. It fails at the degrees 16777216, 2^32 and
-- 10^11, which the verifier rejects. It does not compute `2 ^ n`, which panics at 2^32 and 10^11.
#guard match foldBinaryFieldConstant 16777215 with
  | .ok results => results == #[.int 16777215 (.val 1#16777215)]
  | _ => false
#guard ([16777216, 2 ^ 32, 10 ^ 11] : List Nat).all (foldBinaryFieldConstant · |>.isFail)

/-- The results of `op` on `operands` with the result type `type`, or `none` if it fails. -/
def binaryFieldResults? (op : Binary_Field) (properties : propertiesOf (OpCode.binary_field op))
    (operands : Array RuntimeValue) (type : TypeAttr := BinaryFieldType.mk 8 0x1b#8) :
    Option (Array RuntimeValue) :=
  match foldEvaluate (.binary_field op) properties #[type] operands with
  | .ok results => some results
  | _ => none

/-- An element of `!binary_field.elem<8, f>`. -/
def binaryFieldElement (value : BitVec 8) : RuntimeValue := .int 8 (.val value)

/-- The poison value of `!binary_field.elem<8, f>`. -/
def binaryFieldPoison : RuntimeValue := .int 8 .poison

-- An operation with a poison operand returns poison, `pow` also with the exponent 0.
#guard binaryFieldResults? .add () #[binaryFieldPoison, binaryFieldElement 0x83] =
  some #[binaryFieldPoison]
#guard binaryFieldResults? .add () #[binaryFieldElement 0x57, binaryFieldPoison] =
  some #[binaryFieldPoison]
#guard binaryFieldResults? .mul () #[binaryFieldPoison, binaryFieldPoison] =
  some #[binaryFieldPoison]
#guard binaryFieldResults? .square () #[binaryFieldPoison] = some #[binaryFieldPoison]
#guard binaryFieldResults? .inv () #[binaryFieldPoison] = some #[binaryFieldPoison]
#guard binaryFieldResults? .pow ⟨0⟩ #[binaryFieldPoison] = some #[binaryFieldPoison]
-- An operation fails on an operand of another bitwidth or of another kind, on one or three
-- operands, and on a result type that is not a binary-field type.
#guard binaryFieldResults? .add () #[binaryFieldElement 0x57, .int 16 (.val 0x83)] = none
#guard binaryFieldResults? .mul () #[.reg ⟨0x57⟩, binaryFieldElement 0x83] = none
#guard binaryFieldResults? .add () #[binaryFieldElement 0x57] = none
#guard binaryFieldResults? .mul ()
  #[binaryFieldElement 0x57, binaryFieldElement 0x83, binaryFieldElement 0x02] = none
#guard binaryFieldResults? .add () #[binaryFieldElement 0x57, binaryFieldElement 0x83]
  (IntegerType.signless 8) = none
-- At degree 1, `inv` returns 0 at 0, where the power `0 ^ (2 ^ 1 - 2)` is 1.
#guard binaryFieldResults? .inv () #[.int 1 (.val 0#1)] (BinaryFieldType.mk 1 1#1) =
  some #[.int 1 (.val 0#1)]
-- `square`, `inv` and `pow` fail on an operand of another bitwidth or of another kind, on no
-- operand and on two operands.
#guard binaryFieldResults? .square () #[.int 16 (.val 0x57)] = none
#guard binaryFieldResults? .inv () #[.reg ⟨0x57⟩] = none
#guard binaryFieldResults? .pow ⟨5⟩ #[] = none
#guard binaryFieldResults? .inv () #[binaryFieldElement 0x57, binaryFieldElement 0x83] = none

-- The hypotheses of the equations of `add` and `mul` hold at `!binary_field.elem<8, 0x1b>`, and
-- the equations give the sum 0x57 + 0x83 = 0xd4 and the product 0x57 * 0x83 = 0xc1.
example (mem : MemoryState) :
    interpretOp' (.binary_field .add) () #[.of BinaryFieldType ⟨8, 0x1b#8⟩]
        #[.int 8 (.val 0x57#8), .int 8 (.val 0x83#8)] #[] mem =
      .ok (#[.int 8 (.val 0xd4#8)], mem, none) := by
  rw [interpretOp'_binary_field_add (type := ⟨8, 0x1b#8⟩) _ _ (by decide),
    Data.LLVM.Int.map₂_val]
  simp only [Interp.ok.injEq, Prod.mk.injEq, Array.mk.injEq, List.cons.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, Data.LLVM.Int.val.injEq, and_true, true_and]
  decide

example (mem : MemoryState) :
    interpretOp' (.binary_field .mul) () #[.of BinaryFieldType ⟨8, 0x1b#8⟩]
        #[.int 8 (.val 0x57#8), .int 8 (.val 0x83#8)] #[] mem =
      .ok (#[.int 8 (.val 0xc1#8)], mem, none) := by
  rw [interpretOp'_binary_field_mul (type := ⟨8, 0x1b#8⟩) _ _ (by decide),
    Data.LLVM.Int.map₂_val]
  simp only [Interp.ok.injEq, Prod.mk.injEq, Array.mk.injEq, List.cons.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, Data.LLVM.Int.val.injEq, and_true, true_and]
  decide

-- The hypotheses of the equations of `square`, `inv` and `pow` hold at
-- `!binary_field.elem<8, 0x1b>`. The equations give 0x57 ^ 2 = 0xa5, the inverse 0xca of 0x53
-- and 0x57 ^ 5 = 0x94.
example (mem : MemoryState) :
    interpretOp' (.binary_field .square) () #[.of BinaryFieldType ⟨8, 0x1b#8⟩]
        #[.int 8 (.val 0x57#8)] #[] mem =
      .ok (#[.int 8 (.val 0xa5#8)], mem, none) := by
  rw [interpretOp'_binary_field_square (type := ⟨8, 0x1b#8⟩) _ (by decide),
    Data.LLVM.Int.map_val]
  simp only [Interp.ok.injEq, Prod.mk.injEq, Array.mk.injEq, List.cons.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, Data.LLVM.Int.val.injEq, and_true, true_and]
  decide

example (mem : MemoryState) :
    interpretOp' (.binary_field .inv) () #[.of BinaryFieldType ⟨8, 0x1b#8⟩]
        #[.int 8 (.val 0x53#8)] #[] mem =
      .ok (#[.int 8 (.val 0xca#8)], mem, none) := by
  rw [interpretOp'_binary_field_inv (type := ⟨8, 0x1b#8⟩) _ (by decide),
    Data.LLVM.Int.map_val]
  simp only [Interp.ok.injEq, Prod.mk.injEq, Array.mk.injEq, List.cons.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, Data.LLVM.Int.val.injEq, and_true, true_and]
  decide +kernel

example (mem : MemoryState) :
    interpretOp' (.binary_field .pow) (⟨5⟩ : BinaryFieldPowProperties)
        #[.of BinaryFieldType ⟨8, 0x1b#8⟩] #[.int 8 (.val 0x57#8)] #[] mem =
      .ok (#[.int 8 (.val 0x94#8)], mem, none) := by
  rw [interpretOp'_binary_field_pow (type := ⟨8, 0x1b#8⟩) _ _ (by decide),
    Data.LLVM.Int.map_val]
  simp only [Interp.ok.injEq, Prod.mk.injEq, Array.mk.injEq, List.cons.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, Data.LLVM.Int.val.injEq, and_true, true_and]
  decide

/-! ## Axioms -/

-- The `ResultsConform` and `InterpretOp'Monotone` instances of the opcodes depend only on the
-- standard axioms of Lean.
theorem binary_field_resultsConform_interpretOp'Monotone_not_assumed (op : Binary_Field) :
    ResultsConform (.binary_field op) ∧ InterpretOp'Monotone (.binary_field op) :=
  ⟨inferInstance, inferInstance⟩

/--
info: 'Veir.binary_field_resultsConform_interpretOp'Monotone_not_assumed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binary_field_resultsConform_interpretOp'Monotone_not_assumed

-- The `InterpretCTreeMonotone` instance of the opcodes does not use
-- `OpCode.interpretCTree_monotone_assumed`.
theorem binary_field_interpretCTreeMonotone_not_assumed (op : Binary_Field) :
    InterpretCTreeMonotone (.binary_field op) :=
  inferInstance

/--
info: 'Veir.binary_field_interpretCTreeMonotone_not_assumed' depends on axioms: [propext,
CTree.Sim, Classical.choice, Quot.sound, CTree.Sim.ret, CTree.Sim.ub]
-/
#guard_msgs (whitespace := lax) in
#print axioms binary_field_interpretCTreeMonotone_not_assumed

/-! ## Verifier -/

/-- Verify a `builtin.module` holding one `binary_field.constant` of value `value` and type
`!binary_field.elem<width, 0x0>`. The function builds the operation directly, because no text
input gives the operation a `value` that is not normalized. It builds the tail `0x0` with
`ofNatLT`, as the parser does, since `0 : BitVec width` computes `2 ^ width`. -/
def verifyBinaryFieldConstant (width : Nat) (value : Int) : Except String Unit := do
  let (ctx, moduleOp) := WfIRContext.create! OpCode
  let block := ((moduleOp.getRegion! ctx.raw 0).getFirstBlock! ctx.raw).get!
  let props : BinaryFieldConstantProperties := ⟨IntegerAttr.mk value (IntegerType.signless width)⟩
  let (ctx, _) :=
    (WfRewriter.createOp! ctx Binary_Field.constant
      #[BinaryFieldType.mk width (.ofNatLT 0 (Nat.two_pow_pos width))] #[] #[] #[]
      props (some (.atEnd block))).get!
  ctx.verify moduleOp

-- The normalized values of `i<width>` are 0 and 1 for `i1` and the signed range for a wider
-- type. The verifier accepts the bounds and rejects their neighbors with the full message.
#guard ([(1, -1, false), (1, 2, false), (8, 128, false), (8, -129, false), (8, 256, false),
    (64, -2 ^ 63 - 1, false), (64, 2 ^ 63, false), (1, 0, true), (1, 1, true), (8, -128, true),
    (8, 127, true), (64, -2 ^ 63, true), (64, 2 ^ 63 - 1, true)] : List (Nat × Int × Bool)).all
  fun (width, value, valid) => verifyBinaryFieldConstant width value ==
    if valid then .ok ()
    else .error s!"binary_field.constant: value {value} is not normalized for i{width}"

-- The verifier accepts a constant of degree 16777215. It rejects the degrees 16777216, 2^32 and
-- 10^11 with the full message, and does not compute `2 ^ width`, which panics at 2^32 and 10^11.
#guard ([0, 1, -1] : List Int).all (verifyBinaryFieldConstant 16777215 · == .ok ())
#guard ([16777216, 2 ^ 32, 10 ^ 11] : List Nat).all fun width =>
  verifyBinaryFieldConstant width 1 == .error ("binary_field.constant: Expected result to have " ++
    "BinaryFieldType of degree at most 16777215, but found " ++
    s!"!binary_field.elem<{width}, 0x0> instead")

end Veir
