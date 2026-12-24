module

import Veir.Interpreter.RuntimeValue.ArrayConformsSimp
import Veir.Interpreter.Refinement.Lemmas

open Veir Veir.RuntimeValue

/-! # Simplification of `ArrayConforms` with `simp`. -/

/-! Simple example of an `ArrayConforms` simplification. -/
example (operands : Array RuntimeValue) :
    ArrayConforms operands #[IntegerType.signless 32, IntegerType.signless 64] ↔
    ∃ x y, operands = #[.int (IntegerType.signless 32).bitwidth x,
      .int (IntegerType.signless 64).bitwidth y] := by
  simp

/-! Simplification of multiple type attributes in an array. -/
example (operands : Array RuntimeValue) (i : IntegerType) (b : LLVM.ByteType)
    (f : FloatType) (m : ModArithType) (r : RegisterType) (p : LLVM.PointerType)
    (felt : FeltType) :
    ArrayConforms operands #[.of IntegerType i, .of LLVM.ByteType b, .of FloatType f,
      .of ModArithType m, .of RegisterType r, .of LLVM.PointerType p, .of FeltType felt] ↔
    ∃ vi vb vf vm vr vp vfelt, felt.IsCanonical vfelt ∧
      operands = #[.int i.bitwidth vi, .byte b.bitwidth vb, .float f vf,
        .int m.modulus.type.bitwidth vm, .reg vr, .addr vp, .felt felt vfelt] := by
  simp

/-! Unknown type attributes remain unconstrained. -/
example (operands : Array RuntimeValue) (unknown : TypeAttr) (felt : FeltType)
    (i : IntegerType) :
    ArrayConforms operands #[.of FeltType felt, unknown, .of IntegerType i] ↔
    ∃ x, felt.IsCanonical x ∧
      ∃ v, Conforms v unknown ∧
        ∃ y, operands = #[.felt felt x, v, .int i.bitwidth y] := by
  simp

example (operands : Array RuntimeValue) : ArrayConforms operands #[] ↔ operands = #[] := by
  simp

/-! Tensor values simplify through `Conforms.tensorType`. -/
example (operands : Array RuntimeValue) (t : TensorType) :
    ArrayConforms operands #[.of TensorType t] ↔
    ∃ elems,
      (elems.size = t.numElements ∧
        ∃ h : t.elementType.isType, ∀ e ∈ elems, Conforms e ⟨t.elementType, h⟩) ∧
      operands = #[.tensor t.shape elems] := by
  simp

/-! I/O address values simplify through `Conforms.ioAddressType`. -/
example (operands : Array RuntimeValue) (t : Io.AddressType) :
    ArrayConforms operands #[.of Io.AddressType t] ↔ ∃ a, operands = #[.ioAddr a] := by
  simp

example (v : RuntimeValue) (t : Io.AddressType) (h : Conforms v (.of Io.AddressType t)) :
    ∃ a, v = .ioAddr a := by
  grind

/-! # Simplification of `isRefinedBy` with `simp` and `grind`. -/

/-! I/O addresses refine exactly when they are equal. -/
example (a b : Nat) : RuntimeValue.ioAddr a ⊒ .ioAddr b ↔ a = b := by
  simp

example (a b : Nat) (h : RuntimeValue.ioAddr a ⊒ .ioAddr b) : a = b := by
  grind

/-! Vectors refine lane by lane, at the same lane width and lane count. -/
example (x y : Data.LLVM.Int 8) : RuntimeValue.vec 8 #[x] ⊒ .vec 8 #[y] ↔ x ⊒ y := by
  simp

example : RuntimeValue.vec 8 #[.poison, .val 3] ⊒ .vec 8 #[.val 11, .val 3] := by
  grind [Data.LLVM.Int.isRefinedBy_eq]

example : ¬ RuntimeValue.vec 8 #[.val 11] ⊒ .vec 8 #[.poison] := by
  simp [Data.LLVM.Int.isRefinedBy_eq]

example : ¬ RuntimeValue.vec 8 #[.poison] ⊒ .vec 8 #[.poison, .poison] := by
  simp

example : ¬ RuntimeValue.vec 8 #[.poison] ⊒ .vec 16 #[.poison] := by
  simp
