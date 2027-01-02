module

public import Veir.Data.ModArith.Basic

import Veir.Data.ModArith.Lemmas
import Veir.Data.LLVM.Int.Lemmas
import all Veir.Data.LLVM.Int.Basic

public section

/-!
# Correctness of the `mod_arith` to `arith` lowering

Value-level correctness of the rewrites in `ModArithToArith.lean` for `mod_arith.constant`,
`mod_arith.add`, `mod_arith.sub` and `mod_arith.mul`, with full reduction and without reduction.

A type `!mod_arith.int<q : iw>` has the modulus `q` and the width `w`, and the verifier checks
`0 < q` and `q < 2 ^ w`. Let `legalizeWidth` be the width legalization of the pass, the identity
or `Nat.nextPowerOfTwo`. The pass stores a value in an integer of the storage width
`s = legalizeWidth w`. It computes `add` and `sub` at the intermediate width
`m = legalizeWidth (w + 1)`, and `mul` at `m = legalizeWidth (2 * w)`. Both legalizations give
`w ≤ s` and `s ≤ m`, with `w < m` for `add` and `sub` and `2 * w ≤ m` for `mul`. Both are
idempotent, so the pass emits the divisor `q` of `arith.remui` at the width `legalizeWidth m = m`.

Each theorem relates two terms. The first is the value of the `mod_arith` operation, computed by
the function of `Veir.Data.ModArith` that `ModArith.interpretOp'` calls. The second composes, with
the emitted flags, the `LLVM.Int` values that the arms of `Arith.interpretOp'` compute for the
emitted `arith` operations. The operands of `add`, `sub` and `mul` have the unsigned values `a`
and `b`. Their storage integers are `a.setWidth s` and `b.setWidth s`.

The terms have the widths `w` and `s`, so the theorems compare them with `LLVM.Int.toNat?`. The
first term is not poison, so the second is not poison either. With full reduction, the theorems
also state that the divisor of the emitted `arith.remui` is not zero or poison.

No theorem covers a poison operand. The theorems for `sub` assume `b ≤ a + q`, which holds for
every subtrahend below `q`. No theorem covers a subtrahend above `a + q`. The interpreter has no
semantics for `unrealized_conversion_cast` between a `mod_arith` and an integer type. The storage
integers assume that this cast keeps the unsigned value. No theorem mentions the functions of the
pass or `Arith.interpretOp'`. The match of the terms with the emitted operations and with the arms
of `Arith.interpretOp'` rests on reading the source.

The pass lowers a binary operation tagged `reduction = "none"` without a reduction and does not
check its range. `add_lowering_none`, `sub_lowering_none` and `mul_lowering_none` assume that the
unreduced result lies in `[0, q)`, and do not derive it from `ModArithRangeAnalysis`. For an
operation `op` that is tagged when the analysis runs, the analysis result with this meaning is
`ModArithRangeAnalysis.getRange (op.getResult 0) dfCtx ≤
ModArithRangeAnalysis.canonicalRange (op.getResult 0) irCtx`. This result gives the assumption
only when the range of each operand of `op` contains the unsigned value of that operand, which no
theorem states.
-/

namespace Veir.ModArithToArith

open Veir.Data

variable {w s m n : Nat} {q : Int}

/-! ## Conversions between the storage width and the intermediate width -/

/--
The value that the operations emitted by `unpackValue` compute from a storage integer of width
`s`: `arith.extui` to the intermediate width `m` if `s < m`, and the integer itself if `s = m`.
-/
@[expose]
def unpack (x : LLVM.Int s) (m : Nat) (h : s ≤ m) : LLVM.Int m :=
  if hlt : s < m then x.zext m false hlt else x.cast (by omega)

/--
The value that the operations emitted by `packValue` compute from an integer of the intermediate
width `m`: `arith.trunci` with `nuw` to the storage width `s` if `s < m`, and the integer itself
if `s = m`. With `nuw`, the result is poison if a truncated bit is set.
-/
@[expose]
def pack (x : LLVM.Int m) (s : Nat) (h : s ≤ m) : LLVM.Int s :=
  if hlt : s < m then x.trunc s false true hlt else x.cast (by omega)

@[simp, grind =]
theorem unpack_val (v : BitVec s) (h : s ≤ m) : unpack (.val v) m h = .val (v.setWidth m) := by
  rcases Nat.lt_or_eq_of_le h with hlt | rfl <;> simp [unpack, LLVM.Int.zext, Id.run, *]

/-- Packing a value below `2 ^ s` keeps its unsigned value. -/
theorem toNat?_pack_val (v : BitVec m) (h : s ≤ m) (hv : v.toNat < 2 ^ s) :
    (pack (.val v) s h).toNat? = some v.toNat := by
  have : (v.setWidth s).setWidth m = v :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt v.isLt])
  simp only [pack, LLVM.Int.trunc, Id.run]
  grind [LLVM.Int.cast, LLVM.Int.toNat?, Nat.mod_eq_of_lt]

/-! ## Full reduction -/

/-- `emitFullReduction` followed by `packValue` gives the unsigned value `v % n`. -/
theorem toNat?_pack_urem_val (hn : 0 < n) (hns : n < 2 ^ s) (hsm : s ≤ m) (v : BitVec m) :
    (pack (LLVM.Int.urem (.val v) (LLVM.Int.constant m n)) s hsm).toNat? = some (v.toNat % n) := by
  have := Nat.pow_le_pow_right Nat.two_pos hsm
  have := Nat.mod_lt v.toNat hn
  simp only [LLVM.Int.urem, LLVM.Int.constant, Id.run]
  grind [toNat?_pack_val, BitVec.toNat_umod]

/-! ## Lowerings -/

/--
`mod_arith.constant c : !mod_arith.int<q : iw>` lowers to `arith.constant (c % q) : is`.
The two constants have the same unsigned value, for every storage width `w ≤ s`. The lowering
of `mod_arith.constant` does not read the reduction mode, so the theorem covers every mode.
-/
theorem constant_lowering (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (c : Int) :
    (LLVM.Int.constant w (Data.ModArith.constant q c)).toNat? =
      (LLVM.Int.constant s (c % q)).toNat? := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg c (Int.ne_of_gt hq))
  have := Int.emod_lt_of_pos c hq
  have := Nat.pow_le_pow_right Nat.two_pos hws
  grind [Data.ModArith.constant, LLVM.Int.toNat?_constant_of_lt]

/--
info: 'Veir.ModArithToArith.constant_lowering' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_lowering

/--
`mod_arith.add a, b` with full reduction lowers to `pack (remui (addi (unpack a) (unpack b)) q)`,
computed at the intermediate width `m`, where `w < m`. The divisor of the `remui` is not zero or
poison, and the lowered value is the value of `mod_arith.add`, for all `a` and `b`.
-/
theorem add_lowering_full (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (hsm : s ≤ m)
    (hwm : w < m) (a b : BitVec w) :
    LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant m q) = false ∧
      (Data.ModArith.add q (.val a) (.val b)).toNat? =
        (pack (LLVM.Int.urem
          (LLVM.Int.add (unpack (.val (a.setWidth s)) m hsm) (unpack (.val (b.setWidth s)) m hsm))
          (LLVM.Int.constant m q)) s hsm).toNat? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hq)
  have := Nat.pow_le_pow_right Nat.two_pos (show w + 1 ≤ m from hwm)
  have := Nat.pow_le_pow_right Nat.two_pos hws
  have : n < 2 ^ w := by exact_mod_cast hqw
  refine ⟨LLVM.Int.isUnsignedDivisionUB_constant_of_pos_of_lt (by omega) (by omega), ?_⟩
  simp only [unpack_val, LLVM.Int.add, Id.run]
  grind [Data.ModArith.toNat?_add_val, toNat?_pack_urem_val, BitVec.toNat_add_of_lt,
    BitVec.toNat_setWidth_of_le, BitVec.setWidth_setWidth]

/--
info: 'Veir.ModArithToArith.add_lowering_full' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_lowering_full

/--
`mod_arith.add a, b` without reduction lowers to `pack (addi (unpack a) (unpack b))`, computed at
the intermediate width `m`. The lowered value is the value of `mod_arith.add` if the unreduced sum
is below `q` (`hhi`).
-/
theorem add_lowering_none (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (hsm : s ≤ m)
    (a b : BitVec w) (hhi : a.toNat + b.toNat < q) :
    (Data.ModArith.add q (.val a) (.val b)).toNat? =
      (pack (LLVM.Int.add (unpack (.val (a.setWidth s)) m hsm) (unpack (.val (b.setWidth s)) m hsm))
        s hsm).toNat? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hq)
  have := Nat.mod_eq_of_lt (show a.toNat + b.toNat < n by omega)
  have := Nat.pow_le_pow_right Nat.two_pos hws
  have := Nat.pow_le_pow_right Nat.two_pos hsm
  simp only [unpack_val, LLVM.Int.add, Id.run]
  grind [Data.ModArith.toNat?_add_val, toNat?_pack_val, BitVec.toNat_add_of_lt,
    BitVec.toNat_setWidth_of_le, BitVec.setWidth_setWidth]

/--
info: 'Veir.ModArithToArith.add_lowering_none' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_lowering_none

/--
`mod_arith.sub a, b` with full reduction lowers to
`pack (remui (subi (addi (unpack a) q) (unpack b)) q)`, computed at the intermediate width `m`,
where `w < m`. The divisor of the `remui` is not zero or poison. The lowered value is the value of
`mod_arith.sub` if `b ≤ a + q` (`hlo`), which holds for every `b < q`. For `b` above `a + q` the
emitted `subi` wraps around, and the two values can differ.
-/
theorem sub_lowering_full (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (hsm : s ≤ m)
    (hwm : w < m) (a b : BitVec w) (hlo : b.toNat ≤ a.toNat + q) :
    LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant m q) = false ∧
      (Data.ModArith.sub q (.val a) (.val b)).toNat? =
        (pack (LLVM.Int.urem
          (LLVM.Int.sub
            (LLVM.Int.add (unpack (.val (a.setWidth s)) m hsm) (LLVM.Int.constant m q))
            (unpack (.val (b.setWidth s)) m hsm))
          (LLVM.Int.constant m q)) s hsm).toNat? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hq)
  have := Nat.pow_le_pow_right Nat.two_pos (show w + 1 ≤ m from hwm)
  have := Nat.pow_le_pow_right Nat.two_pos hws
  have : n < 2 ^ w := by exact_mod_cast hqw
  refine ⟨LLVM.Int.isUnsignedDivisionUB_constant_of_pos_of_lt (by omega) (by omega), ?_⟩
  simp only [unpack_val, LLVM.Int.add, LLVM.Int.sub, Id.run]
  grind [LLVM.Int.constant, Data.ModArith.toNat?_sub_val, toNat?_pack_urem_val,
    BitVec.toNat_sub_of_le, BitVec.toNat_add_of_lt, BitVec.toNat_setWidth_of_le]

/--
info: 'Veir.ModArithToArith.sub_lowering_full' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_lowering_full

/--
`mod_arith.sub a, b` without reduction lowers to `pack (subi (addi (unpack a) q) (unpack b))`,
computed at the intermediate width `m`. The lowered value is the value of `mod_arith.sub` if the
unreduced result `a + q - b` lies in `[0, q)` (`hlo` and `hhi`), that is, if `a < b ≤ a + q`.
-/
theorem sub_lowering_none (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (hsm : s ≤ m)
    (a b : BitVec w) (hlo : b.toNat ≤ a.toNat + q) (hhi : a.toNat + q - b.toNat < q) :
    (Data.ModArith.sub q (.val a) (.val b)).toNat? =
      (pack (LLVM.Int.sub
          (LLVM.Int.add (unpack (.val (a.setWidth s)) m hsm) (LLVM.Int.constant m q))
          (unpack (.val (b.setWidth s)) m hsm)) s hsm).toNat? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hq)
  have := Nat.mod_eq_of_lt (show a.toNat + n - b.toNat < n by omega)
  have := Nat.pow_le_pow_right Nat.two_pos hws
  have := Nat.pow_le_pow_right Nat.two_pos hsm
  have : n < 2 ^ w := by exact_mod_cast hqw
  -- `a + q` may wrap around at the width `m`, and subtracting `b` cancels the wrap-around.
  have : (2 ^ m - b.toNat + (a.toNat + n) % 2 ^ m) % 2 ^ m = a.toNat + n - b.toNat := by
    rw [Nat.add_mod_mod, show 2 ^ m - b.toNat + (a.toNat + n) =
      a.toNat + n - b.toNat + 2 ^ m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [unpack_val, LLVM.Int.add, LLVM.Int.sub, Id.run]
  grind [LLVM.Int.constant, Data.ModArith.toNat?_sub_val, toNat?_pack_val,
    BitVec.toNat_setWidth_of_le]

/--
info: 'Veir.ModArithToArith.sub_lowering_none' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_lowering_none

/--
`mod_arith.mul a, b` with full reduction lowers to `pack (remui (muli (unpack a) (unpack b)) q)`,
computed at the intermediate width `m`, where `2 * w ≤ m`. The divisor of the `remui` is not zero
or poison, and the lowered value is the value of `mod_arith.mul`, for all `a` and `b`.
-/
theorem mul_lowering_full (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (hsm : s ≤ m)
    (hwm : 2 * w ≤ m) (a b : BitVec w) :
    LLVM.Int.isUnsignedDivisionUB (LLVM.Int.constant m q) = false ∧
      (Data.ModArith.mul q (.val a) (.val b)).toNat? =
        (pack (LLVM.Int.urem
          (LLVM.Int.mul (unpack (.val (a.setWidth s)) m hsm) (unpack (.val (b.setWidth s)) m hsm))
          (LLVM.Int.constant m q)) s hsm).toNat? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hq)
  have := Nat.pow_le_pow_right Nat.two_pos (show w ≤ m by omega)
  have := Nat.pow_le_pow_right Nat.two_pos hws
  have : n < 2 ^ w := by exact_mod_cast hqw
  -- The product of two `w`-bit values is below `2 ^ (2 * w)`, so it does not wrap around.
  have : a.toNat * b.toNat < 2 ^ m := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' a.isLt b.isLt)
    (by rw [← Nat.pow_add, ← Nat.two_mul]; exact Nat.pow_le_pow_right Nat.two_pos hwm)
  refine ⟨LLVM.Int.isUnsignedDivisionUB_constant_of_pos_of_lt (by omega) (by omega), ?_⟩
  simp only [unpack_val, LLVM.Int.mul, Id.run]
  grind [Data.ModArith.toNat?_mul_val, toNat?_pack_urem_val, BitVec.toNat_mul_of_lt,
    BitVec.toNat_setWidth_of_le]

/--
info: 'Veir.ModArithToArith.mul_lowering_full' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lowering_full

/--
`mod_arith.mul a, b` without reduction lowers to `pack (muli (unpack a) (unpack b))`, computed at
the intermediate width `m`. The lowered value is the value of `mod_arith.mul` if the unreduced
product is below `q` (`hhi`).
-/
theorem mul_lowering_none (hq : 0 < q) (hqw : q < 2 ^ w) (hws : w ≤ s) (hsm : s ≤ m)
    (a b : BitVec w) (hhi : a.toNat * b.toNat < q) :
    (Data.ModArith.mul q (.val a) (.val b)).toNat? =
      (pack (LLVM.Int.mul (unpack (.val (a.setWidth s)) m hsm) (unpack (.val (b.setWidth s)) m hsm))
        s hsm).toNat? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hq)
  have := Nat.mod_eq_of_lt (show a.toNat * b.toNat < n by exact_mod_cast hhi)
  have := Nat.pow_le_pow_right Nat.two_pos hws
  have := Nat.pow_le_pow_right Nat.two_pos hsm
  simp only [unpack_val, LLVM.Int.mul, Id.run]
  grind [Data.ModArith.toNat?_mul_val, toNat?_pack_val, BitVec.toNat_mul_of_lt,
    BitVec.toNat_setWidth_of_le]

/--
info: 'Veir.ModArithToArith.mul_lowering_none' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lowering_none

end Veir.ModArithToArith

end
