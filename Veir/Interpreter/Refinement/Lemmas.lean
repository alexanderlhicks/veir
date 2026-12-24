module

public import Veir.Interpreter.Refinement.Basic

import all Veir.Interpreter.Refinement.Basic
import all Veir.Interpreter.RuntimeValue.Member
import Veir.Data.LLVM.Byte.Lemmas
import Veir.Data.LLVM.Ptr.Lemmas

public section

namespace Veir
open Veir.Data
open Veir.Data (Pointer)
open Veir.Data.LLVM (Ptr)

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-! ## Constructor equations for `isRefinedBy`

Simplification lemmas for `isRefinedBy` for the constructor cases. -/

@[simp, grind =]
theorem RuntimeValue.isRefinedBy_int_iff {bw bw' : Nat} {s : Data.LLVM.Int bw}
    {t : Data.LLVM.Int bw'} :
    RuntimeValue.int bw s ⊒ .int bw' t ↔ ∃ h : bw = bw', s.cast h ⊒ t := by
  rw [RuntimeValue.isRefinedBy.eq_def]

@[simp, grind =]
theorem RuntimeValue.isRefinedBy_byte_iff {bw bw' : Nat} {s : Data.LLVM.Byte bw}
    {t : Data.LLVM.Byte bw'} :
    RuntimeValue.byte bw s ⊒ .byte bw' t ↔ ∃ h : bw = bw', s.cast h ⊒ t := by
  rw [RuntimeValue.isRefinedBy.eq_def]

@[simp, grind =]
theorem RuntimeValue.isRefinedBy_addr_iff {s t : Data.LLVM.Ptr} :
    RuntimeValue.addr s ⊒ .addr t ↔ s ⊒ t := by
  rw [RuntimeValue.isRefinedBy.eq_def]

@[simp, grind =]
theorem RuntimeValue.isRefinedBy_reg_iff {s t : Data.RISCV.Reg} :
    RuntimeValue.reg s ⊒ .reg t ↔ s = t := by
  rw [RuntimeValue.isRefinedBy.eq_def]

@[simp, grind =]
theorem RuntimeValue.isRefinedBy_felt_iff {ft ft' : FeltType} {s t : Nat} :
    RuntimeValue.felt ft s ⊒ .felt ft' t ↔ ft = ft' ∧ s = t := by
  rw [RuntimeValue.isRefinedBy.eq_def]

@[simp, grind =]
theorem RuntimeValue.isRefinedBy_float_iff {ty ty' : FloatType}
    {s : Data.LLVM.Float ty.format} {t : Data.LLVM.Float ty'.format} :
    RuntimeValue.float ty s ⊒ .float ty' t ↔
      ∃ (h : ty = ty'), s ⊒ h ▸ t := by
  rw [RuntimeValue.isRefinedBy.eq_def]

/--
  Same-shape tensors refine exactly when their flat elements refine pointwise.
  Differently shaped tensors never refine.
-/
@[simp, grind =]
theorem RuntimeValue.isRefinedBy_tensor_iff {sShape tShape : Array Nat}
    {xs ys : Array RuntimeValue} :
    RuntimeValue.tensor sShape xs ⊒ .tensor tShape ys ↔
      sShape = tShape ∧ xs ⊒ ys := by
  rw [RuntimeValue.isRefinedBy, RuntimeValue.arrayIsRefinedBy]
  constructor
  · rintro ⟨rfl, hsize, h⟩; exact ⟨rfl, hsize, fun i hi => by simpa [getElem!_pos, hi] using h ⟨i, hi⟩⟩
  · rintro ⟨rfl, hsize, h⟩; exact ⟨rfl, hsize, fun i => by simpa [getElem!_pos, i.isLt] using h i.val i.isLt⟩

/-- When the source is a tensor, characterize refinement to an arbitrary target value. -/
@[simp low, grind =]
theorem RuntimeValue.isRefinedBy_tensor_other_iff {sShape : Array Nat} {xs : Array RuntimeValue}
    (tv : RuntimeValue) :
    RuntimeValue.tensor sShape xs ⊒ tv ↔
      ∃ xt,
        tv = RuntimeValue.tensor sShape xt ∧
          xs.size = xt.size ∧
            ∀ i : Fin xs.size, isRefinedBy xs[i] xt[i.val]! := by
  cases tv <;> grind [RuntimeValue.isRefinedBy]

/--
  Records refine exactly when they have the same number of members and their members refine
  pointwise.
-/
@[simp, grind =]
theorem RuntimeValue.isRefinedBy_record_iff {xs ys : Array RuntimeValue} :
    RuntimeValue.record xs ⊒ .record ys ↔ xs ⊒ ys := by
  rw [RuntimeValue.isRefinedBy, RuntimeValue.arrayIsRefinedBy]
  constructor
  · rintro ⟨hsize, h⟩; exact ⟨hsize, fun i hi => by simpa [getElem!_pos, hi] using h ⟨i, hi⟩⟩
  · rintro ⟨hsize, h⟩; exact ⟨hsize, fun i => by simpa [getElem!_pos, i.isLt] using h i i.isLt⟩

/--
  A value refines a record exactly when it is a record with the same number of members whose
  members refine pointwise.
-/
@[simp low, grind =]
theorem RuntimeValue.record_isRefinedBy_iff {xs : Array RuntimeValue} {tv : RuntimeValue} :
    RuntimeValue.record xs ⊒ tv ↔ ∃ ys, tv = .record ys ∧ xs ⊒ ys := by
  cases tv <;> simp [RuntimeValue.isRefinedBy]

/-! ## Reflexivity  -/

@[simp, grind .]
theorem RuntimeValue.isRefinedBy_refl (v : RuntimeValue) : v ⊒ v := by
  cases v
  case tensor shape xs =>
    rw [RuntimeValue.isRefinedBy]
    exact ⟨rfl, rfl, fun i => by simpa using RuntimeValue.isRefinedBy_refl xs[i]⟩
  case record xs =>
    rw [RuntimeValue.isRefinedBy]
    exact ⟨rfl, fun i => by simpa using RuntimeValue.isRefinedBy_refl xs[i]⟩
  all_goals grind [RuntimeValue.isRefinedBy]
termination_by v

@[simp, grind .]
theorem RuntimeValue.arrayIsRefinedBy_refl (a : Array RuntimeValue) : a ⊒ a := by
  simp [arrayIsRefinedBy]

@[simp, grind .]
theorem RuntimeValue.arrayIsRefinedBy_nil :
    #[] ⊒ #[] := by
  simp [arrayIsRefinedBy]

@[simp, grind =]
theorem RuntimeValue.arrayIsRefinedBy_singleton {a b : RuntimeValue} :
    #[a] ⊒ #[b] ↔ a ⊒ b := by
  simp [arrayIsRefinedBy]

@[simp, grind =]
theorem RuntimeValue.arrayIsRefinedBy_cons {a b : RuntimeValue} {as bs : List RuntimeValue} :
    List.toArray (a :: as) ⊒ List.toArray (b :: bs) ↔
    a ⊒ b ∧ List.toArray as ⊒ List.toArray bs := by
  simp [arrayIsRefinedBy]
  constructor
  · rintro ⟨h₁, h₂⟩
    grind [h₂ 0]
  · grind

@[simp, grind .]
theorem MemoryByte.isRefinedBy_refl (b : MemoryByte) : b ⊒ b := by
  simp only [MemoryByte.isRefinedBy]
  bv_normalize
  grind

@[simp, grind .]
theorem MemoryState.isRefinedBy_refl (m : MemoryState) :
    m ⊒ m :=
  ⟨⟨rfl, fun _ => MemoryByte.isRefinedBy_refl _⟩, rfl⟩

/-- Refinement preserves memory-object identities and layout. -/
theorem MemoryState.isRefinedBy.objects_eq {source target : MemoryState}
    (refines : source ⊒ target) : source.objects = target.objects := refines.1.1

/-- Refinement preserves the symbol-to-object table. -/
theorem MemoryState.isRefinedBy.globals_eq {source target : MemoryState}
    (refines : source ⊒ target) : source.globals = target.globals := refines.2

/-- Each stored byte becomes at least as defined. -/
theorem MemoryState.isRefinedBy.byte_refines {source target : MemoryState}
    (refines : source ⊒ target) (address : UInt64) : source.byte address ⊒ target.byte address :=
  refines.1.2 address

/-- Exact memory agreement is a special case of memory refinement. -/
theorem MemoryState.isRefinedBy_of_eq {source target : MemoryState} (same : source = target) : source ⊒ target := by
  subst target
  exact MemoryState.isRefinedBy_refl source

@[simp, grind .]
theorem FunctionResult.isRefinedBy_refl (r : MemoryState × Array RuntimeValue) : r ⊒ r := by
  simp [FunctionResult.isRefinedBy]

@[simp, grind .]
theorem Interp.isRefinedBy_refl_of_ne_fail {α : Type} {R : α → α → Prop}
    (hR : ∀ a, R a a) (x : Interp α) (neFail : x.isFail = false) : Interp.isRefinedBy R x x := by
  rcases x with _ | _ | x <;> grind [Interp.isRefinedBy]

@[simp, grind .]
theorem VariableState.isRefinedBy_refl
    {ctx : WfIRContext OpInfo} {state : VariableState ctx} :
    state.isRefinedBy state id := by
  grind [VariableState.isRefinedBy]

@[simp, grind .]
theorem InterpreterState.isRefinedBy_refl
    {ctx : WfIRContext OpInfo} {state : InterpreterState ctx} :
    state.isRefinedBy state id := by
  grind [InterpreterState.isRefinedBy, VariableState.isRefinedBy]

@[simp, grind .]
theorem VariableState.isRefinedByAt_refl
    {ctx : WfIRContext OpInfo} (state : VariableState ctx) (point : RefinementPoint)
    (pointIn : point.InBounds ctx.raw) :
    state.isRefinedByAt state id point point pointIn pointIn := by
  grind [VariableState.isRefinedByAt]

@[simp, grind .]
theorem InterpreterState.isRefinedByAt_refl
    {ctx : WfIRContext OpInfo} (state : InterpreterState ctx) (point : RefinementPoint)
    (pointIn : point.InBounds ctx.raw) :
    state.isRefinedByAt state id point point pointIn pointIn :=
  ⟨MemoryState.isRefinedBy_refl _, VariableState.isRefinedByAt_refl _ _ pointIn⟩

@[simp, grind .]
theorem ControlFlowAction.isRefinedBy_refl (cf : ControlFlowAction) : cf ⊒ cf := by
  cases cf <;> simp [ControlFlowAction.isRefinedBy]

@[simp, grind .]
theorem ControlFlowAction.optionIsRefinedBy_refl (cf : Option ControlFlowAction) :
    ControlFlowAction.optionIsRefinedBy cf cf := by
  cases cf with
  | none => trivial
  | some a => cases a <;> simp [ControlFlowAction.optionIsRefinedBy, ControlFlowAction.isRefinedBy]

@[simp, grind .]
theorem OperationResult.isRefinedBy_refl
    (r : Array RuntimeValue × MemoryState × Option ControlFlowAction) :
    OperationResult.isRefinedBy r r := by
  simp [OperationResult.isRefinedBy, ControlFlowAction.optionIsRefinedBy_refl]

@[grind .]
theorem Interp.isRefinedBy_refl_operationResult
    (x : Interp (Array RuntimeValue × MemoryState × Option ControlFlowAction)) :
    Interp.isRefinedBy OperationResult.isRefinedBy x x := by
  cases x <;> simp [Interp.isRefinedBy]

/-! ## Transitivity -/

theorem RuntimeValue.isRefinedBy_trans {v₁ v₂ v₃ : RuntimeValue}
    (h12 : v₁ ⊒ v₂) (h23 : v₂ ⊒ v₃) : v₁ ⊒ v₃ := by
  cases v₁
  case tensor sShape xs =>
    cases v₂ <;> cases v₃ <;>
      unfold RuntimeValue.isRefinedBy at h12 h23 ⊢ <;> try contradiction
    next tShape ys uShape zs =>
      refine ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, fun i => ?_⟩
      have hi : i.val < ys.size := by omega
      apply RuntimeValue.isRefinedBy_trans (h12.2.2 i)
      simpa [getElem!_pos, hi] using h23.2.2 ⟨i.val, hi⟩
  case record xs =>
    obtain ⟨ys, rfl, hsize12, h12⟩ := record_isRefinedBy_iff.mp h12
    obtain ⟨zs, rfl, hsize23, h23⟩ := record_isRefinedBy_iff.mp h23
    refine isRefinedBy_record_iff.mpr ⟨hsize12.trans hsize23, fun i hi => ?_⟩
    have hj : i < ys.size := by omega
    simpa [hi] using
      RuntimeValue.isRefinedBy_trans (v₁ := xs[i]) (by simpa [hi] using h12 i hi) (h23 i hj)
  all_goals grind [RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy_trans,
      cases RuntimeValue, LLVM.Byte.isRefinedBy_trans, LLVM.Float.isRefinedBy_trans]
termination_by v₁

theorem MemoryByte.isRefinedBy_trans {b1 b2 b3 : MemoryByte}
    (h12 : b1 ⊒ b2) (h23 : b2 ⊒ b3) : b1 ⊒ b3 := by
  simp only [MemoryByte.isRefinedBy] at *
  bv_normalize
  grind

theorem MemoryState.isRefinedBy_trans {m1 m2 m3 : MemoryState}
    (h12 : m1 ⊒ m2) (h23 : m2 ⊒ m3) : m1 ⊒ m3 :=
  ⟨⟨h12.1.1.trans h23.1.1, fun addr => MemoryByte.isRefinedBy_trans (h12.1.2 addr) (h23.1.2 addr)⟩,
    h12.2.trans h23.2⟩

theorem RuntimeValue.arrayIsRefinedBy_trans {a b c : Array RuntimeValue}
    (h12 : a ⊒ b) (h23 : b ⊒ c) : a ⊒ c := by
  grind [RuntimeValue.arrayIsRefinedBy, RuntimeValue.isRefinedBy_trans]

theorem FunctionResult.isRefinedBy_trans {r₁ r₂ r₃ : MemoryState × Array RuntimeValue}
    (h12 : r₁ ⊒ r₂) (h23 : r₂ ⊒ r₃) : r₁ ⊒ r₃ := by
  exact ⟨MemoryState.isRefinedBy_trans h12.1 h23.1, RuntimeValue.arrayIsRefinedBy_trans h12.2 h23.2⟩

theorem ControlFlowAction.isRefinedBy_trans {a b c : ControlFlowAction}
    (ab : a ⊒ b) (bc : b ⊒ c) : a ⊒ c := by
  cases a <;> cases b <;> cases c <;>
    simp only [ControlFlowAction.isRefinedBy] at ab bc ⊢ <;>
    grind [RuntimeValue.arrayIsRefinedBy_trans]

theorem ControlFlowAction.optionIsRefinedBy_trans {a b c : Option ControlFlowAction}
    (ab : ControlFlowAction.optionIsRefinedBy a b)
    (bc : ControlFlowAction.optionIsRefinedBy b c) :
    ControlFlowAction.optionIsRefinedBy a c := by
  cases a <;> cases b <;> cases c <;>
    simp_all only [ControlFlowAction.optionIsRefinedBy] <;>
    grind [ControlFlowAction.isRefinedBy_trans]

/-- Operation-result refinement composes through values, memory, and control flow. -/
theorem OperationResult.isRefinedBy_trans
    {a b c : Array RuntimeValue × MemoryState × Option ControlFlowAction}
    (ab : OperationResult.isRefinedBy a b) (bc : OperationResult.isRefinedBy b c) :
    OperationResult.isRefinedBy a c :=
  ⟨RuntimeValue.arrayIsRefinedBy_trans ab.1 bc.1,
    MemoryState.isRefinedBy_trans ab.2.1 bc.2.1,
    ControlFlowAction.optionIsRefinedBy_trans ab.2.2 bc.2.2⟩

theorem Interp.isRefinedBy_trans {α : Type} {R : α → α → Prop}
    (hR : ∀ a b c, R a b → R b c → R a c)
    {v₁ v₂ v₃ : Interp α}
    (h₁₂ : Interp.isRefinedBy R v₁ v₂) (h₂₃ : Interp.isRefinedBy R v₂ v₃) :
    Interp.isRefinedBy R v₁ v₃ := by
  simp only [isRefinedBy] at h₁₂ h₂₃ ⊢
  rcases v₁ with _ | (v₁ | _) <;>
  rcases v₂ with _ | (v₂ | _) <;>
  rcases v₃ with _ | (v₃ | _) <;>
  grind

theorem FunctionOp.isRefinedBy_trans
    (h12 : isRefinedBy func₁ func₂ op₁In op₂In)
    (h23 : isRefinedBy func₂ func₃ op₂In op₃In) :
    isRefinedBy func₁ func₃ op₁In op₃In := by
  grind [isRefinedBy, Interp.isRefinedBy_trans, FunctionResult.isRefinedBy_trans]

theorem OperationPtr.isRefinedByAsFunction_trans
    (h12 : isRefinedByAsFunction op₁ ctx₁ op₂ ctx₂ op₁In op₂In)
    (h23 : isRefinedByAsFunction op₂ ctx₂ op₃ ctx₃ op₂In op₃In) :
    isRefinedByAsFunction op₁ ctx₁ op₃ ctx₃ op₁In op₃In := by
  grind [isRefinedByAsFunction, FunctionOp.isRefinedBy_trans]

theorem OperationPtr.isModuleRefinedBy_trans
    (h12 : isModuleRefinedBy mod₁ ctx₁ mod₂ ctx₂)
    (h23 : isModuleRefinedBy mod₂ ctx₂ mod₃ ctx₃) :
    isModuleRefinedBy mod₁ ctx₁ mod₃ ctx₃ := by
  grind [isModuleRefinedBy, isRefinedByAsFunction_trans]

/-! ## Inversion

Inversion lemmas for `RuntimeValue.isRefinedBy`: given a refinement hypothesis `v ⊒ tv`
where the source value `v` has a known constructor, these lemmas recover the shape of the
target value `tv`.
-/

/--
A runtime value `tv` that refines an integer runtime value `v` is itself an integer of the same
width, and the underlying integer value refines `v`.
-/
theorem RuntimeValue.int_of_isRefinedBy {bw : Nat} {v : Data.LLVM.Int bw} {tv : RuntimeValue}
    (h : RuntimeValue.int bw v ⊒ tv) :
    ∃ t : Data.LLVM.Int bw, tv = RuntimeValue.int bw t ∧ v ⊒ t := by
  cases tv <;> grind [RuntimeValue.isRefinedBy]

/--
A runtime value `tv` that refines a byte runtime value `v` is itself a byte of the same
width, and the underlying byte value refines `v`.
-/
theorem RuntimeValue.byte_of_isRefinedBy {bw : Nat} {v : Data.LLVM.Byte bw} {tv : RuntimeValue}
    (h : RuntimeValue.byte bw v ⊒ tv) :
    ∃ t : Data.LLVM.Byte bw, tv = RuntimeValue.byte bw t ∧ v ⊒ t := by
  cases tv <;> grind [RuntimeValue.isRefinedBy]

/--
A runtime value `tv` that refines a float runtime value `v` is itself a float of the same type,
and the underlying float value refines `v`.
-/
theorem RuntimeValue.float_of_isRefinedBy {ty : FloatType} {v : Data.LLVM.Float ty.format}
    {tv : RuntimeValue}
    (h : RuntimeValue.float ty v ⊒ tv) :
    ∃ t : Data.LLVM.Float ty.format, tv = RuntimeValue.float ty t ∧ v ⊒ t := by
  cases tv <;> grind [RuntimeValue.isRefinedBy]

/-- A non-poison pointer value is refined only by itself. -/
theorem RuntimeValue.addr_val_isRefinedBy_iff {p : Data.Pointer} {tv : RuntimeValue} :
    RuntimeValue.addr (.val p) ⊒ tv ↔ tv = RuntimeValue.addr (.val p) := by
  cases tv <;> simp only [RuntimeValue.isRefinedBy, reduceCtorEq, RuntimeValue.addr.injEq]
  exact Data.LLVM.Ptr.val_isRefinedBy_iff

/-- A non-poison integer value is refined only by itself. -/
@[simp]
theorem RuntimeValue.int_val_isRefinedBy_iff {bw : Nat} {v : BitVec bw} {tv : RuntimeValue} :
    RuntimeValue.int bw (.val v) ⊒ tv ↔ tv = RuntimeValue.int bw (.val v) := by
  cases tv <;> grind [RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy_eq, cases Data.LLVM.Int]

/-- A runtime value `tv` that refines a register runtime value `v` is equal to it. -/
theorem RuntimeValue.reg_of_isRefinedBy {v : Data.RISCV.Reg} {tv : RuntimeValue}
    (h : RuntimeValue.reg v ⊒ tv) :
    tv = RuntimeValue.reg v := by
  cases tv <;> grind [RuntimeValue.isRefinedBy]

/-- An array of one value is refined by the arrays of one value that refines it. -/
@[simp]
theorem RuntimeValue.singleton_isRefinedBy_iff {v : RuntimeValue} {b : Array RuntimeValue} :
    #[v] ⊒ b ↔ ∃ w, b = #[w] ∧ v ⊒ w := by
  cases b; grind [arrayIsRefinedBy, List.length_eq_one_iff]

/--
A register runtime value can only be refined by itself, so operand arrays that consist purely of
registers are refined only by themselves.
-/
theorem RuntimeValue.eq_of_arrayIsRefinedBy_of_regs {a b : Array RuntimeValue}
    (h : a ⊒ b) (hregs : ∀ v ∈ a, ∃ r, v = .reg r) : b = a := by
  grind [arrayIsRefinedBy, reg_of_isRefinedBy, Array.getElem_mem]

/-- `target`, a refinement of `source`, conforms to every type `source` conforms to. -/
theorem RuntimeValue.Conforms.of_isRefinedBy {source target : RuntimeValue}
    {type : TypeAttr} (hConforms : source.Conforms type) (hRefined : source ⊒ target) :
    target.Conforms type := by
  cases source with
  | tensor sShape xs =>
    obtain ⟨ys, rfl, hsize, helems⟩ := (isRefinedBy_tensor_other_iff target).mp hRefined
    rw [Conforms.tensor] at hConforms ⊢
    obtain ⟨t, htype, hshape, hnum, h, hxs⟩ := hConforms
    refine ⟨t, htype, hshape, hsize.symm.trans hnum, h, fun i => ?_⟩
    have hi : i.val < xs.size := by omega
    exact RuntimeValue.Conforms.of_isRefinedBy (hxs ⟨i, hi⟩)
      (by simpa [getElem!_pos, i.isLt] using helems ⟨i, hi⟩)
  | record xs =>
    obtain ⟨ys, rfl, hsize, helems⟩ := record_isRefinedBy_iff.mp hRefined
    rw [Conforms.record] at hConforms ⊢
    obtain ⟨t, rfl, hnum, hxs⟩ := hConforms
    refine ⟨t, rfl, hsize.symm.trans hnum, fun i => ?_⟩
    have hi : i.val < xs.size := by omega
    obtain ⟨h, hx⟩ := hxs ⟨i, hi⟩
    exact ⟨h, RuntimeValue.Conforms.of_isRefinedBy hx (by simpa [hi] using helems i hi)⟩
  | _ =>
    cases target <;> unfold RuntimeValue.isRefinedBy at hRefined <;>
      (try exact hRefined.elim) <;>
      unfold RuntimeValue.Conforms at hConforms ⊢ <;>
      split at hConforms <;> (try exact hConforms.elim) <;> rename_i heq <;> cases heq
    all_goals first
      | trivial
      | (obtain ⟨rfl, -⟩ := hRefined; exact hConforms)
      | (obtain ⟨rfl, rfl⟩ := hRefined; exact hConforms)
termination_by source

/-! ## Interp refinements -/

/-- `fail` is refined by any value. -/
@[simp, grind .]
theorem Interp.isRefinedBy_fail_target :
    Interp.isRefinedBy R (.fail op) target := by
  simp [Interp.isRefinedBy]

/-- `ub` is refined by any value. -/
@[simp, grind .]
theorem Interp.isRefinedBy_ub_target :
    Interp.isRefinedBy R (.ub op) target := by
  simp only [Interp.isRefinedBy]

/-- `ok` is only refined by `ok` values that satisfy the given refinement relation. -/
@[simp, grind =]
theorem Interp.isRefinedBy_ok_target_iff :
    Interp.isRefinedBy R (.ok sourceRes) target ↔
    ∃ targetRes, target = .ok targetRes ∧ R sourceRes targetRes := by
  simp only [Interp.isRefinedBy]
  rcases target with _ | (_ | _) <;> grind

/-! ## ValueMapping -/

/-- Applying a value mapping to an array preserves its size. -/
@[simp, grind =]
theorem ValueMapping.applyToArray_size {ctx ctx' : WfIRContext OpInfo} (mapping : ValueMapping ctx ctx')
    (vals : Array ValuePtr) (valsIn : ∀ v ∈ vals, v.InBounds ctx.raw) :
    (mapping.applyToArray vals valsIn).size = vals.size := by
  simp [ValueMapping.applyToArray]

/-- Extensibility theorem for value mappings mapping `op` results to `op'` results. -/
theorem ValueMapping.applyToArray_getResults!_ext
    {ctx ctx' : WfIRContext OpInfo} {op op' : OperationPtr}
    {mapping : ValueMapping ctx ctx'}
    (opIn : op.InBounds ctx.raw)
    (hResults : mapping.applyToArray (op.getResults! ctx.raw) = op'.getResults! ctx'.raw) :
    ∀ (i : Nat) (hi : i < op.getNumResults! ctx.raw),
      (mapping ⟨op.getResult i, (by grind)⟩).val = op'.getResult i := by
  intro i hi
  simp only [applyToArray, Array.ext_iff, Array.size_map, Array.size_attach,
    OperationPtr.getResults!.size_eq_getNumResults!, Array.getElem_map,
    Array.getElem_attach] at hResults
  grind

/-- If a value mapping reflects results from `op` to `op'`, then values that are not in
`op` results are not mapped to values in `op'` results. -/
@[grind .]
theorem ValueMapping.ReflectsResults.not_mem_getResults
    {ctx ctx' : WfIRContext OpInfo} {mapping : ValueMapping ctx ctx'} {op op' : OperationPtr}
    {val : ValuePtr} (valIn : val.InBounds ctx.raw)
    (hReflect : mapping.ReflectsResults op op')
    (hNotMem : val ∉ op.getResults! ctx.raw) :
    (mapping ⟨val, valIn⟩).val ∉ op'.getResults! ctx'.raw := by
  intro hmem
  simp only [OperationPtr.getResults!.mem_iff_exists_index] at hmem
  have ⟨index, hindex, heq⟩ := hmem
  grind [OperationPtr.getResults!.mem_iff_exists_index, hReflect val valIn index heq.symm]

/-! ## Greatest lower bound under refinement -/

section GreatestLowerBound
open Veir.Data.LLVM

/-- The least value both refine to, if there is one. -/
@[expose] def RuntimeValue.glb? (c d : RuntimeValue) : Option RuntimeValue :=
  match c, d with
  | .int w x, .int w' y =>
    if h : w = w' then ((x.cast h).glb? y).map (.int w') else none
  | .byte w x, .byte w' y =>
    if h : w = w' then ((x.cast h).glb? y).map (.byte w') else none
  | .addr p, .addr q => (p.glb? q).map .addr
  | .float ty x, .float ty' y =>
    if h : ty = ty' then ((h ▸ x : Data.LLVM.Float ty'.format).glb? y).map (.float ty') else none
  | .tensor sShape xs, .tensor tShape ys =>
    if sShape = tShape ∧ xs.size = ys.size then
      (Array.ofFnM fun i : Fin xs.size => glb? xs[i] ys[i.val]!).map (.tensor sShape)
    else none
  | .record xs, .record ys =>
    if xs.size = ys.size then
      (Array.ofFnM fun i : Fin xs.size => glb? xs[i] ys[i.val]!).map .record
    else none
  | c, d => if c = d then some c else none
termination_by c

/-- `RuntimeValue.glb?` is a lower bound: what it returns refines both values. -/
theorem RuntimeValue.glb?_isRefinedBy {c d m : RuntimeValue} (h : c.glb? d = some m) :
    c ⊒ m ∧ d ⊒ m := by
  cases c <;> cases d <;> unfold RuntimeValue.glb? at h
  case tensor.tensor sShape xs tShape ys =>
    split at h
    · next hs =>
        obtain ⟨rfl, hsizeEq⟩ := hs
        simp only [Option.map_eq_some_iff, Array.ofFnM_option_eq_some_iff] at h
        obtain ⟨ms, ⟨hsize, hm⟩, rfl⟩ := h
        have elem (i : Fin xs.size) := RuntimeValue.glb?_isRefinedBy (hm i)
        rw [RuntimeValue.isRefinedBy, RuntimeValue.isRefinedBy]
        refine ⟨⟨rfl, hsize, fun i => (elem i).1⟩, ⟨rfl, hsizeEq.symm.trans hsize, fun i => ?_⟩⟩
        have hi : i.val < xs.size := by omega
        simpa [getElem!_pos, hi] using (elem ⟨i, hi⟩).2
    · cases h
  case record.record xs ys =>
    split at h
    · next hsizeEq =>
        simp only [Option.map_eq_some_iff, Array.ofFnM_option_eq_some_iff] at h
        obtain ⟨ms, ⟨hsize, hm⟩, rfl⟩ := h
        have left (i : Fin xs.size) := (RuntimeValue.glb?_isRefinedBy (hm i)).left
        have right (i : Fin xs.size) := (RuntimeValue.glb?_isRefinedBy (hm i)).right
        rw [RuntimeValue.isRefinedBy, RuntimeValue.isRefinedBy]
        refine ⟨⟨hsize, left⟩, ⟨hsizeEq.symm.trans hsize, fun i => ?_⟩⟩
        have hi : i.val < xs.size := by omega
        simpa [getElem!_pos, hi] using right ⟨i, hi⟩
    · cases h
  case int.int w x w' y =>
    split at h
    · next hw =>
      subst hw
      simp only [Data.LLVM.Int.cast_self, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨hx, hy⟩ := LLVM.Int.glb?_isRefinedBy hm
      rw [RuntimeValue.isRefinedBy, RuntimeValue.isRefinedBy]
      exact ⟨⟨rfl, by simpa using hx⟩, ⟨rfl, by simpa using hy⟩⟩
    · cases h
  case byte.byte w x w' y =>
    split at h
    · next hw =>
      subst hw
      simp only [Byte.cast_self, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨hx, hy⟩ := Byte.glb?_isRefinedBy hm
      rw [RuntimeValue.isRefinedBy, RuntimeValue.isRefinedBy]
      exact ⟨⟨rfl, by simpa using hx⟩, ⟨rfl, by simpa using hy⟩⟩
    · cases h
  case addr.addr p q =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have := LLVM.Ptr.glb?_isRefinedBy hm
    rw [RuntimeValue.isRefinedBy, RuntimeValue.isRefinedBy]
    exact this
  case float.float ty x ty' y =>
    split at h
    · next hty =>
      subst hty
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa [RuntimeValue.isRefinedBy] using LLVM.Float.glb?_isRefinedBy hm
    · cases h
  all_goals
    split at h
    · next he =>
      cases h; cases he <;>
        exact ⟨RuntimeValue.isRefinedBy_refl _, RuntimeValue.isRefinedBy_refl _⟩
    · cases h
termination_by c

/--
`RuntimeValue.glb?` is the greatest lower bound: every value that refines both refines what
`glb?` returns.
-/
theorem RuntimeValue.glb?_greatest {c d e : RuntimeValue} (hc : c ⊒ e) (hd : d ⊒ e) :
    ∃ m, c.glb? d = some m ∧ m ⊒ e := by
  cases c <;> cases d <;> cases e <;> unfold RuntimeValue.isRefinedBy at hc hd <;>
    (try exact hc.elim) <;> (try exact hd.elim)
  case tensor.tensor.tensor sShape xs tShape ys uShape zs =>
    obtain ⟨rfl, hsizeC, hcElem⟩ := hc
    obtain ⟨rfl, hsizeD, hdElem⟩ := hd
    have hs : xs.size = ys.size := hsizeC.trans hsizeD.symm
    have elem (i : Fin xs.size) :
        ∃ m, xs[i].glb? ys[i.val]! = some m ∧ m ⊒ zs[i.val]! := by
      have hi : i.val < ys.size := by omega
      exact RuntimeValue.glb?_greatest (hcElem i) (by
        simpa [getElem!_pos, hi] using hdElem ⟨i.val, hi⟩)
    obtain ⟨ms, hm⟩ := Array.exists_ofFnM_option_eq_some_iff.mpr
      (fun i => let ⟨m, hm, _⟩ := elem i; ⟨m, hm⟩)
    obtain ⟨hsize, hget⟩ := Array.ofFnM_option_eq_some_iff.mp hm
    refine ⟨_, by simp only [RuntimeValue.glb?, ↓reduceIte, hs, and_self, hm, Option.map_some]; rfl, ?_⟩
    rw [RuntimeValue.isRefinedBy]
    refine ⟨rfl, hsize.symm.trans hsizeC, fun i => ?_⟩
    obtain ⟨m, he, hme⟩ := elem ⟨i, by omega⟩
    have : m = ms[i.val]! := Option.some.inj (he.symm.trans (hget ⟨i, by omega⟩))
    simpa [this] using hme
  case record.record.record xs ys zs =>
    obtain ⟨hsizeC, hcElem⟩ := hc
    obtain ⟨hsizeD, hdElem⟩ := hd
    have hs : xs.size = ys.size := hsizeC.trans hsizeD.symm
    have elem (i : Fin xs.size) :
        ∃ m, xs[i].glb? ys[i.val]! = some m ∧ m ⊒ zs[i.val]! := by
      have hi : i.val < ys.size := by omega
      exact RuntimeValue.glb?_greatest (hcElem i) (by
        simpa [getElem!_pos, hi] using hdElem ⟨i.val, hi⟩)
    obtain ⟨ms, hm⟩ := Array.exists_ofFnM_option_eq_some_iff.mpr
      (fun i => let ⟨m, hm, _⟩ := elem i; ⟨m, hm⟩)
    obtain ⟨hsize, hget⟩ := Array.ofFnM_option_eq_some_iff.mp hm
    refine ⟨_, by simp only [RuntimeValue.glb?, ↓reduceIte, hs, hm, Option.map_some]; rfl, ?_⟩
    rw [RuntimeValue.isRefinedBy]
    refine ⟨hsize.symm.trans hsizeC, fun i => ?_⟩
    obtain ⟨m, he, hme⟩ := elem ⟨i, by omega⟩
    have : m = ms[i.val]! := Option.some.inj (he.symm.trans (hget ⟨i, by omega⟩))
    simpa [this] using hme
  case int.int.int w x w' y we z =>
    obtain ⟨rfl, hx⟩ := hc; obtain ⟨rfl, hy⟩ := hd
    simp only [Data.LLVM.Int.cast_self] at hx hy
    obtain ⟨m, hm, hme⟩ := LLVM.Int.glb?_greatest hx hy
    refine ⟨.int _ m, by simp [RuntimeValue.glb?, hm], ?_⟩
    rw [RuntimeValue.isRefinedBy]
    exact ⟨rfl, by simpa using hme⟩
  case byte.byte.byte w x w' y we z =>
    obtain ⟨rfl, hx⟩ := hc; obtain ⟨rfl, hy⟩ := hd
    simp only [Byte.cast_self] at hx hy
    obtain ⟨m, hm, hme⟩ := Byte.glb?_greatest hx hy
    refine ⟨.byte _ m, by simp [RuntimeValue.glb?, hm], ?_⟩
    rw [RuntimeValue.isRefinedBy]
    exact ⟨rfl, by simpa using hme⟩
  case addr.addr.addr p q r =>
    obtain ⟨m, hm, hme⟩ := LLVM.Ptr.glb?_greatest hc hd
    refine ⟨.addr m, by simp [RuntimeValue.glb?, hm], ?_⟩
    rw [RuntimeValue.isRefinedBy]
    exact hme
  case reg.reg.reg =>
    subst hc; subst hd; exact ⟨_, by simp [RuntimeValue.glb?], RuntimeValue.isRefinedBy_refl _⟩
  case felt.felt.felt =>
    obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, rfl⟩ := hd
    exact ⟨_, by simp [RuntimeValue.glb?], RuntimeValue.isRefinedBy_refl _⟩
  case float.float.float =>
    obtain ⟨rfl, hx⟩ := hc; obtain ⟨rfl, hy⟩ := hd
    obtain ⟨m, hm, hme⟩ := LLVM.Float.glb?_greatest hx hy
    exact ⟨.float _ m, by simp [RuntimeValue.glb?, hm],
      by simpa [RuntimeValue.isRefinedBy] using hme⟩
termination_by c

/-- Two runtime values that refine each other are equal. -/
theorem RuntimeValue.isRefinedBy_antisymm {c d : RuntimeValue} (h₁ : c ⊒ d) (h₂ : d ⊒ c) :
    c = d := by
  cases c <;> cases d <;> unfold RuntimeValue.isRefinedBy at h₁ h₂ <;>
    (try exact h₁.elim) <;> (try exact h₂.elim)
  case tensor.tensor sShape xs tShape ys =>
    obtain ⟨rfl, hsize, h⟩ := h₁
    obtain ⟨-, -, h'⟩ := h₂
    congr 1
    apply Array.ext hsize
    intro i hi hj
    have forward := h ⟨i, hi⟩
    have backward := h' ⟨i, hj⟩
    simp only [getElem!_pos, hi, hj] at forward backward
    exact RuntimeValue.isRefinedBy_antisymm forward backward
  case record.record xs ys =>
    obtain ⟨hsize, h⟩ := h₁
    obtain ⟨-, h'⟩ := h₂
    congr 1
    apply Array.ext hsize
    intro i hi hj
    have forward := h ⟨i, hi⟩
    have backward := h' ⟨i, hj⟩
    simp only [getElem!_pos, hi, hj] at forward backward
    exact RuntimeValue.isRefinedBy_antisymm forward backward
  case int.int w x w' y =>
    obtain ⟨rfl, h₁⟩ := h₁; obtain ⟨_, h₂⟩ := h₂
    simp only [Data.LLVM.Int.cast_self] at h₁ h₂
    rw [LLVM.Int.isRefinedBy_antisymm h₁ h₂]
  case byte.byte w x w' y =>
    obtain ⟨rfl, h₁⟩ := h₁; obtain ⟨_, h₂⟩ := h₂
    simp only [Byte.cast_self] at h₁ h₂
    rw [Byte.isRefinedBy_antisymm h₁ h₂]
  case addr.addr p q => rw [Data.LLVM.Ptr.isRefinedBy_antisymm h₁ h₂]
  case reg.reg => rw [h₁]
  case felt.felt => obtain ⟨rfl, rfl⟩ := h₁; rfl
  case float.float =>
    obtain ⟨rfl, h₁⟩ := h₁; obtain ⟨_, h₂⟩ := h₂
    rw [LLVM.Float.isRefinedBy_antisymm h₁ h₂]
termination_by c

end GreatestLowerBound

/-! ## Members of aggregate values

Reads and writes of members are monotone. On a value that refines the source, they succeed where
they succeed on the source. Their results refine the results on the source. -/

/--
  Let `v'` refine `v`, and let the read of `v` at position `i` succeed. Then the read of `v'` at
  `i` succeeds, and its result refines the result of the read of `v`.
-/
theorem RuntimeValue.member?_mono {v v' x : RuntimeValue} {i : Nat}
    (hv : v ⊒ v') (hx : v.member? i = some x) : ∃ x', v'.member? i = some x' ∧ x ⊒ x' := by
  cases v <;> grind [member?, arrayIsRefinedBy]

/--
  Let `v'` refine `v` and `x'` refine `x`, and let the write of `x` into `v` at position `i`
  succeed. Then the write of `x'` into `v'` at `i` succeeds, and its result refines the first
  result.
-/
theorem RuntimeValue.setMember?_mono {v v' x x' w : RuntimeValue} {i : Nat}
    (hv : v ⊒ v') (hx : x ⊒ x') (hw : v.setMember? i x = some w) :
    ∃ w', v'.setMember? i x' = some w' ∧ w ⊒ w' := by
  cases v <;> grind [setMember?, arrayIsRefinedBy]

/--
  Let `v'` refine `v`, and let the read of `v` along `path` succeed. Then the read of `v'` along
  `path` succeeds, and its result refines the result of the read of `v`.
-/
theorem RuntimeValue.memberAtPath?_mono {v v' x : RuntimeValue} {path : List Nat}
    (hv : v ⊒ v') (hx : v.memberAtPath? path = some x) :
    ∃ x', v'.memberAtPath? path = some x' ∧ x ⊒ x' := by
  induction path generalizing v v' with
  | nil => grind
  | cons i path ih =>
    simp only [memberAtPath?_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨member, hmember, hx⟩ := hx
    obtain ⟨member', hmember', hrefines⟩ := member?_mono hv hmember
    obtain ⟨x', hx', hxRefines⟩ := ih hrefines hx
    exact ⟨x', by simp [hmember', hx'], hxRefines⟩

/--
  Let `v'` refine `v` and `x'` refine `x`, and let the write of `x` into `v` along `path`
  succeed. Then the write of `x'` into `v'` along `path` succeeds, and its result refines the
  first result.
-/
theorem RuntimeValue.setMemberAtPath?_mono {v v' x x' w : RuntimeValue} {path : List Nat}
    (hv : v ⊒ v') (hx : x ⊒ x') (hw : v.setMemberAtPath? path x = some w) :
    ∃ w', v'.setMemberAtPath? path x' = some w' ∧ w ⊒ w' := by
  induction path generalizing v v' w with
  | nil => grind
  | cons i path ih =>
    simp only [setMemberAtPath?_cons, Option.bind_eq_some_iff] at hw
    obtain ⟨member, hmember, inner, hinner, hw⟩ := hw
    obtain ⟨member', hmember', hrefines⟩ := member?_mono hv hmember
    obtain ⟨inner', hinner', hinnerRefines⟩ := ih hrefines hinner
    obtain ⟨w', hw', hwRefines⟩ := setMember?_mono hv hinnerRefines hw
    exact ⟨w', by simp [hmember', hinner', hw'], hwRefines⟩

/-! ## Poison values

A wholly poison value is the least defined value of each type that it conforms to. In particular,
the poison value of a type is refined by every value of the type. -/

/--
  A wholly poison value is refined by every value that conforms to a type to which it conforms.
-/
theorem RuntimeValue.isRefinedBy_of_isPoison_of_conforms {p v : RuntimeValue} {ty : TypeAttr}
    (hp : p.isPoison) (hpty : p.Conforms ty) (hv : v.Conforms ty) : p ⊒ v := by
  cases p with
  | tensor shape elems =>
    obtain ⟨layout, hlayout, rfl, hsize, _, helems⟩ := Conforms.tensor.mp hpty
    obtain ⟨velems, rfl⟩ := Conforms.exists_eq_tensor_of_tensorLayout?_eq_some hv hlayout
    obtain ⟨layout', hlayout', -, hvsize, _, hvelems⟩ := Conforms.tensor.mp hv
    obtain rfl : layout' = layout := by simp_all
    simp only [isPoison_tensor, Array.all_eq_true] at hp
    refine isRefinedBy_tensor_iff.mpr ⟨rfl, by omega, fun i hi => ?_⟩
    have hj : i < velems.size := by omega
    simpa [getElem!_pos, hi, hj] using
      isRefinedBy_of_isPoison_of_conforms (hp i hi) (helems ⟨i, hi⟩) (hvelems ⟨i, hj⟩)
  | record members =>
    obtain ⟨structType, rfl, hsize, hmembers⟩ := Conforms.record.mp hpty
    obtain ⟨vmembers, rfl, hvsize, hvmembers⟩ := Conforms.llvmStructType.mp hv
    simp only [isPoison_record, Array.all_eq_true] at hp
    refine isRefinedBy_record_iff.mpr ⟨by omega, fun i hi => ?_⟩
    have hj : i < vmembers.size := by omega
    obtain ⟨_, hm⟩ := hmembers ⟨i, hi⟩
    obtain ⟨_, hvm⟩ := hvmembers ⟨i, hj⟩
    simpa [getElem!_pos, hi, hj] using isRefinedBy_of_isPoison_of_conforms (hp i hi) hm hvm
  | int w x => cases x <;> cases v <;> grind [Conforms]
  | byte w x =>
    cases v
    case byte w' y =>
      obtain rfl : w = w' := by grind [Conforms]
      simp only [isPoison_byte, beq_iff_eq] at hp
      simpa using LLVM.Byte.isRefinedBy_of_getLsbD (b := x) (b' := y) fun m hm => by simp [hp, hm]
    all_goals grind [Conforms]
  | float t x => cases x <;> cases v <;> grind [Conforms]
  | addr x => cases x <;> cases v <;> grind [Conforms, LLVM.Ptr.isRefinedBy]
  | reg | felt => simp at hp
termination_by p

/-- The poison value of a type is refined by every value of the type. -/
theorem RuntimeValue.isRefinedBy_of_getPoisonForType_eq_some_of_conforms {p v : RuntimeValue}
    {ty : TypeAttr} (hp : getPoisonForType ty = some p) (hv : v.Conforms ty) : p ⊒ v :=
  isRefinedBy_of_isPoison_of_conforms (isPoison_of_getPoisonForType_eq_some hp)
    (conforms_of_getPoisonForType_eq_some hp) hv
