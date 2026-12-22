module

import Veir.Interpreter.CTreeInterpreter.MayReturn

import all Veir.Interpreter.CTreeInterpreter
import all Veir.IR.Mutators
import all Veir.Rewriter.Basic
import all Veir.Rewriter.WfRewriter.Basic

/-!
# Tests for `MayReturn` through `interpretRegion` and `resolveCalls`

Each group pins one contract of `Veir/Interpreter/CTreeInterpreter/MayReturn.lean`. Each negative
case is a theorem whose type is a negation.
-/

open CTree Veir Veir.CTree

namespace MayReturnInterpreterTest

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E] {answers : (e : EIn) → E e → Prop}
  {ctx : WfIRContext OpCode}

/-! ## A region keeps the result of its control-flow graph when it runs no nested region -/

theorem interpretRegion_of_interpretCFG (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw) (r : InterpreterState ctx × Array RuntimeValue)
    (h : MayReturnWith (SumAnswers (fun _ _ => False) answers)
      (interpretCFG interpOpCode region values state inBounds) r) :
    MayReturnWith answers (interpretRegion interpOpCode region values state inBounds) r := by
  rw [MayReturnWith.interpretRegion_iff]
  refine h.mono fun e a => ?_
  cases e <;> simp

/-! ## A region without a first block has no result -/

theorem not_interpretRegion_of_getFirstBlock_eq_none (interpOpCode : OpCodeInterpreter E)
    (region : RegionPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw) (r : InterpreterState ctx × Array RuntimeValue)
    (h : region.getFirstBlock ctx.raw = none) :
    ¬ MayReturnWith answers (interpretRegion interpOpCode region values state inBounds) r := by
  rw [MayReturnWith.interpretRegion_iff]
  simp [interpretCFG, h]

/-! ## Some context has an in-bounds region without a first block -/

theorem exists_region_getFirstBlock_eq_none :
    ∃ (ctx : WfIRContext OpCode) (region : RegionPtr) (hin : region.InBounds ctx.raw),
      region.getFirstBlock ctx.raw hin = none := by
  have hp : ∃ p, Rewriter.createRegion (IRContext.empty OpCode) = some p := by
    simp [Rewriter.createRegion, RegionPtr.allocEmpty, IRContext.empty]
  have hw : ∃ p, WfRewriter.createRegion (default : WfIRContext OpCode) = some p := by
    obtain ⟨p, hp⟩ := hp
    simp only [WfRewriter.createRegion, default]
    split <;> simp_all
  obtain ⟨⟨ctx, region⟩, hw⟩ := hw
  have hin := WfRewriter.createRegion_new_inBounds hw
  refine ⟨ctx, region, hin, ?_⟩
  rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock hin]
  grind [WfRewriter.createRegion, RegionPtr.getFirstBlock!_createRegion]

-- The negative test above holds on this region, so its hypotheses can all hold.
theorem exists_region_not_interpretRegion :
    ∃ (ctx : WfIRContext OpCode) (region : RegionPtr) (hin : region.InBounds ctx.raw),
      ∀ (interpOpCode : OpCodeInterpreter E) values (state : InterpreterState ctx) r,
        ¬ MayReturnWith answers (interpretRegion interpOpCode region values state hin) r := by
  obtain ⟨ctx, region, hin, h⟩ := exists_region_getFirstBlock_eq_none
  refine ⟨ctx, region, hin, fun interpOpCode values state r => ?_⟩
  simp [not_interpretRegion_of_getFirstBlock_eq_none, h]

variable [UBE -< E] (interpOpCode : OpCodeInterpreter (CallE ⊕ₑ E))

/-! ## With no functions, a tree that makes a call has no result -/

theorem not_resolveCalls_empty_call (call : CallEIn) (r : CallE call) :
    ¬ MayReturnWith answers (resolveCalls interpOpCode (∅ : FunctionMap) (ctx := ctx)
      (CTree.trigger (SubE := CallE) call)) r := by
  rw [MayReturnWith.resolveCalls_iff]
  simp

/-! ## A tree without calls keeps its results, and its other effects are answered by `answers` -/

theorem resolveCalls_pure_iff (functions : FunctionMap) (r : Nat) :
    MayReturnWith answers (resolveCalls interpOpCode functions (ctx := ctx) (pure 3)) r ↔
      r = 3 := by
  rw [MayReturnWith.resolveCalls_iff]
  simp

theorem resolveCalls_trigger_iff (functions : FunctionMap) (e : EIn) (r : E e) :
    MayReturnWith answers
      (resolveCalls interpOpCode functions (ctx := ctx) (CTree.trigger (SubE := E) e)) r ↔
      answers e r := by
  rw [MayReturnWith.resolveCalls_iff]
  simp

/-! ## A call to a function in bounds returns what `resolveCalls` returns on its body -/

theorem resolveCalls_call_iff (functions : FunctionMap) (call : CallEIn) (funcPtr : OperationPtr)
    (hf : functions[call.callee]? = some funcPtr) (hin : funcPtr.InBounds ctx.raw)
    (r : CallE call) :
    MayReturnWith answers
      (resolveCalls interpOpCode functions (ctx := ctx) (CTree.trigger (SubE := CallE) call)) r ↔
      MayReturnWith answers (resolveCalls interpOpCode functions (ctx := ctx)
        (interpretFunction interpOpCode funcPtr call.arguments call.memory hin)) r := by
  rw [MayReturnWith.resolveCalls_iff]
  simp [hf, hin]

/-! ## A call to a function out of bounds has no result -/

theorem not_resolveCalls_call_of_not_inBounds (functions : FunctionMap) (call : CallEIn)
    (funcPtr : OperationPtr) (hf : functions[call.callee]? = some funcPtr)
    (hout : ¬ funcPtr.InBounds ctx.raw) (r : CallE call) :
    ¬ MayReturnWith answers
      (resolveCalls interpOpCode functions (ctx := ctx) (CTree.trigger (SubE := CallE) call))
      r := by
  rw [MayReturnWith.resolveCalls_iff]
  simp [hf, hout]

-- The hypotheses of the test above hold together in the empty context, with the callee mapped to
-- the operation `⟨0⟩`.
theorem not_resolveCalls_call_empty_context (call : CallEIn) (r : CallE call) :
    ¬ MayReturnWith answers (resolveCalls interpOpCode
      ((∅ : FunctionMap).insert call.callee ⟨0⟩) (ctx := default)
      (CTree.trigger (SubE := CallE) call)) r := by
  apply not_resolveCalls_call_of_not_inBounds interpOpCode _ call ⟨0⟩ <;>
    simp [default, OperationPtr.InBounds, IRContext.empty]

end MayReturnInterpreterTest
