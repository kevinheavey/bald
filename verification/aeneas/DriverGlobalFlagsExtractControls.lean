import DriverGlobalFlagsExtractRun
import FlagWitness

open Aeneas Aeneas.Std Result bald_reloc
namespace LinkReference.Equivalence.DriverGlobalFlagsExtract.Controls
open GlobalFlags.Example (World rest wanted)
open DriverProductionFlags (emptyExports policy)
open Control_bald_reloc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def common := {wanted with «def» := bald_resolve_types.Definition.Common 4#u64 4#u64}
private def deferred := {wanted with «def» := bald_resolve_types.Definition.DeferredUndef}
private def r := {rest with globals := alloc.vec.Vec.from [deferred,common] (by simp; scalar_tac)}
private def files : Slice (bald_input_types.ObjectFile (σ := World)) := Slice.new _
private def one : bald_layout_types.GlobalSet := .Sparse ⟨[1#u32]⟩

theorem fits : Fits r.globals.val.length := by
  change Fits 2
  constructor
  · decide
  · scalar_tac

private theorem ids (n : Nat) (small : n < 2) :
    ∃ (h : n < 2^UScalarTy.Usize.numBits) (i : Std.U32),
      bald_input_types.GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n h) = ok i ∧
      i.val = n :=
  (slot fits small).2

/-- A nonempty successful collection for either setting of prefetch,
including both possible swept answers. Switching the two bytes fails. -/
theorem ordinary (ahead : Bool) (dead : Nat → Bool) :
    let actual := execute files r emptyExports 0#u8 false (!false,true) ahead dead
    actual = ok [0#u8,6#u8] ∧ actual ≠ ok [6#u8,0#u8] := by
  obtain ⟨l0,_,i0,_⟩ := ids 0 (by decide)
  obtain ⟨l1,_,i1,_⟩ := ids 1 (by decide)
  have result : execute files r emptyExports 0#u8 false (!false,true) ahead dead = ok [0#u8,6#u8] := by
    rw [built files r false]
    change DriverProductionFlags.collect _ 0 [deferred,common] = _
    simp only [DriverProductionFlags.collect,Nat.reduceAdd,l0,l1,_root_.dite_true,i0,i1,
      DriverProductionFlags.lookup,bind_ok,global_flags_of,definition_flags,uncurry,common,deferred,
      GlobalFlags.base,GlobalFlags.relaxable,Bool.false_eq_true,ite_false]
    congr 1
  exact ⟨result,by simp only [result,Ne,ok.injEq]; decide⟩

private def captured : Closure World := ⟨false,r,files,one,policy files r false⟩

/-- Mutate just the conversion operand in the extracted table. Keep its
destination (different in the two modes) and every other instruction. -/
private def zeroIndex : Control.Boolean.Graph :=
  let g := bool_fn_classifyFlag
  let row := (g.writes.row? 7).getD []
  {g with writes := g.writes.withRow 7 (row.map fun w =>
    match w.value with
    | .call callee _ => {w with value := .call callee [.int .usize 0]}
    | _ => w)}

private def mutant := project fn_classifyFlag zeroIndex ["_1","_2.0"]

private theorem changed : mutant [false] = some [
    .test (capture 0) false,
    .call "bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked" [.num 0],
    .call "bald_layout_types::{bald_layout_types::GlobalSet}::contains" [capture 3,.out 0],
    .call "bald_reloc::global_flags_of" [capture 4,.make "()" [.out 0,global],.out 1],
    .ret (.out 2)] := by with_unfolding_all rfl

/-- Only slot one is exported. Replacing its ID with zero loses
GF_INTERPOSABLE and makes COMMON relaxable again. -/
theorem rejects_zero :
    row false captured (common,1) = ok 5#u8 ∧
    runRow mutant false captured (common,1) = ok 6#u8 := by
  obtain ⟨l0,a,i0,a0⟩ := ids 0 (by decide)
  obtain ⟨l1,b,i1,b1⟩ := ids 1 (by decide)
  have aa : a = 0#u32 := by scalar_tac
  have bb : b = 1#u32 := by scalar_tac
  subst a b
  have yes : one.contains 1#u32 = ok true := by
    simp [one,bald_layout_types.GlobalSet.contains,std.collections.hash.set.HashSet.contains,
      std.collections.hash.set.search,bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,
      core.borrow.Borrow.Blanket.borrow]
  have no : one.contains 0#u32 = ok false := by
    simp [one,bald_layout_types.GlobalSet.contains,std.collections.hash.set.HashSet.contains,
      std.collections.hash.set.search,bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,
      core.borrow.Borrow.Blanket.borrow]
  have wrong : runRow mutant false captured (common,1) = (do
      if h : 0 < 2^UScalarTy.Usize.numBits then
        let i ← bald_input_types.GlobalId.from_usize_unchecked (Std.Usize.ofNatCore 0 h)
        let pre ← one.contains i
        let v ← global_flags_of captured.p (i,common) pre
        ok v
      else fail .panic) := by
    simp only [runRow,captured,Bool.false_eq_true,ite_false,changed]
    with_unfolding_all rfl
  rw [row_calls,wrong]
  simp only [captured,l0,l1,_root_.dite_true,i0,i1,yes,no,bind_ok,common,
    global_flags_of,definition_flags,uncurry,GlobalFlags.interposable,GlobalFlags.relaxable,
    GlobalFlags.base,Bool.false_eq_true,ite_false,ite_true,ok.injEq]
  decide

#print axioms fits
#print axioms ordinary
#print axioms rejects_zero
end LinkReference.Equivalence.DriverGlobalFlagsExtract.Controls
