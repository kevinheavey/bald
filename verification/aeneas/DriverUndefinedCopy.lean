import DriverUndefinedCopySettle
import DriverUndefinedCopyReturn
import DriverUndefinedCopyRange
import DriverSavedCursorSteps
import DriverSavedCursorMoves

/-! Undefined candidates at the successful GNU resolution constructor.
Only the fields used by DriverProductionEligibility are projected.
Assume the normal, no-wrap, no-orphans, empty-Pending path, ordinary
Vec and with_arena semantics and disjoint callback borrows. -/
open Aeneas Aeneas.Std Result
open bald_undefined_diagnose.DriverProductionEligibility
open bald_resolve_shard_state (Placed ShardLists ShardOut candidates_exact)
open bald_resolve_assign
open LinkReference.Equivalence.DriverSavedCursor (Transfers Operands transfers operands)
open LinkReference.Equivalence.DriverFinishFields (decode)
namespace DriverUndefinedCopy
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ δ β O : Type} [Foreign σ] [Calls σ]
  [bald_undefined_diagnose.Foreign δ] [bald_resolve_shard_state.Foreign β]
  {look : bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := σ) → List Nat}
  {keys : bald_input_name.NameHashKeys (σ := σ)}
  {f : CallsOn σ O} {plan : order.Plan}

/-- Use the actual reset cursor for Assembly. Recover Assembly at the
merged length precisely when the bounds phase did not grow the table.
In particular it suffices for all requested bounds to have input slots.
The readiness test reduces to the settled rows even when bounds grew. -/
theorem assembled (bytes : Bytes σ δ)
    (shell : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ))
    (core : O) {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))}
    {lists : ShardLists} (placed : Placed 0 tables out.val)
    (gather : ShardLists.gather out = ok lists)
    {arena sh values r} {gs : alloc.vec.Vec (Assigned σ)}
    (size : (tables.flatMap (·.val)).length = gs.val.length)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (finds : Finds look spell keys) (tabled : Tabled look spell sh gs.val)
    (idle : Idle (hooks f)) (slice : SliceBind f)
    (ran : order.settle (hooks f) arena sh gs values keys plan
      ⟨core,gs.val.length,lists.undefined⟩ = ok r) :
    let t := r.2.2.2.2
    let final := r.2.2.1
    let res := publish bytes shell final t.undefined
    Transfers ∧ Operands ∧
    (decode Control_bald_resolve_run.data_fn_finish).bind (read bytes shell final t.undefined) =
      some res ∧
    Assembly t.first lists final.val res ∧
    (Assembly gs.val.length lists final.val res ↔ t.first = gs.val.length) ∧
    ((plan.bounds = true → ∀ n, Three n → ∃ i, look sh n = some i) →
      Assembly gs.val.length lists final.val res) ∧
    res.undefined_tail.val = res.globals.val.length ∧
    (ids res.undefined).Nodup ∧
    (∀ i ∈ ids res.undefined, i < res.globals.val.length) ∧
    (∀ (p i : Nat), (ids lists.undefined)[p]? = some i → (ids res.undefined)[p]? = some i) ∧
    (∀ i, i ∈ ids res.undefined ↔ i ∈ ids lists.undefined ∨ t.first ≤ i ∧ i < final.val.length) ∧
    (ready res = true ↔ ∀ g ∈ final.val, g.rank = 0#u8 → g.def = .WeakUndef → g.strong = 0#u32) := by
  obtain ⟨before,grown,same,append,_⟩ := settle finds idle slice few tabled ran
  obtain ⟨collected,unique⟩ := candidates_exact placed (lt_of_eq_of_lt size (by omega)) gather
  have old : ∀ i ∈ ids lists.undefined, i < gs.val.length := by
    change ids lists.undefined = _ at collected
    rw [collected,← size]
    intro i h
    obtain ⟨⟨g,k⟩,mem,rfl⟩ := List.mem_map.mp h
    exact (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mem).1)).1
  obtain ⟨valid,distinct,stale,members,exactly⟩ := rangeFacts old unique before grown append
  let res := publish bytes shell r.2.2.1 r.2.2.2.2.undefined
  have result := (assembly_iff bytes shell r.2.2.1 r.2.2.2.2.undefined r.2.2.2.2.first lists).mpr append
  have original : Assembly gs.val.length lists r.2.2.1.val res ↔
      r.2.2.2.2.first = gs.val.length :=
    (assembly_iff bytes shell _ _ _ _).trans exactly
  have fits : ∀ i ∈ ids res.undefined, i < res.globals.val.length := by
    rw [result.size]
    exact valid
  refine ⟨transfers,operands,returned ..,result,original,fun h => original.mpr (same h),
    by simp [publish],distinct,fits,stale,members,?_⟩
  have checked : res.undefined.val.all (fun id =>
      decide ((show Std.U32 from id).val < res.globals.val.length)) = true := by
    apply List.all_eq_true.mpr
    intro i mem
    exact decide_eq_true (fits _ (List.mem_map.mpr ⟨i,mem,rfl⟩))
  change ready res = true ↔ _
  rw [ready,checked,Bool.and_true,List.all_eq_true]
  simp only [res,publish,alloc.vec.Vec.from_val]
  simp only [List.forall_mem_map,clear_iff]
  apply forall_congr'
  intro g
  cases h : g.def <;> simp [row,tag,h]

#print axioms assembled
end DriverUndefinedCopy
