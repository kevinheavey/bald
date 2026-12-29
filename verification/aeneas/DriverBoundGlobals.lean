import DriverBoundGlobalsIndex
import DriverProductionEligibility
import DriverPositiveDiag

/-! Static GNU eligibility at the normal resolve_finish return. As in
DriverUndefinedCopy, assume the no-wrap, no-orphans, empty-Pending path
and the indicated foreign callback and representation contracts. -/
open Aeneas Aeneas.Std Result DriverUndefinedCopy
open bald_undefined_diagnose DriverProductionEligibility
open bald_resolve_assign (Finds Tabled Idle Binds)
open bald_resolve_shard_state (Placed ShardLists ShardOut)
open LinkReference.Equivalence DriverBindOrdinary DriverStrongHome DriverTwicePair
open LinkReference.Equivalence.DriverFinishFields (decode)
open SystemLink SystemLink.Meaning SystemLink.Stages
namespace DriverBoundGlobals
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {α δ β : Type} [bald_resolve_assign.Foreign α] [Foreign δ]
  [bald_resolve_shard_state.Foreign β]

/-- The production test only needs a row proof for the original table
and for listed additions. No condition on strong references in the gap. -/
theorem Extended.eligible {merged first lists} {final : List (Assigned α)}
    {res : bald_resolve_types.Resolution (σ := δ)}
    (index : Extended merged first lists final res)
    (rows : ∀ (i : Nat) a, final[i]? = some a → i < merged ∨ i ∈ ids res.undefined →
      a.rank = 0#u8 → a.def ≠ .WeakUndef) :
    ready res = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro g mem
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨a,pos,rank,weak⟩ := index.assembly.copy i g here
    apply (clear_iff g).mpr
    intro zero undef
    apply False.elim
    apply rows i a pos _ (rank.symm.trans zero) (weak.mp undef)
    by_cases old : i < merged
    · exact .inl old
    have lower := Nat.le_of_not_lt old
    by_cases past : first ≤ i
    · exact .inr ((index.added i lower).mpr ⟨past,(List.getElem?_eq_some_iff.mp pos).1⟩)
    obtain ⟨x,hit,_,three⟩ := index.gap i lower (Nat.lt_of_not_ge past)
    cases Option.some.inj (hit.symm.trans here)
    exact False.elim ((by decide : (3#u8 : Std.U8) ≠ 0#u8) (three.symm.trans zero))
  · intro id mem
    exact decide_eq_true (index.valid _ (List.mem_map.mpr ⟨id,mem,rfl⟩))

variable {o : SystemLink.Options} {inputs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {encode : String → List Nat}
  {ρ O : Type} [bald_resolve_walk.Foreign ρ] {w : Walks ρ}
  [bald_resolve_assign.Calls α] [Calls δ]
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := α) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := α) → List Nat}
  {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := α)}
  {f : CallsOn α O} {plan : bald_resolve_assign.order.Plan} {may must : List Nat → Prop}

/-- Decode the actual return and run the serial caller on that result.
Neither Assembly nor diagnostic readiness is a premise. In particular the
three bounds need not have names in the input table. -/
theorem diagnose (bytes : Bytes α δ) (shell : bald_resolve_types.Resolution (σ := δ))
    (core : O) (success : Success o inputs named c p) (order : DirectOrder c)
    {arena sh values r} {gs : alloc.vec.Vec (Assigned α)}
    (offers : OffersAt w c encode look sh gs.val)
    (source : ∀ n a, bald_resolve_assign.At look sh gs.val n = some a → Source c encode n)
    (closed : Closed c encode plan.bounds must) (forced : Forced plan must look sh gs.val)
    (finds : Finds look spell keys) (idle : Idle (hooks f)) (binds : Binds (hooks f) spell may must)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (initial : Tabled look spell sh gs.val)
    {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables out.val) (gather : ShardLists.gather out = ok lists)
    (size : (tables.flatMap (·.val)).length = gs.val.length)
    (ran : bald_resolve_assign.order.settle (hooks f) arena sh gs values keys plan
      ⟨core,gs.val.length,lists.undefined⟩ = ok r)
    (required : DriverPositiveDiag.EmptyRequired δ) (diagnostics)
    (args : UndefinedDiagnosticInputs (σ := δ))
    (gnu : args.ld_lld = false) (fixed : args.pic = false) (exe : args.shared = false)
    (empty : args.require_defined.val = []) :
    let t := r.2.2.2.2
    let final := r.2.2.1
    let res := publish bytes shell final t.undefined
    (decode Control_bald_resolve_run.data_fn_finish).bind (read bytes shell final t.undefined) =
      some res ∧ Extended gs.val.length t.first lists final.val res ∧ ready res = true ∧
    diagnose_live_undefined .alone diagnostics res args =
      ok (.Ok (),res,fun later => { res with file_globals := later.file_globals }) := by
  obtain ⟨decoded,index⟩ :=
    extended bytes shell core placed gather size few finds initial idle binds ran
  have test := index.eligible fun _ _ pos _ =>
    resolved success order offers source closed forced finds idle binds few initial ran pos
  exact ⟨decoded,index,test,DriverPositiveDiag.serial required diagnostics _ args gnu fixed exe empty test⟩

#print axioms Extended.eligible
#print axioms diagnose
end DriverBoundGlobals
