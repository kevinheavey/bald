import DriverClashesBridgeReport
import DriverClashesBridgeWalk
import DriverDrainBridge

/-! Use the two catalogs together as in DriverClashesBridgeJoint. The shared
ResolveWalk has only its outer namespace renamed to reporter_walk. The ELF
walk uses that reporter, including its receiver, error storage and formatter. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open DriverClashesBridge
open _root_.bald_resolve_shard_state (ShardOut)
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
namespace LinkReference.Equivalence.DriverClashJoin
open DriverProductionDuplicate
open private pushed from ShardLists

variable {σ τ ρ : Type} [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]

abbrev Receiver (τ : Type) [reporter_walk.Foreign τ] := reporter_walk.region.Clashes (σ := τ)
abbrev Raw := reporter_walk.bald_args_diagnostics.ResolveError
abbrev Names (σ τ : Type) [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ] :=
  bald_resolve_walk.bald_global_name.ShortBytes (σ := σ) →
    reporter_walk.bald_global_name.ShortBytes (σ := τ)

/-- The table and state passed into one worker, plus the non-error fields
of its return. No choice of reporter implementation or error projection. -/
structure Worker (σ τ ρ : Type) [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ]
    [bald_resolve_shard_state.Foreign ρ] where
  T : Type
  inst : Table (σ := σ) T
  t : T
  sections : Slice Std.U32
  notes : ShardNotes
  start : Receiver τ
  names : Names σ τ
  frame : ShardOut (σ := ρ)

def Worker.job (a : Worker σ τ ρ) (i : Inputs (σ := σ)) : Drain.Job i ρ where
  T := a.T
  R := Receiver τ
  inst := a.inst
  hears := Walk.hear (Production.reporter a.start.inputs) a.names
  vector := (Production.reporter a.start.inputs).vector
  t := a.t
  sections := a.sections
  notes := a.notes
  r := a.start
  frame := a.frame

variable (start : Receiver τ) (names : Names σ τ)

/-- Each error index has a push witness on this reporter trace. In particular
the receiver before the call is still borrowing the original inputs. -/
def Emitted (last : Receiver τ) (n : Nat) (e : Raw) : Prop :=
  let h := Walk.hear (Production.reporter start.inputs) names
  ∃ before after g f j c pre post,
    Heard h start pre before ∧ before.inputs = start.inputs ∧
    h.report before g f j c = ok after ∧
    reporter_walk.region.Clashes.Insts.Bald_resolve_walkReport.report before
      (Production.global (Walk.row names g)) f j ⟨c.previous_unique⟩ = ok after ∧
    before.errors.val.length = n ∧ e.kind = .Duplicate ∧ alloc.vec.Vec.push before.errors e = ok after.errors ∧
    Heard h after post last

theorem provenance (gnu : start.inputs.policy.lld_duplicates = false)
    (clean : start.errors.val = []) {last : Receiver τ} {ids : List Nat}
    (trace : Heard (Walk.hear (Production.reporter start.inputs) names) start ids last) :
    last.inputs = start.inputs ∧ ∀ n e, last.errors.val[n]? = some e →
      Emitted start names last n e := by
  induction trace with
  | nil => exact ⟨rfl, by simp [clean]⟩
  | @snoc mid after ids g f j c id prev call ih =>
    obtain ⟨borrow, old⟩ := ih
    have step : reporter_walk.region.Clashes.Insts.Bald_resolve_walkReport.report mid
        (Production.global (Walk.row names g)) f j ⟨c.previous_unique⟩ = ok after := by
      change (Production.reporter start.inputs).report mid (Walk.row names g) f j
        c.previous_unique = ok after at call
      rw [← borrow] at call
      exact call
    obtain ⟨same, effect⟩ := DriverReportExtract.gnu_push mid _ _ _ _ after
      (by rw [borrow]; exact gnu) step
    refine ⟨same.trans borrow, ?_⟩
    intro n e mem
    have prior (m : mid.errors.val[n]? = some e) : Emitted start names after n e := by
      obtain ⟨b,a,g',f',j',c',pre,post,h,eq,told,raw,offset,kind,push,rest⟩ := old n e m
      exact ⟨b,a,g',f',j',c',pre,post ++ [id],h,eq,told,raw,offset,kind,push,.snoc id rest call⟩
    split at effect
    · exact prior (effect ▸ mem)
    · obtain ⟨x,kind,push⟩ := effect
      rw [pushed push] at mem
      by_cases lt : n < mid.errors.val.length
      · rw [List.getElem?_append_left lt] at mem
        exact prior mem
      · have limit := (List.getElem?_eq_some_iff.mp mem).1
        simp only [List.length_append,List.length_singleton] at limit
        have offset : n = mid.errors.val.length := by omega
        rw [List.getElem?_append_right (Nat.le_of_not_gt lt),offset,Nat.sub_self] at mem
        obtain rfl : x = e := Option.some.inj mem
        exact ⟨mid,after,g,f,j,c,ids,[],prev,borrow,call,step,offset.symm,kind,push,.nil⟩

/-- The existential Run produced by run_at does not expose its dependent
reporter type. Cancel the common suffix at each index to identify the full
pre-enrichment vectors, even for identical messages or reordered shards. -/
theorem cancel {xs ys : List ResolveError} (suffix : Nat → String)
    (same : (xs.mapIdx fun j e => { e with message := e.message ++ suffix j }) =
      (ys.mapIdx fun j e => { e with message := e.message ++ suffix j })) : xs = ys := by
  apply List.ext_getElem?
  intro j
  have h := congrArg (fun l => l[j]?) same
  cases hx : xs[j]? <;> cases hy : ys[j]? <;> simp [hx,hy] at h ⊢
  rename_i x y
  cases x
  cases y
  simpa [String.append_left_inj] using h

#print axioms provenance
#print axioms cancel
end LinkReference.Equivalence.DriverClashJoin
