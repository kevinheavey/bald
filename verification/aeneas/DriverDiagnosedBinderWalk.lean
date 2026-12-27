import DriverDiagnoseJoin
import DriverBinderResultFinish
import DriverBinderResultObjects

/-! Derive Walked from the runs used for strong providers. WalkJob hides
the type of each table and reporter. Package the two dictionaries together
so a single production implementation can serve all sixteen shards. -/
namespace LinkReference.Equivalence.DriverDiagnosedBinder
open Aeneas Aeneas.Std Result BindFinish DriverDiagClosed DriverResolvedStrong
open bald_undefined_diagnose.DriverBinderResult
open bald_resolve_walk (Table Report Inputs)
open bald_resolve_walk.DriverBinderResult (Numbered numberedOfRows)
open bald_resolve_shard_state (ShardOut)
open Relr.Elf.Objects (FileInfo)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Methods (ρ : Type) [bald_resolve_walk.Foreign ρ] where
  T : Type
  R : Type
  table : Table (σ := ρ) T
  report : Report (σ := ρ) R

variable {ρ β : Type} [bald_resolve_walk.Foreign ρ] [bald_resolve_shard_state.Foreign β]
  {inputs : Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents} {infos : Nat → FileInfo}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}
  (jobs : ∀ sh < 16, WalkJob inputs (on sh) infos read (shown sh))

def methods {sh} (lt : sh < 16) : Methods ρ :=
  let j := jobs sh lt
  ⟨j.T,j.R,j.inst,j.hears⟩

/-- Only the COMMON field of ShardOut is interpreted by shard. The
other fields come from the very vector used by Placed and gather. -/
structure Schedule (ops : Methods ρ) (mid : Mid β) : Prop where
  size : mid.val.length = 16
  uniform : ∀ sh (lt : sh < 16), methods jobs lt = ops
  initial : ∀ sh (lt : sh < 16), (jobs sh lt).notes.saw_common = false
  copy : ∀ sh (lt : sh < 16) row, mid.val[sh]? = some row →
    row.saw_common = (jobs sh lt).out.2.2.1.saw_common

variable {ops : Methods ρ} {mid : Mid β}

theorem walked (plan : Schedule jobs ops mid) :
    Walked ops.table ops.report inputs mid := by
  intro row mem
  obtain ⟨sh,hit⟩ := List.getElem?_of_mem mem
  have lt : sh < 16 := plan.size ▸ (List.getElem?_eq_some_iff.mp hit).1
  let j := jobs sh lt
  rw [← plan.uniform sh lt]
  refine ⟨j.start,j.ids,j.notes,j.reports,row,?_⟩
  have init : start j.notes = ok j.notes := by
    have equal : ∀ n : bald_resolve_walk.ShardNotes, n.saw_common = false → start n = ok n := by
      rintro ⟨_,_,_,b⟩ h
      change b = false at h
      subst b
      simp [start,core.default.DefaultBool.default]
    exact equal _ (plan.initial sh lt)
  change shard j.inst j.hears inputs j.start j.ids j.notes j.reports row = ok row
  unfold shard
  rw [init,bind_ok,j.ran,bind_ok]
  have copied : row.saw_common = j.out.2.2.1.saw_common := plan.copy sh lt row hit
  generalize j.out = t at copied ⊢
  rcases t with ⟨_,_,n,_⟩
  change row.saw_common = n.saw_common at copied
  change ok { row with saw_common := n.saw_common } = ok row
  rw [← copied]

variable {α : Type} [SharedTypes.Foreign α] {us : List (BaldStage.Parsed α)}
  {m : BaldStage.Match} {raw : List ByteArray} {fs : Array SystemLink.ObjectFile}

/-- Get the section bound from the direct rows already used to trace
strong definitions. No extra rule on unnumbered local symbols. -/
theorem numbered (d : DirectRows inputs (on 0) infos us m raw fs)
    (ordered : ∀ f < inputs.files.val.length, LinkObjects.orderedBindings (infos f) = true)
    (suffix : ∀ (file : Std.Usize) u, us[file.val]? = some u →
      ∀ t a occ t', ops.table.number t file a = ok (occ,t') → u.file.first_global.val ≤ occ.symbol.val) :
    Numbered ops.table inputs :=
  numberedOfRows d.together (fun f lt i z hit glob =>
    (d.rows.plain f (d.size.symm ▸ lt) i z hit glob).2.2) ordered suffix

#print axioms walked
#print axioms numbered
end LinkReference.Equivalence.DriverDiagnosedBinder
