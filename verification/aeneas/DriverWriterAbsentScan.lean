import DriverNoDynamicInfoProduction
import DriverNoIPLT
import DriverProductionSlots

/-! Use exactly the placement range returned for each file, including
skipped rows. The demand vector observed by the metadata decision is
also the input to finish, in the same order, with all fields copied.
No execution of scan_prepare or classification of symbols is assumed
to follow from the command. Scheduled supplies its actual inputs. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverWriterAbsent
open DriverProductionSlots DriverScanSeeds
open bald_reloc_scan_x86_64.bald_layout_placement
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def copies : DriverNoIPLT.Copies finish.FilterModel where
  pack := finish.project
  publish := layout.project
  length := by intro d; simp [finish.project,copyVec]
  targets := by intro d; simp [finish.project,copyVec]; intro a _; cases a <;> rfl
  canonical := by
    intro d
    cases e : d.canonical_ifuncs <;> simp [finish.project,e,copyVec]
    intro a _; cases a <;> rfl
  keys := by intro s; simp [layout.project,copyVec]; intro a _; cases a <;> rfl
  direct := by
    intro s
    cases e : s.canonical_ifuncs <;> simp [layout.project,e,copyVec]
    intro a _; cases a <;> rfl

variable {σ : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  {p : BaldStage.Program σ} {jobs : Jobs σ} {flags : Slice Std.U8}

theorem inputs (h : Scheduled p jobs flags false) : DriverNoIPLT.InputsFor p jobs flags := by
  constructor
  · intro i hi
    obtain ⟨s,a,b,indices,le,reads⟩ := h.direct i hi
    exact ⟨s,(h.inputs i hi).2.2.2.2.2,⟨a,b⟩,indices,le,reads⟩
  · exact fun i hi => (h.inputs i hi).1
  · exact fun i hi => (h.inputs i hi).2.1
  · exact fun i hi => (h.inputs i hi).2.2.2.2.1
  · exact fun i hi => (h.inputs i hi).2.2.1
  · exact fun i hi => (h.inputs i hi).2.2.2.1

/-- A successful complete range, on the placement table of this job.
No choice of a smaller (e.g. empty) subrange at the metadata boundary. -/
def full (j : Inputs σ) (r : DriverNoDynamicInfo.Ranges σ) : Prop :=
  r.1 = j ∧ ScanTargets.indices j.places = ok ⟨r.2.1,r.2.2⟩

theorem ranges (h : Scheduled p jobs flags false) :
    ∃ rs, List.Forall₂ (fun i => full (jobs i)) (List.range p.files.length) rs ∧
      ∀ r ∈ rs, DriverNoDynamicInfo.eligible r := by
  have aux (is : List Nat) (inside : ∀ i ∈ is, i < p.files.length) :
      ∃ rs, List.Forall₂ (fun i => full (jobs i)) is rs ∧
        ∀ r ∈ rs, DriverNoDynamicInfo.eligible r := by
    induction is with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons i is ih =>
      obtain ⟨s,a,b,indices,le,reads⟩ := h.direct i (inside _ (by simp))
      obtain ⟨rs,rel,good⟩ := ih (fun j hj => inside j (List.mem_cons_of_mem _ hj))
      refine ⟨(jobs i,a,b) :: rs,.cons ⟨rfl,indices⟩ rel,?_⟩
      intro r m
      rcases List.mem_cons.mp m with rfl | tail
      · exact ⟨s,⟨a,b⟩,indices,⟨le,le_refl _⟩,reads⟩
      · exact good r tail
  exact aux _ (fun _ m => List.mem_range.mp m)

def publish (d : Demands) : Option Scan :=
  match (bald_reloc_scan_loop.demands.Demands.finish (finish.project d)).match with
  | .ok s => some (layout.project s)
  | _ => none

/-- This equation does not use quiescence. Even a nonempty returned
demand record goes to the same invocation of finish. -/
theorem reuse {j : Inputs σ} {r d} (a : full j r) (b : DriverNoDynamicInfo.ran r d) :
    DriverNoIPLT.run copies j = publish d := by
  obtain ⟨j',lo,hi⟩ := r
  obtain ⟨rfl,indices⟩ := a
  obtain ⟨x,_,_,run⟩ := b
  change DriverNoIPLT.rangeScan _ ⟨lo,hi⟩ = ok (.Ok (),x,d) at run
  unfold DriverNoIPLT.run
  simp only [indices,Result.match.ok,run]
  rfl

theorem sameBatch {is : List Nat} {rs ds} (order : List.Forall₂ (fun i => full (jobs i)) is rs)
    (runs : List.Forall₂ DriverNoDynamicInfo.ran rs ds) :
    is.mapM (fun i => DriverNoIPLT.run copies (jobs i)) = ds.mapM publish := by
  induction order generalizing ds with
  | nil => cases runs; rfl
  | cons f _ ih =>
    cases runs with
    | cons r t => rw [List.mapM_cons,List.mapM_cons,reuse f r,ih t]

/-- A single vector of finished scan results for the GNU calls. -/
structure Shared (p : BaldStage.Program σ) (jobs : Jobs σ) (rs : List (DriverNoDynamicInfo.Ranges σ))
    (ds : List Demands) (ss : Slice Scan) : Prop where
  order : List.Forall₂ (fun i => full (jobs i)) (List.range p.files.length) rs
  runs : List.Forall₂ DriverNoDynamicInfo.ran rs ds
  finish : ds.mapM publish = some ss.val
  batch : (List.range p.files.length).mapM (fun i => DriverNoIPLT.run copies (jobs i)) = some ss.val
  count : ss.val.length = p.files.length
  ordinary : ∀ s ∈ ss.val, DriverNoIPLT.Ordinary s

theorem shared (h : Scheduled p jobs flags false) (fit : p.files.length ≤ Std.Usize.max)
    {rs ds} (order : List.Forall₂ (fun i => full (jobs i)) (List.range p.files.length) rs)
    (runs : List.Forall₂ DriverNoDynamicInfo.ran rs ds) :
    ∃ ss, Shared p jobs rs ds ss := by
  obtain ⟨ss,go,n,ordinary⟩ := DriverNoIPLT.batch copies p jobs flags (inputs h) fit
  exact ⟨ss,order,runs,(sameBatch order runs).symm.trans go,go,n,ordinary⟩

#print axioms copies
#print axioms inputs
#print axioms ranges
#print axioms reuse
#print axioms sameBatch
#print axioms shared
end LinkReference.Equivalence.DriverWriterAbsent
