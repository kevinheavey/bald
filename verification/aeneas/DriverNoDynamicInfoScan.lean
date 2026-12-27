import DriverNoDynamicInfoFinish
import DriverScanSeedsSections

/-! Run the translated ELF64 x86 scanner, including its initialization,
over each supplied ordinary range. Demands are ordered by occurrence.
The range arguments, readers, flags and placement facts are those of
DriverScanSeeds. No authenticated-demand hypothesis is required. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Scan.Static bald_reloc_scan_loop bald_layout_placement DriverScanSeeds
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Ranges (σ : Type) [Foreign σ] := Inputs σ × Std.Usize × Std.Usize

def eligible (r : Ranges σ) : Prop :=
  Static r.1 ∧ ∃ all, ScanTargets.indices r.1.places = ok all ∧
    (r.2.1.val ≤ r.2.2.val ∧ r.2.2.val ≤ all.end.val) ∧
    ∀ i : Std.Usize, r.2.1.val ≤ i.val → i.val < r.2.2.val → Reads r.1 i

def ran (r : Ranges σ) (out : demands.Demands) : Prop :=
  ∃ x, start r.1 = ok x ∧ Ready r.1 x ∧
    (do
      let scanner ← start r.1
      let initial ← seed scanner
      scan_sections (target (σ := σ)) scanner (context r.1) r.1.places
        ⟨r.2.1,r.2.2⟩ initial) = ok (.Ok (),x,out)

def lengths (ds : List demands.Demands) := ds.map (fun d => d.got.val.length)

/-- The actual insert and serial merge branches are bypassed at every
iteration, and even the speculative batch merger declines the input. -/
structure Silent (ds : List demands.Demands) : Prop where
  noData : ∀ d ∈ ds, d.has_auth_data = false ∧ insertSites d.has_auth_data = some false
  noGot : ∀ d ∈ ds, d.got.val = [] ∧ skips d.got.val.length = some false ∧
    prefixCheck d.got.val.length = some false
  total : (lengths ds).sum = 0

theorem scan (rs : List (Ranges σ)) (h : ∀ r ∈ rs, eligible r) :
    ∃ ds, List.Forall₂ ran rs ds ∧ Silent ds := by
  induction rs with
  | nil => exact ⟨[],.nil,by constructor <;> simp [lengths]⟩
  | cons r rs ih =>
    obtain ⟨s,all,i,b,read⟩ := h r (by simp)
    obtain ⟨x,d,init,ready,run,eq,got,_⟩ := no_needs r.1 s r.2.1 r.2.2 all i b read
    obtain ⟨tail,rel,quiet⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨d :: tail,.cons ⟨x,init,ready,run⟩ rel,?_,?_,?_⟩
    · intro v mem
      rcases List.mem_cons.mp mem with rfl | rest
      · rw [eq]
        exact ⟨rfl,insertion false⟩
      · exact quiet.noData v rest
    · intro v mem
      rcases List.mem_cons.mp mem with rfl | rest
      · rw [got]
        exact ⟨rfl,emptyFile.1,emptyFile.2.1⟩
      · exact quiet.noGot v rest
    · change d.got.val.length + (lengths tail).sum = 0
      rw [got,quiet.total]
      rfl

theorem Silent.batch {ds : List demands.Demands} (h : Silent ds) (n : Nat) (pos : 0 < n) :
    underLimit (lengths ds).sum n = some false := by rw [h.total]; exact small n pos

#print axioms scan

/-- Are any of the candidate writes to the two cold indices reached?
The observations are taken in file order, even for repeated inputs. -/
def edits (d : demands.Demands) : Option Bool := do
  let take ← takeOrEdit d.got.val.length
  let merge ← skips d.got.val.length
  let insert ← insertSites d.has_auth_data
  return take || merge || insert

def cold (ds : List demands.Demands) (limit : Nat) : Option Bool := do
  let parallel ← underLimit (lengths ds).sum limit
  let changes ← ds.mapM edits
  return parallel || changes.any id

theorem Silent.absent {ds : List demands.Demands} (h : Silent ds) :
    ds.mapM edits = some (List.replicate ds.length false) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have data := (h.noData d (by simp)).1
    have got := (h.noGot d (by simp)).1
    have head : edits d = some false := by
      simp only [edits,got,data,List.length_nil,unchanged.1,emptyFile.1,insertion]
      rfl
    have tail : Silent ds := by
      refine ⟨fun v hv => h.noData v (by simp [hv]),fun v hv => h.noGot v (by simp [hv]),?_⟩
      have n := h.total
      simpa [lengths,got] using n
    rw [List.mapM_cons,head,ih tail,List.length_cons,List.replicate_succ]
    rfl

theorem Silent.coldPath {ds : List demands.Demands} (h : Silent ds) (n : Nat) (pos : 0 < n) :
    cold ds n = some false := by
  simp [cold,h.batch n pos,h.absent]

/-- Interpretation of the untouched cold fields. The initial auth_data_sites
constructor is None, and GotTable::new inherits Option::default. The empty
slice observed by requires_dynamic makes the binding predicate irrelevant.
No interpretation is offered for paths which write either index. -/
def authInputs (ds : List demands.Demands) (limit : Nat) (binding : α → Bool) :
    Option (Bool × Bool) := do
  let .false ← cold ds limit | none
  let count ← observed noCount (fun _ => false)
  let index : Option (List α) := default
  return (count,(index.getD []).any binding)

theorem Silent.inputs {ds : List demands.Demands} (h : Silent ds)
    (limit : Nat) (pos : 0 < limit) (binding : α → Bool) :
    authInputs ds limit binding = some (false,false) := by
  rw [authInputs,h.coldPath limit pos]
  simp [records,show (default : Option (List α)) = none from rfl]

#print axioms Silent.absent
#print axioms Silent.coldPath
#print axioms Silent.inputs
#print axioms Silent.batch
end LinkReference.Equivalence.DriverNoDynamicInfo
