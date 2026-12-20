import LinkRepair
import LinkLayoutClosure

/-! A true tag selects a field. The false branch checks only file
extent. It does not evaluate the relocation or read the old bytes. -/
namespace LinkDemand
open LinkLayout Relr.Store

abbrev Task := Bool × Field

def writeSelected (size : Nat) (bytes : File) : List Task → Option File
  | [] => some bytes
  | (false,f) :: rest =>
    if f.file + f.width ≤ size then writeSelected size bytes rest else none
  | (true,f) :: rest => do
    let w ← LinkRepair.encode size f
    writeSelected size (applyWrite bytes w) rest

def sparse (old : Image) (size : Nat) (tasks : List Task) : Option Image := do
  let fields := tasks.map Prod.snd
  guard (fields.Pairwise Field.apart)
  let bytes ← writeSelected size old.bytes tasks
  return ⟨size,fields,bytes⟩

variable {tasks : List Task} {prior size : Nat} {bytes : File}

private theorem selected_eq (apart : (tasks.map Prod.snd).Pairwise Field.apart)
    (safe : ∀ f, (false,f) ∈ tasks → f.fits prior ∧ Holds bytes f) :
    writeSelected size bytes tasks =
      if ∀ f ∈ tasks.map Prod.snd, f.fits size = true then
        some (queue bytes ((tasks.map Prod.snd).map Field.write))
      else none := by
  induction tasks generalizing bytes with
  | nil => simp [writeSelected,queue]
  | cons task rest ih =>
    obtain ⟨write,f⟩ := task
    rw [List.map_cons,List.pairwise_cons] at apart
    simp only [List.map_cons,List.forall_mem_cons,queue_cons]
    have next := fun g m => safe g (List.mem_cons_of_mem _ m)
    cases write with
    | false =>
      obtain ⟨valid,held⟩ := safe f (List.mem_cons_self)
      have fits : f.fits size = true ↔ f.file + f.width ≤ size := by
        simp only [Field.fits,Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
        exact ⟨fun h => h.1.1,fun h => ⟨⟨h,valid.1.2⟩,valid.2⟩⟩
      rw [writeSelected,(no_effect bytes f).mpr held,ih apart.2 next]
      by_cases cap : f.file + f.width ≤ size
      · rw [ite_eq_left cap]
        split
        · rename_i more
          rw [ite_eq_left ⟨fits.mpr cap,more⟩]
        · rename_i stop
          rw [ite_eq_right (fun h => stop h.2)]
      · rw [ite_eq_right cap,ite_eq_right (fun h => cap (fits.mp h.1))]
    | true =>
      have framed : ∀ g, (false,g) ∈ rest → g.fits prior ∧ Holds (applyWrite bytes f.write) g := by
        intro g m
        refine ⟨(next g m).1,?_⟩
        unfold Holds
        have sep := apart.1 g (List.mem_map.mpr ⟨(false,g),m,rfl⟩)
        rw [read_disjoint bytes _ _ _ (by rw [Field.length]; exact sep)]
        exact (next g m).2
      rw [writeSelected,LinkRepair.encode_eq]
      by_cases fit : f.fits size = true
      · rw [ite_eq_left fit]
        simp only [Option.bind_eq_bind,Option.bind,ih apart.2 framed]
        split
        · rename_i more
          rw [ite_eq_left ⟨fit,more⟩]
        · rename_i stop
          rw [ite_eq_right (fun h => stop h.2)]
      · simp [fit]

/-- Safety of the skipped fields suffices even for a shrinking file.
The selected fields still go through the checked writer. -/
theorem sparse_eq {old : Image} (valid : Valid old)
    (safe : ∀ f, (false,f) ∈ tasks → f ∈ old.fields) :
    sparse old size tasks = LinkRepair.repairs old size (tasks.map Prod.snd) := by
  rw [LinkRepair.repairs_eq,repair,publish]
  unfold sparse Allowed
  by_cases sep : (tasks.map Prod.snd).Pairwise Field.apart
  · have run := selected_eq (size := size) sep
      (fun f m => And.intro (valid.1.1 f (safe f m)) (valid.2 f (safe f m)))
    have all := full_bytes (keep := reuse old) old.bytes sep
      (fun _ _ h => (of_decide_eq_true h).2)
    simp only [sep,guard,↓reduceIte,pure,Bind.bind,Option.bind,run,and_true,all]
    by_cases fits : ∀ f ∈ tasks.map Prod.snd, f.fits size = true
    · rw [ite_eq_left fits, ite_eq_left fits]
    · rw [ite_eq_right fits, ite_eq_right fits]
  · simp [sep,guard,failure]

end LinkDemand
