import DriverProductionSlotsProjection
import GotLinkWitness

/-! Zero requests select the serial fallback in layout-dyn-inputs. Its
parallel fast path requires at least 2^18 entries. The dispatch itself
is outside the extraction. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases
open bald_layout_ifunc_aliases.bald_got_types GotTables
namespace LinkReference.Equivalence.DriverProductionSlots

/-- The fixed ELF64 initialization in layout-dyn-inputs. No reserved
words, no dense reservation, no relaxable address observed yet. -/
def initial : GotTable :=
  ⟨⟨[]⟩,none,.new _,0#u64,8#u64,0#u64,true,false,0#u32,none,none⟩

def noStubs : bald_iplt_table.IpltTable := ⟨⟨[]⟩,.new _,⟨[]⟩,⟨[]⟩⟩

def count (xs : List Scan) : Nat := (xs.map fun s => s.got.val.length).sum

theorem requests {xs : List Scan} (empty : ∀ s ∈ xs, s.got.val = []) :
    count xs = 0 ∧ ∀ may, asked may xs = [] := by
  induction xs with
  | nil => simp [count,asked]
  | cons s xs ih =>
    obtain ⟨a,b⟩ := ih (fun t m => empty t (List.mem_cons_of_mem _ m))
    have head := empty s (List.mem_cons_self ..)
    refine ⟨by simpa [count,head] using a,fun may => ?_⟩
    simpa [asked,head] using b may

/-- Observations on the real output of merge_files. -/
structure NoDemand (xs : List Scan) (t : GotTable) : Prop where
  files : ∀ s ∈ xs, s = quiet
  fallback : count xs < 2^18
  noneAsked : ∀ may, asked may xs = []
  table : Holds t []
  entries : t.entries.val = []
  size : t.size.val = 0
  lookup : ∀ e, GotTable.get t e = ok none

variable {τ : Type} [Foreign τ] [ForeignCalls τ]

/-- No precondition on the import callback, even on its termination.
No slot or flag lookup is performed for a file with no requests. -/
theorem merge {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool)
    (imported : T) (files : Slice (bald_input_types.ObjectFile (σ := τ)))
    (res : bald_resolve_types.Resolution (σ := τ)) (flags : Slice Std.U8) (lld : Bool)
    (scans : Slice Scan) (all : ∀ s ∈ scans.val, s = quiet) :
    ∃ t, got.merge_files inst initial scans (files,res,flags,noStubs)
      (.X86_64,lld,false,true,false) imported = ok (.Ok (),t) ∧ NoDemand scans.val t := by
  have empty : ∀ s ∈ scans.val, s.got.val = [] := by
    intro s m
    rw [all s m]
    rfl
  obtain ⟨zero,asks⟩ := requests empty
  have simple : ∀ s ∈ scans.val, ∀ e ∈ s.got.val, plain e = true := by
    intro s m
    simp [empty s m]
  have start : Holds initial [] := Holds.start rfl rfl (by intro k; rfl) rfl rfl
  have room (may) : Room initial.word.val ([] ++ asked may scans.val) := by
    rw [asks]
    constructor <;> decide
  obtain ⟨u,run⟩ := files_return (inst := inst) (imported := imported) (files := files)
    (res := res) (flags := flags) (iplt := noStubs) (arch := .X86_64)
    (lld := lld) (pic := false) (canonical := true) (has_ifuncs := false)
    scans (by intro s m; rw [all s m]; rfl) simple (by intro s m; simp [empty s m])
    scans.val 0 [] initial (by simp) rfl start (room (fun _ => true))
  have whole : got.merge_files inst initial scans (files,res,flags,noStubs)
      (.X86_64,lld,false,true,false) imported = ok (.Ok (),u) := by
    unfold got.merge_files
    exact (Straight.pass (r := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter scans)
      rfl _).trans run
  obtain ⟨_,_,holds⟩ := link_merged (inst := inst) (files := files) (res := res)
    (flags := flags) (iplt := noStubs) start scans simple (room _) (by intro s h; cases h) _ whole
  rw [asks] at holds
  have h : Holds u [] := holds
  refine ⟨u,whole,all,by rw [zero]; decide,asks,h,List.length_eq_zero_iff.mp h.count,h.size,?_⟩
  intro e
  rw [get_exact,(h.known e).mpr (by simp)]

#print axioms requests
#print axioms merge
end LinkReference.Equivalence.DriverProductionSlots
