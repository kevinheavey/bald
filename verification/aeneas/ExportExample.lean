import EvaluateSorts
import ExportLoaded
import PeLinkShownDll

/-! **An example for the theorems about export tables**, with the program of `PeLinkShownDll`: a DLL that Bald linked. It exports a function by its name and a chosen ordinal, the same one
without a name, a variable, another function, and a function of kernel32.dll. The kernel runs Bald's planner and writer on these five. -/
open Aeneas Aeneas.Std Result bald_pe_export
open PeLink.Meaning (ShownDll.file ShownDll.view ShownDll.sound ShownDll.pieces)
open PeBytes (raw)
open ExportRead
namespace ExportExample
set_option maxRecDepth 100000

abbrev word (s : String) (h : (Evaluate.ascii s).length ≤ 255 := by decide) : bstr.bstring.BString := ⟨Evaluate.text s h⟩

def entries : List Entry := [⟨word "put",none,11#u16,false,none⟩,⟨word "greet",none,7#u16,false,none⟩,⟨word "hidden",some (word "greet"),9#u16,true,none⟩,
  ⟨word "count",none,10#u16,false,none⟩,⟨word "quit",none,12#u16,false,some (word "kernel32.ExitProcess")⟩]
def exports : Slice Entry := .from entries (by simp [entries]; scalar_tac)
def title : Slice Std.U8 := (word "t.dll").bytes.deref
def places : Places := ⟨[(word "put",4102#u64),(word "greet",4159#u64),(word "count",12288#u64)]⟩

run_def checked : validate_strings exports title
run_def plan : plan_inner true exports title false
run_def found : addresses plan places
run_def written : encode ⟨ok⟩ plan 8305#u64 found.deref

/-- **The loader finds the five exports in the DLL that Bald linked.** -/
theorem loaded : "t.dll" = PeParts.spelled title.val ∧ ∀ e, e ∈ ShownDll.view.exports.toList ↔ ∃ x ∈ entries, shown places x = e := by
  have all : exports.val = entries := Slice.from_val ..
  rw [← all]
  refine ExportLoaded.table_loads (v := ShownDll.view) (off := 113) ⟨ok⟩ (fun _ => rfl) (by decide +kernel) checked_run plan_run found_run written_run (.inl rfl) (by decide)
    (by decide +kernel) ?_ ShownDll.sound (r := ShownDll.view.regions.toList[1]) (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (fun i lt => ?_) (by decide +kernel) rfl
  · rw [all]; decide +kernel
  · have all : ∀ i (lt : i < (raw written.val).length), PeLink.Meaning.Confirm.look ShownDll.pieces (1536+113+i) = (raw written.val)[i].toNat := by decide +kernel
    rw [show ShownDll.file = PeLink.Meaning.Confirm.fileOf ShownDll.pieces from rfl,PeLink.Meaning.Confirm.bytes_look]
    exact all i lt

/-- The same as rows. -/
theorem rows : ∀ o, o ∈ ShownDll.view.exports.toList ↔ ∃ r ∈ entries.map row, r.shown (named places) = o := found_rows loaded.2

/-- The writer returns for these five. -/
theorem total : ∃ r, encode (N := alloc.rcs.arc.Arc (Slice Std.U8)) ⟨ok⟩ plan 8305#u64 found.deref = ok r := ExportTables.encode_total (f := id) ⟨ok⟩ (fun _ => rfl) plan 8305#u64 found.deref (by decide +kernel)

#print axioms total
#print axioms loaded
#print axioms rows
end ExportExample
