import Evaluate
import NeededGranted
import PeLinkImportedExample

/-! **Examples for the theorems about the imports that a link needs**: the three records that the DLL of `PeLinkShownDll` uses, in the link of `PeLinkImportedExample`. -/
open Aeneas Aeneas.Std Result bald_pe_import_selection
open bald_coff_archive (ShortImport)
open bald_pe_import_selection.chosen (Chosen)
open PeLink.Meaning
open NeededImports NeededGranted
namespace NeededExample
set_option maxRecDepth 100000

abbrev word (s : String) (h : (Evaluate.ascii s).length ≤ 255 := by decide) : bstr.bstring.BString := ⟨Evaluate.text s h⟩

def record (dll called : String) (hint : Std.U16) (h : (Evaluate.ascii dll).length ≤ 255 := by decide) (k : (Evaluate.ascii called).length ≤ 255 := by decide) : ShortImport :=
  { dll := word dll h, «name» := word called k, import_name := word called k, ordinal_or_hint := hint, import_type := 0#u16, name_type := 1#u8, machine := 0x8664#u16
    direct_dll := false, library := "windows.0.52.0.lib", member := (0#usize,0#u64) }
def console := record "kernel32.dll" "GetStdHandle" 621#u16
def write := record "kernel32.dll" "WriteFile" 1305#u16
def box := record "user32.dll" "MessageBoxA" 513#u16
def records (i : ShortImport) : Prop := i = console ∨ i = write ∨ i = box
def empty : Chosen := ⟨.new _,⟨[]⟩,.new _,⟨[]⟩⟩

run_def first : chosen.Chosen.add empty console true
run_def second : chosen.Chosen.add first write false
run_def third : chosen.Chosen.add second box false

theorem kept : Kept records third := by
  have start : Kept records empty := ⟨by simp [empty,alloc.vec.Vec.new],by simp [empty,alloc.vec.Vec.new],by simp [empty,alloc.vec.Vec.new],by simp [empty,alloc.vec.Vec.new],by
    simp [empty,alloc.vec.Vec.new]⟩
  have one := (add_ok start (.inl rfl) first_run).1
  have two := (add_ok one (.inr (.inl rfl)) second_run).1
  exact (add_ok two (.inr (.inr rfl)) third_run).1

theorem right : ∀ i, records i → Sound i := by
  rintro i (rfl | rfl | rfl)
  all_goals refine ⟨⟨by decide +kernel,?_⟩,by decide +kernel,fun _ => ?_⟩ <;> unfold PeParts.Clean <;> decide +kernel

theorem means : ∀ i, records i → Means ImportedExample.link i := by
  rintro i (rfl | rfl | rfl)
  · exact ⟨2,ImportedExample.console,rfl,by decide +kernel⟩
  · exact ⟨3,ImportedExample.write,rfl,by decide +kernel⟩
  · exact ⟨4,ImportedExample.box,rfl,by decide +kernel⟩

/-- The planners may have the three rows. -/
theorem good : ImportPlanned.Good (third.needed.val.map there) := good_ok kept right (.refl _) (List.Sublist.refl _)

theorem from_link : ImportNeed.From ImportedExample.link (third.needed.val.map need) := from_ok kept means fun _ => id

def late : Slice String := .from ["USER32.dll"] (by simp; scalar_tac)
run_def sorted : chosen.split_late third.needed late

/-- **What the plan has are the needs of the link**, those of user32.dll apart. -/
theorem apart : ImportNeed.Split ImportedExample.link ImportedExample.early ImportedExample.late := by
  have h := sorted_out (l := ImportedExample.link) (delayed := sorted.1) (early := sorted.2) sorted_run (by decide +kernel)
  rwa [show sorted.2.val.map need = ImportedExample.early by decide +kernel,show sorted.1.val.map need = ImportedExample.late by decide +kernel] at h

#print axioms good
#print axioms from_link
#print axioms apart
end NeededExample
