import EvaluateSorts
import DelayGranted
import DelayLoaded
import DelayHeld
import LateCode
import PeLinkShownDll

/-! **Examples for the theorems about delayed imports**, with the program of `PeLinkShownDll`: a DLL that Bald linked with `/delayload:user32.dll`. The kernel runs Bald's planner and its
three writers. What they write is in the file, so the loader and the delay helper find `MessageBoxA`. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeLink.Meaning (ShownDll.file ShownDll.view ShownDll.sound ShownDll.pieces)
open PeBytes (raw)
open DelayGranted
namespace DelayExample
set_option maxRecDepth 100000

abbrev word (s : String) (h : (Evaluate.ascii s).length ≤ 255 := by decide) : _root_.bald_pe_import.bstr.bstring.BString := ⟨Evaluate.text s h⟩

def box : _root_.bald_pe_import.Needed := ⟨word "user32.dll",word "MessageBoxA",word "MessageBoxA",513#u16,false⟩
def asked : Slice _root_.bald_pe_import.Needed := .from [box] (by simp; scalar_tac)

run_def made : _root_.bald_pe_import.group asked false
def groups : Slice DelayPlaces.Library := .from [((Evaluate.text "user32.dll").deref,alloc.vec.Vec.from [here box] (by simp; scalar_tac))] (by simp; scalar_tac)
run_def plan : place.place groups .Amd64 false

/-- Where the parts are in the DLL, with the helper that it has itself. -/
def places : write.Places := ⟨8200#u64,12296#u64,4230#u64,8580#u64,0x180000000#u64,4192#u64⟩

def blank (n : Nat) (h : n ≤ 255 := by decide) : Slice Std.U8 := .from (List.replicate n 0#u8) (by simp; scalar_tac)
run_def table : write.tables (blank plan.size.val (by decide +kernel)) plan.dlls.deref places .Amd64
run_def pointers : write.slots (blank plan.writable_size.val (by decide +kernel)) plan.dlls.deref places .Amd64
run_def code : write.code (blank plan.text_size.val (by decide +kernel)) plan.dlls.deref places .Amd64

theorem good : ImportPlanned.Good asked.val := by
  rw [show asked.val = [box] from Slice.from_val ..]
  refine ⟨?_,?_,?_⟩
  · simp only [ImportPlaces.Short,PeParts.Clean]; decide +kernel
  · simp only [ImportPlaces.Short,PeParts.Clean]; decide +kernel
  · decide +kernel

/-- Bytes that a writer made are in memory, if the file has them. -/
theorem held {out : Slice Std.U8} {r : CoreLink.Region} (mem : r ∈ ShownDll.view.regions.toList) (off : Nat) (room : off+out.val.length ≤ min r.size r.stored)
    (stored : ∀ i (lt : i < (raw out.val).length), PeLink.Meaning.Confirm.look ShownDll.pieces (r.offset+off+i) = (raw out.val)[i].toNat) :
    (ShownDll.view.loads ShownDll.file).Holds (r.address+off) (raw out.val) := by
  refine PeLink.loads_holds ShownDll.sound mem (at_ := off) (k := 0) (by rw [PeBytes.raw_length]; omega) fun i lt => ?_
  rw [show ShownDll.file = PeLink.Meaning.Confirm.fileOf ShownDll.pieces from rfl,PeLink.Meaning.Confirm.bytes_look]
  exact stored i lt

theorem table_held : (ShownDll.view.loads ShownDll.file).Holds places.data.val (raw table.2.val) :=
  held (r := ShownDll.view.regions.toList[1]) (List.getElem_mem _) 8 (by decide +kernel) (by decide +kernel)
theorem pointers_held : (ShownDll.view.loads ShownDll.file).Holds places.writable.val (raw pointers.2.val) :=
  held (r := ShownDll.view.regions.toList[2]) (List.getElem_mem _) 8 (by decide +kernel) (by decide +kernel)
theorem code_held : (ShownDll.view.loads ShownDll.file).Holds places.text.val (raw code.2.val) :=
  held (r := ShownDll.view.regions.toList[0]) (List.getElem_mem _) 134 (by decide +kernel) (by decide +kernel)

theorem same : List.Forall₂ Alike made.val groups.val := by
  rw [show groups.val = _ from Slice.from_val ..]
  exact .cons ⟨by decide +kernel,rfl⟩ .nil
theorem arranged : DelayArranged.Arranged .Amd64 groups.val plan :=
  (placed made_run same plan_run (by rw [show asked.val = [box] from Slice.from_val ..]; simp) good (places := places) (by decide) (by decide +kernel) (by decide +kernel)).1

/-- **The delay helper finds `MessageBoxA` in the DLL that Bald linked**, in the slot that the plan has for it. -/
theorem granted : DelayTables.Found (ShownDll.view.loads ShownDll.file) .Amd64 places plan.dlls.val ∧
    ∃ libraries, (ShownDll.view.loads ShownDll.file).delayImports .x64 0x180000000 8200 = .ok libraries ∧
      PeLink.Meaning.ImportNeed.Grants (libraries.map (·.imports)) (asked.val.map ImportGranted.need) (slot asked.val plan 12296) true := by
  obtain ⟨_,found,rest⟩ := planned_grants (m := ShownDll.view.loads ShownDll.file) made_run same plan_run (by rw [show asked.val = [box] from Slice.from_val ..]; simp) good
    (places := places) (by decide) (by decide +kernel) (by decide +kernel) ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩ (by decide +kernel) table_run pointers_run code_run
    table_held pointers_held code_held
  exact ⟨found,rest⟩

/-- **The slot first leads to code that loads the DLL**: the row of user32.dll, and the helper. -/
theorem late : (PeLink.Meaning.Confirm.read ShownDll.file ShownDll.view).late 12304 = some (8200,4192) := by
  have found := granted.1
  have mem : plan.dlls.val[0] ∈ plan.dlls.val := List.getElem_mem _
  have thunk := (found.thunks _ mem 0 plan.dlls.val[0].imports.val[0] (List.getElem?_eq_getElem _)).2
  have resolver := (found.resolvers _ mem).2
  refine LateCode.late_ok (machine := .Amd64) (a := 4230) (t := 4242) ShownDll.sound ⟨rfl,by decide +kernel,by decide,fun h => by cases h⟩ ?_ ?_ thunk ?_ resolver
  · refine ⟨by decide +kernel,.inr (PeLink.Meaning.Confirm.moves (by decide +kernel))⟩
  · exact PeLink.Meaning.Confirm.coded (r := ShownDll.view.regions.toList[0]) (List.getElem_mem _) rfl (by decide) (by decide +kernel) (by decide +kernel)
  · exact PeLink.Meaning.Confirm.coded (r := ShownDll.view.regions.toList[0]) (List.getElem_mem _) rfl (by decide) (by decide +kernel) (by decide +kernel)

/-- **Slot and handle of user32.dll are in the writable part of the plan**, in the claim's view of the DLL. -/
theorem late_inside : (∀ i ∈ ShownDll.view.imports.toList, i.delayed = true → i ∈ plan.dlls.val.map (fun d => (DelayRead.libraryOf .Amd64 places d).imports) ∧
      ∀ s ∈ i.slots, 12296 ≤ s.1 ∧ s.1+8 ≤ 12296+plan.writable_size.val) ∧ ∀ a ∈ ShownDll.view.handles.toList, 12296 ≤ a ∧ a+8 ≤ 12296+plan.writable_size.val :=
  DelayLoaded.table_loads (places := places) arranged ShownDll.sound rfl rfl rfl (by decide) granted.1

theorem code_inside : 4230 ≤ (DelayLists.rowOf .Amd64 places plan.dlls.val[0]).start ∧ (DelayLists.rowOf .Amd64 places plan.dlls.val[0]).stop ≤ 4230+plan.text_size.val :=
  DelayLoaded.rows_inside arranged places _ (List.getElem_mem _)

/-- Bald's places for the code that loads the DLL, for its slots and for those of the other DLL, which are tables of the linker. -/
def laid : PeLink.Meaning.Laid := ⟨[(4230,plan.text_size.val),(12296,plan.writable_size.val),(8512,24)],fun k => match k with | .own 0 => some (0,0) | .own 1 => some (1,0) | .own 2 => some (2,0) | _ => none,
  fun _ _ => none,fun _ => none,fun _ => none,[],0,[]⟩
def need : PeLink.Meaning.Key → PeLink.Meaning.Need
  | .own 0 => ⟨plan.text_size.val,1,false⟩
  | .own 2 => ⟨24,1,false⟩
  | _ => ⟨plan.writable_size.val,1,false⟩
theorem code_table : laid.Table need 4230 plan.text_size.val := ⟨0,4230,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
theorem slot_table : laid.Table need 12296 plan.writable_size.val := ⟨1,12296,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩

private theorem each_held : ∀ m ∈ ShownDll.view.imports.toList, ∃ from_ size, laid.Table need from_ size ∧ ∀ s ∈ m.slots, from_ ≤ s.1 ∧ s.1+8 ≤ from_+size :=
  DelayHeld.slots_held (first := (8512,24)) (last := (12296,plan.writable_size.val)) (now := ShownDll.view.imports.toList.filter (!·.delayed))
    (later := ShownDll.view.imports.toList.filter (·.delayed)) (by decide +kernel) (fun _ => ⟨2,8512,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩) (fun _ => slot_table)
    (by decide +kernel) fun i mem => (late_inside.1 i (List.mem_filter.mp mem).1 (List.mem_filter.mp mem).2).2

/-- **The slots of both DLLs have memory of their own**, as the claim wants it: that of `WriteFile`, which loads at once, and that of `MessageBoxA`. -/
theorem all_held : (∃ from_ size, laid.Table need from_ size ∧ from_ ≤ 8520 ∧ 8528 ≤ from_+size) ∧ ∃ from_ size, laid.Table need from_ size ∧ from_ ≤ 12304 ∧ 12312 ≤ from_+size := by
  obtain ⟨f,n,table,all⟩ := each_held PeLink.Meaning.ShownDll.now[0] (.head _)
  obtain ⟨f',n',table',all'⟩ := each_held PeLink.Meaning.ShownDll.later[0].1 (.tail _ (.head _))
  exact ⟨⟨f,n,table,all (8520,.named "WriteFile" 1305) (by decide +kernel)⟩,f',n',table',all' (12304,.named "MessageBoxA" 0) (by decide +kernel)⟩

/-- The slot of `MessageBoxA` is a pointer that moves with the image. -/
theorem pointers_inside {x : PeLink.Meaning.Selected} {l : PeLink.Meaning.Link} : laid.Holds need x l 12304 8 :=
  DelayHeld.moves_held (machine := .Amd64) arranged places code_table slot_table plan.dlls.val[0] (List.getElem_mem _) (12304,10) (by decide +kernel)

run_def row : write.unwind (.new _) plan.dlls.deref places .Amd64

/-- The exception table gets a row for the code that loads the DLL. -/
theorem unwinds : PeLink.Tables.writeUnwind .x64 8448 [⟨4242,4361,8580,false⟩] = .ok ⟨(8448,12),[.ofList 8448 (raw row.2.val)]⟩ :=
  DelayLists.unwind_refines (machine := .Amd64) (places := places) (by simp) 8448 (by decide) (by decide +kernel) (by decide +kernel) rfl
    (by rw [show (List.flatMap (DelayLists.rowBytes .Amd64 places) plan.dlls.deref.val).length = 12 by decide +kernel]; scalar_tac) row_run

/-! On arm64 a jump loads its slot with `ldr x16,[x16,LOW]`. For a slot at 0x3010, that is 0x010 in units of eight bytes. -/

theorem loaded : PeLink.Reloc.Field.read .access (DelayStore.filled ThunkFields.access 0x1010 0x3010 (ThunkFields.load 16)) = 0x010 :=
  (ThunkFields.access_ok (place := 0x1010) (target := 0x3010) (by unfold DelayStore.Fills; rfl) (by decide)).2.2

#print axioms loaded
#print axioms granted
#print axioms late
#print axioms unwinds
#print axioms late_inside
#print axioms code_inside
#print axioms all_held
#print axioms pointers_inside
end DelayExample
