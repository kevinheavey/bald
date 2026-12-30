import EvaluateSorts
import ImportGranted
import ImportLoaded
import PeLinkShownDll
import PeLinkShownMingw

/-! **Examples for the theorems about import tables**, with the program of `PeLinkShownDll`: a DLL that Bald linked. Its imports are from Microsoft's own metadata, in the import library of the
crate `windows_x86_64_msvc` 0.52.6. The kernel runs Bald's planner and writer on the records that the DLL needs. -/
open Aeneas Aeneas.Std Result bald_pe_import
open PeLink.Meaning (ShownDll.file ShownDll.view ShownDll.sound ShownMingw.file ShownMingw.view ShownMingw.sound ShownMingw.rows ShownMingw.pieces)
open PeBytes (raw)
open ImportPlanned
namespace ImportExample
set_option maxRecDepth 100000

abbrev word (s : String) (h : (Evaluate.ascii s).length ≤ 255 := by decide) : bstr.bstring.BString := ⟨Evaluate.text s h⟩

def handle : Needed := ⟨word "kernel32.dll",word "GetStdHandle",word "GetStdHandle",621#u16,false⟩
def write : Needed := ⟨word "kernel32.dll",word "WriteFile",word "WriteFile",1305#u16,false⟩
def needed : Slice Needed := .from [write,handle] (by simp; scalar_tac)

run_def plan : plan_inner false needed 8#u64
run_def table : Idata.align_tables plan 8444#u64
run_def written : write_inner table 8444#u64

theorem good : Good needed.val := by
  rw [show needed.val = [write,handle] from Slice.from_val ..]
  refine ⟨?_,?_,?_⟩
  · simp only [ImportPlaces.Short,PeParts.Clean]; decide +kernel
  · simp only [ImportPlaces.Short,PeParts.Clean]; decide +kernel
  · decide +kernel

theorem some_ : needed.val ≠ [] := by rw [show needed.val = [write,handle] from Slice.from_val ..]; simp

/-- What `planned_grants` says about the plan. -/
theorem granted : PeLink.Meaning.ImportNeed.Apart (needed.val.map ImportGranted.need) (ImportGranted.slot needed.val plan (8192+plan.iat_off.val)) := by
  obtain ⟨fit,planned⟩ := planned plan_run some_ good (machine := .x64) rfl
  exact (ImportGranted.planned_grants (rva := 8192#u64) fit planned good (by decide) (by decide +kernel)).1

/-- The plan at the start of a section, and where the DLL has it. -/
theorem first : Loads .x64 needed.val 8192#u64 plan := planned_reads plan_run (.inl some_) good rfl (by decide) (by decide +kernel)
theorem second : Loads .x64 needed.val 8444#u64 table := aligned_reads plan_run some_ good rfl table_run (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- **The loader finds both functions in the DLL that Bald linked.** -/
theorem loaded : ∃ now later, ShownDll.view.imports.toList = now ++ later ∧ Given 8 now needed.val (8444+table.iat_off.val) table ∧ ∀ i ∈ later, i.delayed = true := by
  refine ImportLoaded.table_loads (v := ShownDll.view) (off := 252) second (by decide +kernel) ShownDll.sound (r := ShownDll.view.regions.toList[1]) (List.getElem_mem _) (by decide +kernel)
    (by decide +kernel) (fun buf ran i lt => ?_) (by decide +kernel) (by decide +kernel)
  cases ParseRun.same (written_run.symm.trans ran)
  have all : ∀ i (lt : i < (raw written.val).length), Relr.Elf.bytes ShownDll.file (1536+252+i) = (raw written.val)[i].toNat := by decide +kernel
  exact all i lt

/-! ## Behind an older library

`PeLinkShownMingw` has two functions of MinGW's own `libkernel32.a`, whose members are objects with pieces of the table, and one from the library above. Bald puts its row behind that
of KERNEL32.dll. -/

def box : Needed := ⟨word "user32.dll",word "MessageBoxA",word "MessageBoxA",513#u16,false⟩
def asked : Slice Needed := .from [box] (by simp; scalar_tac)

run_def mixed : plan_mixed_inner asked 20#u64 112#u64 184#u64 8#u64 true

/-- The import section of the file, with zeros where Bald's part of the table goes. -/
def older : List Std.U8 := (List.range 225).map fun i =>
  if 20 ≤ i ∧ i < 40 ∨ 112 ≤ i ∧ i < 128 ∨ 184 ≤ i then 0#u8 else ⟨BitVec.ofNat _ (PeLink.Meaning.Confirm.look PeLink.Meaning.ShownMingw.pieces (1536+i))⟩
def section_ : Slice Std.U8 := .from older (by rw [show older.length = 225 by decide +kernel]; scalar_tac)

run_def filled : write_into_inner mixed 12288#u64 section_

theorem good' : Good asked.val := by
  rw [show asked.val = [box] from Slice.from_val ..]
  refine ⟨?_,?_,?_⟩
  · simp only [ImportPlaces.Short,PeParts.Clean]; decide +kernel
  · simp only [ImportPlaces.Short,PeParts.Clean]; decide +kernel
  · decide +kernel

/-- **The loader finds the functions of both libraries in the program that Bald linked.** -/
theorem behind_older : ∃ now later, ShownMingw.view.imports.toList =
      [PeLink.offer 8 "KERNEL32.dll" 12376 [.named "GetStdHandle" 744,.named "WriteFile" 1564]] ++ now ++ later ∧
    Given 8 now asked.val (12288+112) mixed ∧ ∀ i ∈ later, i.delayed = true := by
  refine ImportLoaded.mixed_loads (v := ShownMingw.view) (older := [("KERNEL32.dll",12376,[.named "GetStdHandle" 744,.named "WriteFile" 1564])]) mixed_run
    (by rw [show asked.val = [box] from Slice.from_val ..]; simp) good' rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) filled_run
    ShownMingw.sound (r := ShownMingw.view.regions.toList[2]) (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (fun i lt => ?_) (by decide +kernel) (by decide +kernel) ?_
  · have all : ∀ i (lt : i < (raw filled.2.val).length), PeLink.Meaning.Confirm.look ShownMingw.pieces (1536+i) = (raw filled.2.val)[i].toNat := by decide +kernel
    rw [show ShownMingw.file = PeLink.Meaning.Confirm.fileOf ShownMingw.pieces from rfl,PeLink.Meaning.Confirm.bytes_look]
    exact all i lt
  · intro k q at_
    match k with
    | 0 =>
      cases Option.some.inj at_
      obtain ⟨p,there,row⟩ := ShownMingw.rows.at (by decide +kernel) (k := 0) rfl
      cases Option.some.inj there
      rw [← PeLink.Meaning.Confirm.byte_at] at row
      exact ⟨row.offered.1,by decide,row.offered.2.2⟩
    | k+1 => cases at_

/-! ## Address tables of their own

On ARM64EC the address tables are in a section of their own, since x64 code patches them. `detach_iat` takes them out of the plan. It has no translation, so `cut` does the same here. -/

def cut (a : Std.U64) : Std.U64 := if plan.iat_off.val+plan.iat_size.val ≤ a.val then ⟨BitVec.ofNat _ (a.val-plan.iat_size.val)⟩ else a
def alone : Idata := { plan with
  size := cut plan.size
  iat_off := 0#u64
  detached := true
  dlls := .from (plan.dlls.val.map fun d => { d with
    iat_off := ⟨BitVec.ofNat _ (d.iat_off.val-plan.iat_off.val)⟩
    name_rva_off := cut d.name_rva_off
    imports := .from (d.imports.val.map fun i => { i with hint_name_off := cut i.hint_name_off }) (by simp) }) (by simp) }

instance (p q : PeParts.Part) : Decidable (PeParts.Clear p q) := by unfold PeParts.Clear; infer_instance

/-- The loader finds the same two functions, with their slots in the other section. -/
theorem apart_ : ∃ out, write_apart alone 8192#u64 16384#u64 = ok (.Ok out) ∧ ∀ m : PeLink.Tables.Memory, m.Holds 8192 (raw out.table.val) → m.Holds 16384 (raw out.iat.val) →
    m.imports .arm64 8192 = .ok [⟨"kernel32.dll",false,#[(16384,.named "GetStdHandle" 621),(16392,.named "WriteFile" 1305)]⟩] := by
  have rows : ∀ k d, alone.dlls.val[k]? = some d → d.descriptor_off.val = alone.dir_off.val+20*k := by
    intro k d at_
    have one : alone.dlls.val.length = 1 := by decide +kernel
    have := (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : k = 0 := by omega
    have all : alone.dlls.val[0]?.map (·.descriptor_off.val) = some (alone.dir_off.val+20*0) := by decide +kernel
    rw [at_] at all
    exact Option.some.inj all
  obtain ⟨out,run,_,_,reads⟩ := ImportTables.write_apart_reads alone 8192#u64 16384#u64 .arm64 (.inr ⟨rfl,rfl⟩)
    ⟨by decide,by decide,by decide +kernel,by decide +kernel,rows,by simp only [PeParts.Clean]; decide +kernel,by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  exact ⟨out,run,fun m one two => (reads m one two).1.trans (congrArg Except.ok (by decide +kernel))⟩

#print axioms apart_
#print axioms granted
#print axioms loaded
#print axioms behind_older
end ImportExample
