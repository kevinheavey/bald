import Mathlib.Tactic.IntervalCases
import DriverScanDirect
import DriverPositiveExampleImage
import ScanHeardWitness

/-! Use the retained .text of the two-object PC32 witness. The scan
fixture supplies the inputs inspected by the row, not an entire parse. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanDirect.Controls
open Scan.Static Scan.Loop Scan.Forms bald_reloc_scan_loop bald_reloc_records
open ScanHeardWitness (Toy some_ demands_)
open DriverPositiveExample.PC (program plans files)
open DriverRouteEvidence.Witness (j1)
open LinkEvaluate (go)
open SystemLink.Stages (Slots)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

noncomputable def atom : SystemLink.Atom := program.atoms[0]!
def rela : bald_elf_abi.Rela := ⟨3#u64,8589934594#u64,(-4)#i64⟩
def table : Relocations := .Full (some_ [rela])
def text : X86Section := ⟨some_ [72#u8,141#u8,5#u8,0#u8,0#u8,0#u8,0#u8,195#u8],true,false⟩

private def definition (file : Std.U32) : bald_resolve_types.Global (σ := Toy) :=
  ⟨(),0#u32,.Section ⟨file,1#u32⟩,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def context (flag : Std.U8) : FileCx (σ := Toy) :=
  {ScanHeardWitness.file with
    common := {ScanHeardWitness.common with
      global_flags := some_ [0#u8,flag] (by simp)
      resolution := {ScanHeardWitness.names with
        globals := .from [definition 0#u32,definition 1#u32] (by simp; scalar_tac)
        file_globals := .from [some_ [0#u32,1#u32],some_ [1#u32]] (by simp; scalar_tac)}}
    obj := {ScanHeardWitness.object with
      e_machine := 62#u16
      first_global := 1#usize
      symbols := some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
        ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
      sections := some_ [ScanHeardWitness.header 0#u32 0#u64 0#u64,ScanHeardWitness.header 1#u32 6#u64 8#u64]
      data := text.bytes
      relas := ⟨some_ [0#u32,1#u32],some_ [table],false,some_ []⟩}
    globals := some_ [0#u32,1#u32]
    global_flags := some_ [0#u8,flag] (by simp)}

theorem use : Use (context 0#u8) rela :=
  ⟨rfl,⟨⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩,rfl,rfl⟩,⟨1#u32,0#u8,rfl,rfl,rfl,rfl⟩⟩

theorem got : Relocations.get table 0#usize = ok (some rela) := by
  obtain ⟨r,h,_⟩ := Scan.Static.read table 0#usize (by decide +kernel)
  have at_ : some rela = some r := by
    simpa [some_] using ScanHeardWitness.got (l := some_ [rela] (by decide)) h
  rw [at_]
  exact h

theorem positive :
    go (System.program j1) files = .ok program ∧
    Served program atom 0 (context 0#u8) text table 0#usize rela ∧
    ∃ x : X86 (σ := Toy), x.options.keep_slots = true ∧
      scan_relocation false (target (σ := Toy)) x text (context 0#u8) (1#usize,table,0#usize)
        true demands_ = ok (.Ok 1#usize,x,text,demands_) := by
  have h : Served program atom 0 (context 0#u8) text table 0#usize rela := by
    have kept : program.atoms[0]? = some atom := by kernel_rfl
    refine served (file := 1) (section_ := 1) (off := 0) (by kernel_rfl) (by kernel_rfl)
      plans (Array.mem_of_getElem? kept) got (by kernel_rfl) (by kernel_rfl) ?_
      (by kernel_rfl) rfl use (by kernel_rfl) (by decide +kernel)
    intro j
    by_cases lt : j < 8
    · interval_cases j <;> kernel_rfl
    · have size : atom.data.data.size = 8 := by kernel_rfl
      have len : (nats text.bytes).length = 8 := rfl
      rw [Relr.Elf.bytes,dite_eq_right (by omega),List.getElem?_eq_none (by omega)]
      rfl
  refine ⟨DriverPositiveExample.PC.programs,h,?_⟩
  obtain ⟨t,built,_⟩ := Scan.Classes.static_class false false
  let x : X86 (σ := Toy) := ⟨0#u32,{ScanHeardWitness.options with keep_slots := true},t⟩
  exact ⟨x,rfl,h.run x false built rfl _ _⟩

theorem interposed : ¬ Scan.Loop.Agree program (context 1#u8) rela (program.link.key 0 2) := by
  intro agree
  have named : Names (context 1#u8) rela 1#u32 := by
    intro si h
    rw [global_exact,h]; rfl
  have shared : Shared (context 1#u8) 1#u32 := ⟨1#u8,rfl,by decide,rfl,rfl⟩
  have no : Slots.bound program (program.link.key 0 2) = false := by kernel_rfl
  exact Bool.noConfusion (no.symm.trans (agree.shared _ named shared))

theorem corrupt : ¬ Scan.Loop.Same program atom 0
    ⟨some_ [72#u8,141#u8,5#u8,1#u8,0#u8,0#u8,0#u8,195#u8],true,false⟩ rela := by
  intro same
  have wrong : (0 : Nat) = 1 := same.bytes 3
  contradiction

theorem truncated : ¬ Served program atom 0 (context 0#u8)
    ⟨some_ [72#u8,141#u8,5#u8,0#u8,0#u8,0#u8],true,false⟩ table 0#usize rela :=
  fun h => absurd h.inside (by decide +kernel)

private def bad : bald_elf_abi.Rela := {rela with r_info := 4294967298#u64}

/-- Same on its own does not check the symbol number. Even if both
translated inputs agree on the wrong symbol, the active row rejects it. -/
theorem wrongSymbol :
    ¬ Served program atom 0 (context 0#u8) text (.Full (some_ [bad] (by simp))) 0#usize bad := by
  intro h
  have eq := congrArg (Option.map SystemLink.Reloc.symbol) h.present
  have left : Option.map SystemLink.Reloc.symbol (Slots.source program atom).relocs[0]? =
      some 2 := by kernel_rfl
  have right : Option.map SystemLink.Reloc.symbol (some (SystemLink.Reloc.ofCrel (row bad))) =
      some 1 := by kernel_rfl
  rw [left,right] at eq
  have wrong := Option.some.inj eq
  contradiction

theorem skipNone :
    ordinal [⟨0,0,0,0⟩,row rela,row rela] 2 = 1 ∧
    (SystemLink.Reader.active [⟨0,0,0,0⟩,row rela,row rela])[1]? =
      some (SystemLink.Reloc.ofCrel (row rela)) := ⟨rfl,rfl⟩

#print axioms positive
#print axioms interposed
#print axioms corrupt
#print axioms truncated
#print axioms wrongSymbol
#print axioms skipNone
end LinkReference.Equivalence.DriverScanDirect.Controls
