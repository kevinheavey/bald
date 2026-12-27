import DriverScanJoinRows

/-! Materialize Held once for the whole file and select two loaded
positions. Empty tables and actual records share the same functions. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoinFile
open DriverScanJoin DriverScanJoinRows DriverScanSeeds DriverProductionSlots DriverScanTargetsDispatch
open DriverReadJoin (Reader Eligible Contracts)
open bald_layout_placement bald_reloc_records Scan.Static
open bald_reloc_scan_x86_64.bald_reloc_scan_loop
open Relr.Elf.Objects (FileInfo)
attribute [local instance high] DriverScanText.shared
set_option maxHeartbeats 1500000

variable {τ : Type} [Foreign τ] [Calls τ] {program : BaldStage.Program τ}
  {s : BaldStage.Sections} {t : Inputs τ} {a : DriverScanTargets.Access τ}
  {path : String} {b : ByteArray} {f : FileInfo}

/-- Bounds on the materialized side tables and consistency of extended
symbol indices. No scanner calls occur in these obligations. -/
def Bounds (program : BaldStage.Program τ) (n : Nat) (f : FileInfo) : Prop :=
  ∀ v, program.files[n]? = some v →
    (∀ (j : Nat) y z, v.file.symbols.val[j]? = some y → f.symbols[j]? = some z →
      y.st_shndx.val = 0xffff → z.sect ≠ 0) ∧
    ∀ j < f.sections.size, (v.rows j).length < 2^32

def Whole (t : Inputs τ) (x : X86 (σ := τ)) : Prop :=
  DirectFile t ∧ scanFile t = some quiet ∧
  ScanTargets.indices t.places = ok ⟨0#usize,t.obj.sections.len⟩ ∧
  start t = ok x ∧ DriverScanSeeds.Ready t x ∧
  ∀ d : demands.Demands, scan_sections (target (σ := τ)) x (context t) t.places
    ⟨0#usize,t.obj.sections.len⟩ d = ok (.Ok (),x,d)

variable {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [bald_input_parse.Quiet σ] [bald_input_parse.QuietTables σ] [bald_input_parse.QuietClasses σ]
  (reader : Reader σ τ)
  (laws : Contracts reader) (keys : DriverScanText.Targets reader.views)
  (good : Eligible path b f) (put : Installed reader program t.file.val path b)
  (tables : DriverScanTargets.Tables a program s t) (static : DriverScanSeeds.Static t)
  (placed : DriverScanTargets.Placed s t.file.val) (codes : Domain program s t.file.val b f)
  (bounds : Bounds program t.file.val f)
include laws keys good put tables static placed codes bounds

theorem whole :
    ∃ x rows text, Whole t x ∧ Held x (context t) rows text b f ∧
      ∀ (k : Std.Usize) sec, f.sections[k.val]? = some sec → Picks program s t.file.val k.val →
      ∀ records, Edited.rowsFor b f sec = some records →
      Taken t s x (rows k.val) (text k.val) k sec ∧ count (rows k.val) = records.length ∧
      ∀ i : Std.Usize, ∀ recd, records[i.val]? = some recd →
        ∃ r, Relocations.get (rows k.val) i = ok (some r) ∧ row r = recd := by
  obtain ⟨v,file,obj,_⟩ := DriverScanTargets.header tables static
  obtain ⟨got,_,side,raw,_⟩ := material reader laws keys good put file obj.symm
  obtain ⟨extended,few⟩ := bounds v file
  have room : b.size + 32 ≤ Std.Usize.max := by
    have small : b.size < 2^32 - 1 := Nat.lt_of_not_le fun big => good.2.2.2 (.huge big)
    simp [Std.Usize.max,Std.Usize.numBits,laws.wide]
    omega
  obtain ⟨rows,text,held,_⟩ := DriverScanText.held got.1 side raw extended few room t obj.symm
  obtain ⟨direct,quiet_,indices,x,init,ready,scan⟩ :=
    scanned_file reader laws keys good put tables static placed codes
  refine ⟨x,rows,text,⟨direct,quiet_,indices,init,ready,scan⟩,held x,?_⟩
  intro k sec here pick records decode
  have lt : k.val < t.obj.sections.val.length := by
    rw [← obj,got.1.sections.length_eq,Array.length_toList]
    exact (Array.getElem?_eq_some_iff.mp here).1
  exact take_rows tables placed good static ready
    (guarded reader laws keys good put tables static placed codes k lt) (held x) here pick decode

theorem pair {k d i : Std.Usize} {sec other : Relr.Elf.Objects.Section}
    {records : List LinkCrel.Record} {recd : LinkCrel.Record}
    (here : f.sections[k.val]? = some sec) (pick : Picks program s t.file.val k.val)
    (decode : Edited.rowsFor b f sec = some records) (hit : records[i.val]? = some recd)
    (there : f.sections[d.val]? = some other) (also : Picks program s t.file.val d.val)
    (none_ : Edited.rowsFor b f other = some []) :
    ∃ x rows text r, Whole t x ∧ Held x (context t) rows text b f ∧
      Taken t s x (rows k.val) (text k.val) k sec ∧
      count (rows k.val) = records.length ∧ Relocations.get (rows k.val) i = ok (some r) ∧
      row r = recd ∧ sec.kind ≠ 8 ∧ sec.kind ≠ 0 ∧
      Taken t s x (rows d.val) (text d.val) d other ∧
      count (rows d.val) = 0 ∧ text d.val = DriverScanText.blank ∧
      ∀ j, Relocations.get (rows d.val) j = ok none := by
  obtain ⟨x,rows,text,all,held,each⟩ := whole reader laws keys good put tables static placed codes bounds
  obtain ⟨taken,num,read⟩ := each _ _ here pick _ decode
  obtain ⟨r,get,exact_⟩ := read i recd hit
  obtain ⟨blank,zero,_⟩ := each _ _ there also _ none_
  obtain ⟨rs,found,_,stored⟩ := codes k sec here pick
  cases Option.some.inj (decode.symm.trans found)
  have kind := stored (fun e => by rw [e,List.getElem?_nil] at hit; contradiction)
  exact ⟨x,rows,text,r,all,held,taken,num,get,exact_,kind.1,kind.2,blank,zero,
    DriverScanJoinRows.empty blank zero⟩

#print axioms whole
#print axioms pair
end LinkReference.Equivalence.DriverScanJoinFile
