import DriverScanJoin

/-! Replay any two selected sections with the very scanner initialized
for the file. Keep both the physical index and the decoded record. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoinRows
open DriverScanJoin DriverScanSeeds DriverScanTargetsDispatch DriverProductionSlots
open bald_layout_placement bald_reloc_records Scan.Static
open bald_reloc_scan_x86_64.bald_reloc_scan_loop
open Relr.Elf.Objects (FileInfo)
attribute [local instance high] DriverScanText.shared
set_option maxHeartbeats 1400000

variable {τ : Type} [Foreign τ] [Calls τ] {program : BaldStage.Program τ}
  {s : BaldStage.Sections} {t : Inputs τ} {a : DriverScanTargets.Access τ}
  {path : String} {b : ByteArray} {f : FileInfo}
  {x : X86 (σ := τ)} {rows : Nat → Relocations} {text : Nat → X86Section}
  {k : Std.Usize} {sec : Relr.Elf.Objects.Section}

/-- Evidence that the scan takes the ordinary loaded branch at this
input position, including the exact output number and both flag words. -/
def Route (t : Inputs τ) (s : BaldStage.Sections) (k : Std.Usize) (sec : Relr.Elf.Objects.Section) : Prop :=
  ∃ place index out head,
    s.placements t.file.val k.val = some place ∧
    ScanTargets.get t.places k = ok (some place.out_sec) ∧ 2 < place.out_sec.val ∧
    PlacementTarget.output_index place.out_sec = ok index ∧
    index.val = (~~~place.out_sec).val ∧ s.outputs[index.val]? = some out ∧
    (context t).common.section_flags.val[index.val]? = some out.flags ∧
    (context t).obj.sections.val[k.val]? = some head ∧ head.sh_flags.val = sec.flags ∧
    out.flags &&& head.sh_flags &&& 2#u64 ≠ 0#u64

theorem route (tables : DriverScanTargets.Tables a program s t) (static : DriverScanSeeds.Static t)
    (placed : DriverScanTargets.Placed s t.file.val) (pick : Picks program s t.file.val k.val)
    {head} (own : (context t).obj.sections.val[k.val]? = some head)
    (same : head.sh_flags.val = sec.flags) : Route t s k sec ∧ sec.flags &&& 2 ≠ 0 := by
  have lt : k.val < t.obj.sections.val.length := (List.getElem?_eq_some_iff.mp own).1
  obtain ⟨u,r,h,file,atRow,hit,_,source,_,more⟩ :=
    DriverScanTargets.guard_row tables static placed k lt
  obtain ⟨v,p,id,out,z,slot,atP,which,found,header,both⟩ := pick
  cases Option.some.inj (file.symm.trans slot)
  cases Option.some.inj (atRow.symm.trans atP)
  cases Option.some.inj (source.symm.trans header)
  have high := above which
  obtain ⟨index,w,run,decoded,value,lookup,flags⟩ :=
    more (fun e => by rw [e] at high; exact absurd high (by decide))
      (fun e => by rw [e] at high; exact absurd high (by decide))
  have num : index.val = id.val := by
    have eq : ~~~r.out_sec = id := by simpa using decoded.symm.trans which
    rw [value,eq]
  rw [num] at lookup
  cases Option.some.inj (found.symm.trans lookup)
  obtain ⟨_,slot',eq,_⟩ := DriverScanTargets.header tables static
  cases Option.some.inj (file.symm.trans slot')
  rw [eq] at source
  cases Option.some.inj (own.symm.trans source)
  refine ⟨⟨_,_,_,_,atRow,hit,high,run,value,by rw [num]; exact found,flags,own,same,both⟩,?_⟩
  intro zero
  apply (DriverScanTargets.allocated both).2
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and,same]
  exact zero

def Taken (t : Inputs τ) (s : BaldStage.Sections) (x : X86 (σ := τ))
    (rs : Relocations) (txt : X86Section) (k : Std.Usize) (sec : Relr.Elf.Objects.Section) : Prop :=
  Route t s k sec ∧ sec.index = k.val ∧ sec.flags &&& 2 ≠ 0 ∧ sec.flags &&& 0x800 = 0 ∧
  bald_input_types.ObjectFile.relas_for (context t).obj k = ok (.Ok rs) ∧
  X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (context t) k rs = ok (.Ok txt) ∧
  ∀ d : demands.Demands, scan_section (target (σ := τ)) x (context t) t.places k d = ok (.Ok (),x,d)

theorem take_rows (tables : DriverScanTargets.Tables a program s t)
    (placed : DriverScanTargets.Placed s t.file.val) (good : DriverReadJoin.Eligible path b f)
    (static : DriverScanSeeds.Static t) (ready : DriverScanSeeds.Ready t x)
    (reads : Reads t k) (held : Held x (context t) rows text b f)
    (here : f.sections[k.val]? = some sec) (pick : Picks program s t.file.val k.val)
    {records} (decode : Edited.rowsFor b f sec = some records) :
    Taken t s x (rows k.val) (text k.val) k sec ∧ count (rows k.val) = records.length ∧
    ∀ i : Std.Usize, ∀ recd, records[i.val]? = some recd →
      ∃ r, Relocations.get (rows k.val) i = ok (some r) ∧ row r = recd := by
  obtain ⟨h,z,own,head,num,same,_,_,_,go⟩ := held.sections k (Array.getElem?_eq_some_iff.mp here).1
  cases Option.some.inj (here.symm.trans head)
  obtain ⟨path_,loaded⟩ := route (sec := sec) tables static placed pick own same
  have mem : sec ∈ f.sections.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact here)
  have bits := List.all_eq_true.mp (DriverScanText.plain good) sec mem
  simp only [Bool.and_eq_true,beq_iff_eq] at bits
  obtain ⟨relas,bytes,_,at_⟩ := go loaded
  obtain ⟨numRows,each⟩ := at_ bits.1.1 _ decode
  refine ⟨⟨path_,num,loaded,bits.1.1,relas,bytes,section_kept t ready k reads⟩,numRows,?_⟩
  intro i recd hit
  obtain ⟨r,get,_⟩ := Scan.Static.read (rows k.val) i (by rw [numRows]; exact (List.getElem?_eq_some_iff.mp hit).1)
  exact ⟨r,get,Option.some.inj ((each i r get).symm.trans hit)⟩

theorem empty (taken : Taken t s x (rows k.val) (text k.val) k sec) (zero : count (rows k.val) = 0) :
    text k.val = DriverScanText.blank ∧ ∀ i, Relocations.get (rows k.val) i = ok none := by
  have eq := taken.2.2.2.2.2.1.symm.trans (DriverScanText.empty_section (context t) k _ zero x)
  exact ⟨by simpa using eq,fun i => past _ i (by rw [zero]; omega)⟩

#print axioms route
#print axioms take_rows
#print axioms empty
end LinkReference.Equivalence.DriverScanJoinRows
