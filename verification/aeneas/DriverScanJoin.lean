import DriverScanTargetsDispatch
import DriverScanTextJoin

/-! Join the stamped parser occurrence to the whole placed scan range.
The opcode restriction is on reference records of selected sections only. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoin
open bald_layout_placement
open DriverScanSeeds DriverProductionSlots DriverScanTargetsDispatch
open DriverReadJoin (Reader Eligible Delivered Contracts)
open DriverProductionRoot.Bald (stamp)
open Relr.Elf.Objects (FileInfo)
attribute [local instance high] DriverScanText.shared
set_option maxHeartbeats 1200000

variable {σ τ : Type} [bald_input_parse.Foreign σ] [Foreign τ] [Calls τ]
  [bald_input_parse.Calls σ] (reader : Reader σ τ)

variable [bald_input_parse.Quiet σ] [bald_input_parse.QuietTables σ] [bald_input_parse.QuietClasses σ]

omit [Calls τ] in
theorem width (laws : Contracts reader) {n path b f u} (good : Eligible path b f)
    (got : Delivered reader n path b f u) : u.file.elf32 = false := by
  obtain ⟨_,short,d,z,eq,_,call,_,_,rfl,_⟩ := got
  subst b
  obtain ⟨_,_,_,a,other,_,_,_,wide,_⟩ := DriverProductionParse.probe laws.wide laws.layouts
    laws.relas laws.ids laws.blames reader.par reader.storage reader.cache (toStr path short)
    laws.gnu good.2.1 good.2.2.1 good.2.2.2
  have same : z = a := by simpa using call.symm.trans other
  change z.elf32 = false
  rw [same,wide]

variable {program : BaldStage.Program τ} {s : BaldStage.Sections} {t : Inputs τ}
  {a : DriverScanTargets.Access τ} {path : String} {b : ByteArray} {f : FileInfo}

/-- Setter obligation for this occurrence, including its side tables. -/
def Installed (program : BaldStage.Program τ) (n : Nat) (path : String) (b : ByteArray) : Prop :=
  program.files[n]? = (DriverReadJoin.parse reader path b).map (stamp reader.origin n)

def Domain (program : BaldStage.Program τ) (s : BaldStage.Sections) (n : Nat)
    (b : ByteArray) (f : FileInfo) : Prop :=
  ∀ (i : Std.Usize) sec, f.sections[i.val]? = some sec →
    Picks program s n i.val → DriverScanText.Codes b f sec


theorem material (laws : Contracts reader) (keys : DriverScanText.Targets reader.views)
    (good : Eligible path b f) (put : Installed reader program t.file.val path b)
    {v} (file : program.files[t.file.val]? = some v) (obj : t.obj = v.file) :
    Delivered reader t.file.val path b f v ∧ t.obj.elf32 = false ∧
    Scan.Reads.Beside v ∧ v.file.decompressed = none ∧
    ∀ (i : Std.Usize) sec, f.sections[i.val]? = some sec → sec.flags &&& 2 ≠ 0 →
      DriverScanText.Codes b f sec → DriverScanText.Text t i b f sec := by
  obtain ⟨u,call,got,side,raw,all⟩ := DriverScanText.direct_text reader laws keys t.file.val good
  unfold Installed at put
  rw [call,Option.map_some] at put
  cases Option.some.inj (put.symm.trans file)
  exact ⟨got,by rw [obj]; exact width reader laws good got,side,raw,all t obj⟩

/-- Both foreign target calls, the header and output lookup are from
guard_row. The only remaining branch uses the parser at that very index. -/
theorem guarded (laws : Contracts reader) (keys : DriverScanText.Targets reader.views)
    (good : Eligible path b f) (put : Installed reader program t.file.val path b)
    (tables : DriverScanTargets.Tables a program s t) (static : DriverScanSeeds.Static t)
    (placed : DriverScanTargets.Placed s t.file.val) (codes : Domain program s t.file.val b f)
    (i : Std.Usize) (lt : i.val < t.obj.sections.val.length) : Reads t i := by
  obtain ⟨v,row,h,file,atRow,hit,ordinary,source,own,more⟩ :=
    DriverScanTargets.guard_row tables static placed i lt
  refine ⟨_,hit,fun drop merge => ⟨ordinary,?_⟩⟩
  obtain ⟨k,out,run,which,value,found,flags⟩ := more drop merge
  refine ⟨k,out.flags,h,run,flags,own,fun both => ?_⟩
  rw [value] at found
  have pick : Picks program s t.file.val i.val := ⟨_,_,_,_,_,file,atRow,which,found,source,both⟩
  obtain ⟨w,slot,same,_⟩ := DriverScanTargets.header tables static
  cases Option.some.inj (file.symm.trans slot)
  obtain ⟨got,_,_,_,all⟩ := material reader laws keys good put file same.symm
  have small := (List.getElem?_eq_some_iff.mp source).1
  have bound : i.val < f.sections.toList.length := got.1.sections.length_eq ▸ small
  have agree := (List.forall₂_iff_get.mp got.1.sections).2 i.val small bound
  have eq := (List.getElem?_eq_some_iff.mp source).2
  simp only [List.get_eq_getElem,eq,Array.getElem_toList] at agree
  have valid : i.val < f.sections.size := by simpa using bound
  have loaded : f.sections[i.val].flags &&& 2 ≠ 0 := by
    intro zero
    apply (DriverScanTargets.allocated both).2
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and,agree.flags]
    exact zero
  have here := Array.getElem?_eq_getElem valid
  obtain ⟨_,r,z,_,_,relas,sect,direct,_⟩ := all i _ here loaded (codes i _ here pick)
  exact ⟨r,z,relas,sect,direct⟩

theorem scanned_file (laws : Contracts reader) (keys : DriverScanText.Targets reader.views)
    (good : Eligible path b f) (put : Installed reader program t.file.val path b)
    (tables : DriverScanTargets.Tables a program s t) (static : DriverScanSeeds.Static t)
    (placed : DriverScanTargets.Placed s t.file.val) (codes : Domain program s t.file.val b f) :
    DirectFile t ∧ scanFile t = some quiet ∧
    ScanTargets.indices t.places = ok ⟨0#usize,t.obj.sections.len⟩ ∧
    ∃ x, start t = ok x ∧ DriverScanSeeds.Ready t x ∧ ∀ out : bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands,
      bald_reloc_scan_loop.scan_sections (Scan.Static.target (σ := τ)) x (context t) t.places
        ⟨0#usize,t.obj.sections.len⟩ out = ok (.Ok (),x,out) := by
  obtain ⟨v,_,same,run⟩ := DriverScanTargets.header tables static
  rw [same] at run
  have each : ∀ i : Std.Usize, (0#usize).val ≤ i.val → i.val < t.obj.sections.len.val → Reads t i :=
    fun i _ => guarded reader laws keys good put tables static placed codes i
  have direct : DirectFile t := ⟨static,_,_,run,Nat.zero_le _,each⟩
  exact ⟨direct,scanned direct,run,scan_preserves t static _ _ _ run ⟨Nat.zero_le _,Nat.le_refl _⟩ each⟩

#print axioms width
#print axioms material
#print axioms guarded
#print axioms scanned_file
end LinkReference.Equivalence.DriverScanJoin
