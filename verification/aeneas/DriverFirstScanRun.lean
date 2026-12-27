import DriverFirstScanControls
import DriverFirstScanSample

/-! Parse the actual caller as file one and use the output of the
two-file control walk at its PC32 global ID. The provider is synthetic,
so this control tests the job and range without claiming resolution. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverFirstScanRun
open DriverScanJoinControls DriverScanJoinCaller DriverPositiveExample DriverReadJoin
open DriverScanJoin DriverScanJoinFile DriverScanSeeds DriverScanTargetsDispatch
open DriverFirstScan DriverFirstScanJob DriverScanFlagSeed DriverFirstScanControls
open Scan.Loop Scan.Static bald_layout_placement bald_reloc_records
open DriverProductionRoot.Bald (stamp)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Measured (v : BaldStage.Parsed World) (r : bald_elf_abi.Rela) : Prop :=
  ∃ t : Inputs World,
  t.file = 1#u32 ∧ t.obj = v.file ∧ t.common.global_flags.val = [0#u8,6#u8] ∧
  globalAt (context t) (row r).symbol = some 1#u32 ∧ AtPC (walk v 0#u32) t r ∧
  (∀ k < 8, (v.rows k).length < 2^32) ∧
  v.file.first_global.val = 1 ∧ (row r).code = 2 ∧ (row r).symbol = 2 ∧
  Picks (pair v) (stage 6#u64) 1 1 ∧ Picks (pair v) (stage 6#u64) 1 3 ∧
  ∃ x rs ds txt, Started (walk v 0#u32) (template v) t x ∧
    bald_input_types.ObjectFile.relas_for t.obj 1#usize = ok (.Ok rs) ∧
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (context t) 1#usize rs = ok (.Ok txt) ∧
    count rs = 1 ∧ Relocations.get rs 0#usize = ok (some r) ∧
    bald_input_types.ObjectFile.relas_for t.obj 3#usize = ok (.Ok ds) ∧
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (context t) 3#usize ds =
      ok (.Ok DriverScanText.blank) ∧ count ds = 0

theorem run (wide : System.Platform.numBits = 64) (par origin) :
    ∃ u r, parse (sampleReader par origin) "a.o" PC.first = some u ∧
      Measured (stamp origin 1 u) r := by
  have := bald_input_parse.Sample.quiet
  have := bald_input_parse.Sample.quiet_tables
  have := bald_input_parse.Sample.quiet_classes
  let reader := sampleReader par origin
  have keys : DriverScanText.Targets reader.views := fun _ => rfl
  have laws := contracts wide par origin
  obtain ⟨f,u,good,call,got,_,few⟩ := DriverFirstScanSample.callerBounds wide par origin 1
  let v := stamp origin 1 u
  have jobFacts := facts v (width reader laws good got)
  obtain ⟨t,success,out⟩ := first_from_walk (built v) (template v)
  obtain ⟨vec,run_,eq,_⟩ := first_success jobFacts success
  subst t
  let t := job (walk v 0#u32) vec (template v)
  obtain ⟨size,num,s,d,w,hs,hd,flags,kind,other,rs,pc,sym,ds⟩ := DriverScanJoinCaller.observed good.2.1 got.1
  have code : DriverScanText.Codes PC.first f s :=
    ⟨_,rs,by simp [pc],by simp [kind]⟩
  have data : DriverScanText.Codes PC.first f d := ⟨_,ds,by simp,by simp⟩
  have domain : Domain (pair v) (stage 6#u64) 1 PC.first f := by
    intro i z at_ sel
    rcases selected (v := v) (flags := 6#u64) sel with h|h
    · rw [h,hs] at at_
      cases Option.some.inj at_
      exact code
    · rw [h,hd] at at_
      cases Option.some.inj at_
      exact data
  have placedRows : DriverScanTargets.Tables access (pair v) (stage 6#u64) (template v) := by
    refine ⟨rfl,?_,fun _ => rfl,rfl⟩
    intro z slot
    have same : v = z := Option.some.inj slot
    subst z
    change 8 = (stamp origin 1 u).file.sections.val.length
    rw [got.1.sections.length_eq,Array.length_toList,size]
  have put : Installed reader (pair v) 1 "a.o" PC.first := by
    unfold Installed
    rw [call]; rfl
  have static : DriverScanSeeds.Static t := static_job jobFacts run_
  have targets := (DriverFirstScan.tables (program := pair v) jobFacts placedRows success).1
  have ⟨_,_,_,_,all⟩ := material reader laws keys good put (v := v) (t := t) rfl rfl
  obtain ⟨direct,quiet_,indices,x,init,ready,scan⟩ :=
    scanned_file reader laws keys good put targets static (placed _) domain
  obtain ⟨_,rows,txt,_,_,relas,sect,_,_,_,l,found,n,each⟩ :=
    all 1#usize s hs (by rw [flags]; decide) code
  obtain ⟨_,emptyRows,_,_,_,readD,_,_,_,_,l',found',zero,_⟩ :=
    all 3#usize d hd (by rw [other]; decide) data
  cases Option.some.inj (rs.symm.trans found)
  cases Option.some.inj (ds.symm.trans found')
  obtain ⟨r,get,_⟩ := Scan.Static.read rows 0#usize (by rw [n]; exact Nat.zero_lt_succ _)
  have exact_ := each 0#usize
  simp only [get,bind_ok,Option.map_some,ok.injEq] at exact_
  have eq : row r = w := Option.some.inj exact_
  have start_ := started (program := pair v) jobFacts success (x := x)
    ⟨direct,quiet_,indices,init,ready,scan⟩
  have atId : globalAt (context t) (row r).symbol = some 1#u32 := by
    unfold globalAt
    change (if v.file.first_global.val ≤ (row r).symbol then
      globals.val[(row r).symbol - v.file.first_global.val]? else none) = _
    have split : v.file.first_global.val = 1 := num
    rw [split,eq,sym]
    rfl
  have used : AtPC (walk v 0#u32) t r := by
    apply position start_.2.2.2.2.2.2.1 1#u32 6#u8 atId _ (by decide) (by decide)
    change t.common.global_flags.val[1]? = _
    change t.common.global_flags.val = _ at out
    rw [out]; rfl
  refine ⟨u,r,call,t,rfl,rfl,out,atId,used,few,num,by rw [eq]; exact pc,by rw [eq]; exact sym,
    DriverScanJoinCaller.pick got.1 hs (.inl ⟨rfl,flags⟩),DriverScanJoinCaller.pick got.1 hd (.inr ⟨rfl,other⟩),
    x,rows,emptyRows,txt,start_,relas,sect x,n,get,readD,
    DriverScanText.empty_section _ _ _ zero x,zero⟩

#print axioms run
end LinkReference.Equivalence.DriverFirstScanRun
