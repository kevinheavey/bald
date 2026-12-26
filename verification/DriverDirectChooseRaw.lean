import DriverDirectChooseStage
import DriverDirectInputs

/-! The static ld.bfd argument family, with either strip setting. The
reference program below is compared as a Result, including refusals. -/
namespace LinkReference.Equivalence.DriverDirectChoose
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverStripParity DriverDirectLibPair
open LinkEvaluate
open LinkReference.System (snap_ok)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {disk : Files} {paths : List String} {strip : Bool}

/-- The settings step uses no filenames or disk contents in this profile. -/
def options : Options :=
  let j := (state false []).job
  ((System.settings (System.yielding j) .x86 none : Snapshot _).run
    {read := fun _ => none}).toOption.getD {}

theorem plain : Plain options := by constructor <;> kernel_rfl

reach target from DriverDirectLibPairCommand in LinkReference.Equivalence.DriverDirectLibPair

/-- Neither the filename suffix nor stripping changes these options. -/
private theorem configured {src : ScriptSource.State} {o : Options} {xs : List Input}
    (domain : Domain disk (argv strip paths))
    (ok : (job strip paths >>= System.opened).run disk = .ok (src,o,xs)) : o = options := by
  obtain ⟨s,read,m,files⟩ := sources domain
  rw [exactJob domain] at read ok
  let j := (state strip paths).job
  change (j.read : Snapshot _).run disk = _ at read
  change (System.opened j : Snapshot _).run disk = _ at ok
  unfold System.opened at ok
  obtain ⟨⟨st,text⟩,first,ok⟩ := snap_ok.mp ok
  rw [read] at first
  cases first
  obtain ⟨mach,got,ok⟩ := snap_ok.mp ok
  rw [target domain m files] at got
  cases got
  obtain ⟨opts,setting,ok⟩ := snap_ok.mp ok
  have fixed : (System.settings (System.yielding j) .x86 none : Snapshot _).run disk =
      .ok options := by cases strip <;> rfl
  cases Except.ok.inj (setting.symm.trans fixed)
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  split at ok
  · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,adjust,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  obtain ⟨_,pull,exported⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp adjust)
  unfold System.pulling at pull
  rw [show j.loading.globs = [] from rfl] at pull
  cases pull
  unfold System.exporting at exported
  obtain ⟨_,_,exported⟩ := CoreLink.bind_ok.mp exported
  rw [show j.finish.exports = none from rfl] at exported
  cases exported
  rfl

private theorem informed (b : Bool) (ps : List String) (xs : List Input) :
    System.informed (state b ps).job options xs = .ok options := by
  unfold System.informed
  have stack : (options.lazy || (state b ps).job.stacked) = true := by cases b <;> rfl
  have loaded : (state b ps).job.finish.loadedOnly = false := by cases b <;> rfl
  simp only [stack,loaded,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl

def labelInputs (xs : List Input) (p : Selection) : Selection :=
  {p with named := .ofList (System.named xs p.link)}

private theorem program {s : ScriptSource.State} {fs : List ObjectFile}
    (domain : Domain disk (argv strip paths))
    (opened : (job strip paths >>= System.opened).run disk = .ok (s,options,fs.map Input.object)) :
    (job strip paths >>= System.program).run disk =
      (direct options fs []).map (labelInputs (fs.map Input.object)) := by
  rw [exactJob domain] at opened ⊢
  let j := (state strip paths).job
  change (System.opened j : Snapshot _).run disk = _ at opened
  change (System.program j : Snapshot _).run disk = _
  rw [← go_is,System.program,go_bind,go_is,opened,ok_bind]
  dsimp only
  rw [go_lift,informed,← choose plain]
  unfold Chosen.choose
  simp only [Bind.bind,Except.bind]
  cases settleNames options (fs.map Input.object) with
  | error => rfl
  | ok x =>
    obtain ⟨f,i⟩ := x
    dsimp only
    cases trim (fs.map Input.object) f i <;> rfl

/-- Decodability suffices to reach the direct computation. No premise
asserts that symbol resolution, section gathering or the program succeeds. -/
theorem raw (domain : Domain disk (argv strip paths))
    (reads : ∀ path ∈ paths, ∃ bytes f, disk.read path = some bytes ∧
      ObjectFile.read path bytes = .ok f) :
    ∃ s, ∃ fs : List ObjectFile,
      (job strip paths >>= System.opened).run disk = .ok (s,options,fs.map Input.object) ∧
      fs.map ObjectFile.path = paths ∧
      (job strip paths >>= System.program).run disk =
        (direct options fs []).map (labelInputs (fs.map Input.object)) ∧
      ∀ p, (job strip paths >>= System.program).run disk = .ok p →
        ∀ i : Nat, ∀ hi : i < paths.length, ∃ f : ObjectFile,
          p.link.source.files[i]? = some f ∧ f.path = paths[i] ∧
          disk.read paths[i] = some f.bytes ∧ DriverGnuDomain.regular f.bytes = true := by
  obtain ⟨⟨s,o,xs⟩,opened⟩ := (DriverDirectInputs.opens_iff domain).mpr reads
  cases configured domain opened
  obtain ⟨fs,rfl,pathsEq,_,_,_,rows⟩ := DriverDirectInputs.ordered domain opened {}
  have same := program domain opened
  refine ⟨s,fs,opened,pathsEq,same,?_⟩
  intro p success i hi
  rw [same,← choose plain] at success
  cases ok : Chosen.choose options (fs.map Input.object) [] with
  | error => rw [ok] at success; cases success
  | ok t =>
    rw [ok] at success
    cases success
    obtain ⟨f,atI,path,read,regular,_⟩ := rows i hi
    have lt : i < fs.length := by simpa [← pathsEq] using hi
    have slot := (slots plain ok).2.2.2 i lt
    rw [List.getElem?_map,List.getElem?_eq_getElem lt] at atI
    cases Input.object.inj (Option.some.inj atI)
    exact ⟨_,slot.trans (List.getElem?_eq_getElem lt),path,read,regular⟩

/-- For the input options of this family, stripping leaves the entire
object edit unchanged. The default read cannot be reached on the domain. -/
def readAt (disk : Files) (path : String) :=
  DriverDomainOpen.edit disk ⟨(state false []).job.finish,options⟩ path

theorem batch (domain : Domain disk (argv strip paths))
    (reads : ∀ path ∈ paths, ∃ bytes f, disk.read path = some bytes ∧
      ObjectFile.read path bytes = .ok f) :
    ∃ fs : List ObjectFile, paths.mapM (readAt disk) = .ok fs ∧
      (∃ s, (job strip paths >>= System.opened).run disk = .ok (s,options,fs.map Input.object)) ∧
      (job strip paths >>= System.program).run disk =
        (direct options fs []).map (labelInputs (fs.map Input.object)) := by
  obtain ⟨s,fs,opened,_,result,_⟩ := raw domain reads
  obtain ⟨files,ok,_⟩ := DriverDirectInputs.opening domain opened
  have names : (entries paths).map Prod.fst = paths := by simp [entries,Function.comp_def]
  have regular : ∀ path ∈ (entries paths).map Prod.fst, Direct disk path := by
    rw [names]
    exact DriverDomainOpen.directOfDomain domain
  have edits : DriverDomainOpen.edit disk ⟨(state strip paths).job.finish,options⟩ =
      readAt disk := by cases strip <;> rfl
  rw [files,DriverDomainOpen.openInputs _ regular,names,edits] at ok
  refine ⟨fs,?_,⟨s,opened⟩,result⟩
  cases run : paths.mapM (readAt disk) with
  | error => rw [run] at ok; cases ok
  | ok ys =>
    rw [run] at ok
    exact congrArg Except.ok ((List.map_inj_right (f := Input.object) fun _ _ =>
      Input.object.inj).mp (Except.ok.inj ok))

/-- Equality of Results includes duplicate-definition errors. -/
theorem parity (domain : Domain disk (argv strip paths))
    (reads : ∀ path ∈ paths, ∃ bytes f, disk.read path = some bytes ∧
      ObjectFile.read path bytes = .ok f) :
    (job true paths >>= System.program).run disk =
      (job false paths >>= System.program).run disk := by
  obtain ⟨_,a,_,left⟩ := batch (toggle domain true) reads
  obtain ⟨_,b,_,right⟩ := batch (toggle domain false) reads
  cases Except.ok.inj (a.symm.trans b)
  exact left.trans right.symm

#print axioms batch
#print axioms parity
#print axioms plain
#print axioms raw
end LinkReference.Equivalence.DriverDirectChoose
