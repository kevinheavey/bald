import DriverRawNoDyn

/-! The reference cannot depend on any additional file, including a DSO
in a default search directory. Compare errors as well as successes. -/
namespace LinkReference.Equivalence.DriverRawNoDyn
open DriverGnuDomain DriverStripParity DriverDomainOpen DriverDirectLibPair
open CoreLink (Files Snapshot)
open LinkReference.System (snap_ok)
open LinkEvaluate

reach added target from DriverDirectLibPairCommand in LinkReference.Equivalence.DriverDirectLibPair

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {d e : Files} {paths : List String} {strip : Bool}

/-- The same script state, including the directories and their order.
Each addition only appends a literal file argument. -/
private theorem readBoth (left : ∀ p ∈ paths, Direct d p) (right : ∀ p ∈ paths, Direct e p)
    (dirs : List String) :
    ∃ s, (ScriptSource.read .x86 dirs "" false (paths.map item) : Snapshot _).run d =
      .ok (s,none) ∧
      (ScriptSource.read .x86 dirs "" false (paths.map item) : Snapshot _).run e =
      .ok (s,none) ∧ s.machine = none := by
  unfold ScriptSource.read
  generalize start : ({dirs,sysroot := "",wanted := .x86,closed := false,chroot := ""} :
    ScriptSource.State) = init
  have root : init.chroot = "" := start ▸ rfl
  have machine : init.machine = none := start ▸ rfl
  clear start
  induction paths generalizing init with
  | nil => exact ⟨init,rfl,rfl,machine⟩
  | cons x xs ih =>
    let t := {init with inputs := init.inputs ++ #[ScriptSource.Argument.file x flags]}
    obtain ⟨s,l,r,m⟩ := ih (fun q h => left q (List.mem_cons_of_mem _ h))
      (fun q h => right q (List.mem_cons_of_mem _ h)) t root machine
    refine ⟨s,?_,?_,m⟩
    · simp only [List.map_cons,List.forIn_cons]
      obtain ⟨a,loop,last⟩ := snap_ok.mp l
      exact snap_ok.mpr ⟨a,snap_ok.mpr ⟨_,snap_ok.mpr
        ⟨t,added (left _ List.mem_cons_self) init root,rfl⟩,loop⟩,last⟩
    · simp only [List.map_cons,List.forIn_cons]
      obtain ⟨a,loop,last⟩ := snap_ok.mp r
      exact snap_ok.mpr ⟨a,snap_ok.mpr ⟨_,snap_ok.mpr
        ⟨t,added (right _ List.mem_cons_self) init root,rfl⟩,loop⟩,last⟩

private theorem edits (r : System.Reader) (same : ∀ p ∈ paths, d.read p = e.read p) :
    paths.mapM (edit d r) = paths.mapM (edit e r) := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    have head : edit d r p = edit e r p := by unfold edit; rw [same p List.mem_cons_self]
    rw [List.mapM_cons,List.mapM_cons,head,ih (fun q h => same q (List.mem_cons_of_mem _ h))]

private theorem stages (dom : Domain d (argv strip paths)) (other : Domain e (argv strip paths))
    (same : ∀ p ∈ paths, d.read p = e.read p) :
    let j := (state strip paths).job
    go (System.opened j) d = go (System.opened j) e := by
  let j := (state strip paths).job
  obtain ⟨s,l,r,m⟩ := readBoth (directOfDomain dom) (directOfDomain other) j.searchDirs
  have first (disk : Files)
      (read : (ScriptSource.read .x86 j.searchDirs "" false (paths.map item) : Snapshot _).run disk =
        .ok (s,none)) : go j.read disk = .ok ({s with machine := none},none) := by
    rw [go_is]
    unfold Command.Job.read
    apply snap_ok.mpr
    refine ⟨(s,none),read,?_⟩
    simp only [m]
    cases strip <;> rfl
  let src := {s with machine := none}
  have files : src.files = arguments (entries paths) := by
    obtain ⟨st,ok,_,files⟩ := sources dom
    rw [exactJob dom] at ok
    have eq := first d l
    rw [go_is] at eq
    change (j.read : Snapshot _).run d = _ at ok
    rw [eq] at ok
    cases ok
    exact files
  have mach (disk : Files) (h : Domain disk (argv strip paths)) :
      go (System.target src) disk = .ok .x86 := by
    rw [go_is]
    exact target h rfl files
  have config : ∃ o, (System.settings (System.yielding j) .x86 none : Snapshot _) = pure o ∧
      o.lazy = false ∧ o.alone = true := by
    cases strip <;> exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨o,setting,gnu,alone⟩ := config
  have gather : go (System.gathered j src o) d = go (System.gathered j src o) e := by
    have names : (entries paths).map Prod.fst = paths := by simp [entries,Function.comp_def]
    rw [go_is,go_is,gathered j src o gnu rfl files (disk := d) (names.symm ▸ directOfDomain dom),
      gathered j src o gnu rfl files (disk := e) (names.symm ▸ directOfDomain other),
      names,edits _ same]
  have behind (ys : List SystemLink.Input) :
      (System.behind j src o ys : Snapshot _) = pure [] := by
    have copy : System.copying j src = [] := by cases strip <;> rfl
    simp [System.behind,alone,copy]
  change go (System.opened j) d = go (System.opened j) e
  unfold System.opened
  rw [go_bind _ _ d,go_bind _ _ e,first d l,first e r,ok_bind,ok_bind]
  dsimp only
  rw [← show src = {s with machine := none} from rfl]
  simp only [go_bind,mach d dom,mach e other,ok_bind,setting,go_pure,gather,behind]
  congr 1
  funext ys
  split
  · rw [go_is,go_is]; rfl
  · simp only [go_bind,go_lift,go_pure]

/-- Only reads of the operands must agree. The second snapshot can
change every other read and every other known-file bit. -/
theorem stable (dom : Domain d (argv strip paths))
    (same : ∀ p ∈ paths, e.known p = true ∧ d.read p = e.read p) :
    Domain e (argv strip paths) ∧
    (job strip paths >>= System.opened).run d = (job strip paths >>= System.opened).run e ∧
    (job strip paths >>= System.program).run d = (job strip paths >>= System.program).run e := by
  have other : Domain e (argv strip paths) := by
    obtain ⟨b,ps,eq,ne,len,direct⟩ := dom
    have names : paths = ps := by cases strip <;> cases b <;> simp [argv] at eq <;> exact eq
    subst ps
    refine ⟨strip,paths,rfl,ne,len,?_⟩
    intro p hp
    obtain ⟨path,plain,_,bytes,read,raw⟩ := direct p hp
    exact ⟨path,plain,(same p hp).1,bytes,(same p hp).2.symm.trans read,raw⟩
  have eq := stages dom other (fun p hp => (same p hp).2)
  dsimp only at eq
  refine ⟨other,?_,?_⟩
  · rw [exactJob dom]
    rw [go_is,go_is] at eq
    exact eq
  · rw [exactJob dom]
    change (System.program (state strip paths).job : Snapshot _).run d =
      (System.program (state strip paths).job : Snapshot _).run e
    rw [← go_is,← go_is]
    unfold System.program
    simp only [go_bind,go_lift,eq]

#print axioms stable
end LinkReference.Equivalence.DriverRawNoDyn
