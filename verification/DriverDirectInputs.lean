import DriverDirectLibPairCommand

/-! Direct GNU inputs in the reference model. No claim about the production
parser or selector. The raw domain already tests ELF64 EM_X86_64 and ET_REL.
Object decoding can fail independently of those tests. -/
namespace LinkReference.Equivalence.DriverDirectInputs
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverStripParity DriverDomainOpen DriverDirectLibPair
open DriverNoLibraries DriverNoLibChoice
open SystemLink (Input ObjectFile Resolved SharedFile)
open SystemLink.Meaning SystemLink.Stages

set_option maxRecDepth 10000

variable {disk : Files} {paths : List String} {strip : Bool}
  {src : ScriptSource.State} {o : SystemLink.Options} {inputs : List Input}

private theorem names (paths : List String) : (entries paths).map Prod.fst = paths := by
  simp [entries,Function.comp_def]

/-- Even a malformed operand contributes no soname. This runs before
gathering, so applies on refusal and for any fallback name. -/
theorem probes (domain : Domain disk (argv strip paths)) :
    ∃ s, (job strip paths >>= fun j => j.read).run disk = .ok (s,none) ∧
      s.files = arguments (entries paths) ∧ s.files.filterMap (probe disk) = [] ∧
      ∀ path b, Supplied disk s.files path b →
        ∀ fallback lib, SharedFile.read path fallback b ≠ .ok lib := by
  obtain ⟨s,ok,_,files⟩ := sources domain
  have exclude : ∀ path b, Supplied disk s.files path b →
      ∀ fallback lib, SharedFile.read path fallback b ≠ .ok lib := by
    rintro path b ⟨⟨mode,mem⟩,read⟩
    rw [files] at mem
    simp [arguments,entries] at mem
    obtain ⟨_,hp,rfl,_⟩ := mem
    exact noSharedRead domain hp read
  refine ⟨s,ok,files,?_,exclude⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n hn
  obtain ⟨a,ha,h⟩ := List.mem_filterMap.mp hn
  have mem := ha
  rw [files,arguments] at mem
  obtain ⟨⟨path,mode⟩,_,rfl⟩ := List.mem_map.mp mem
  cases read : disk.read path with
  | none => simp [probe,read] at h
  | some b =>
    cases r : SharedFile.read path (SystemLink.named path) b with
    | error => simp [probe,read,r,Except.toOption] at h
    | ok lib => exact exclude path b ⟨⟨mode,ha⟩,read⟩ _ lib r

/-- The exact extra requirement for a full batch read is object decoding. -/
theorem batch_iff {xs : List Entry} {r : System.Reader}
    (domain : Domain disk (argv strip (xs.map Prod.fst))) (full : Full r) :
    (∃ ys, (System.openInputs r (arguments xs) : Snapshot _).run disk = .ok ys) ↔
    ∀ p ∈ xs.map Prod.fst, ∃ b f, disk.read p = some b ∧ ObjectFile.read p b = .ok f := by
  have direct := directOfDomain domain
  refine ⟨?_,accepts full direct⟩
  · rintro ⟨ys,ok⟩ p mem
    obtain ⟨⟨q,mode⟩,hq,rfl⟩ := List.mem_map.mp mem
    have reg := recover direct (List.isEmpty_iff.mp full.wrap) full.exports ok
    obtain ⟨_,_,b,f,eq,read,_,parsed⟩ := reg _ (List.mem_map_of_mem
      (f := fun x : Entry => ScriptSource.Argument.file x.1 x.2) hq)
    cases eq
    exact ⟨b,f,read,parsed⟩

private theorem placed (fs : List ObjectFile) :
    Input.placeAll 0 (fs.map Input.object) = (0,fs.map Input.object) := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,Input.placeAll,Input.place,Input.rows,List.append_nil,ih]

open LinkEvaluate
reach target pathList from DriverDirectLibPairCommand in LinkReference.Equivalence.DriverDirectLibPair

private theorem suffix (domain : Domain disk (argv strip paths)) :
    paths ≠ [] ∧ ∀ p ∈ (entries paths).map Prod.fst, Direct disk p := by
  rw [names]
  refine ⟨?_,directOfDomain domain⟩
  obtain ⟨b,ps,eq,ne,_⟩ := domain
  have same : paths = ps := by
    cases strip <;> cases b <;> simp [argv] at eq <;> exact eq
  exact same.symm ▸ ne

private theorem afterGather (j : Command.Job) (s : ScriptSource.State)
    (copy : System.copying j s = []) (pkg : j.finish.package = none)
    (globs : j.loading.globs = []) (exports : j.finish.exports = none)
    (plain : (o.versions.cpp || o.patterns.any (·.cpp)) = false)
    (fs : List ObjectFile) (ne : fs ≠ []) :
    let xs := fs.map Input.object
    go (do
      if xs.isEmpty then CoreLink.Disk.fail ("no input files\n" ++ Command.usage)
      let more ← System.behind j s o xs
      let more ← CoreLink.Disk.lift (System.copied (System.copying j s) o xs more)
      let all := (Input.placeAll 0 (xs ++ more)).2 ++ (j.finish.package.map (System.package o.machine)).toList
      return (s,← CoreLink.Disk.lift (do System.exporting j (← System.pulling j o all) all),all))
      disk = .ok (s,o,xs) := by
  have present : (fs.map Input.object).isEmpty = false := by simp [ne]
  have behind : go (System.behind j s o (fs.map Input.object)) disk = .ok [] := by
    rw [go_is,behind_objects]
  have adjust : (do System.exporting j (← System.pulling j o (fs.map Input.object)) (fs.map Input.object)) = .ok o := by
    have pull : System.pulling j o (fs.map Input.object) = .ok o := by
      unfold System.pulling
      rw [globs]
      rfl
    rw [pull]
    change System.exporting j o (fs.map Input.object) = .ok o
    unfold System.exporting System.spellings
    rw [plain,exports]
    rfl
  have copied : System.copied [] o (fs.map Input.object) [] = .ok [] := rfl
  simp only [present,Bool.false_eq_true,ite_false,go_bind,behind,ok_bind,go_lift,copy,
    copied,List.append_nil,placed,pkg,Option.map_none,Option.toList_none,adjust,go_pure]

/-- Exact factorization on the snapshot, including errors. The only fallible
step left after raw membership is the per-occurrence object edit. -/
theorem pipeline (domain : Domain disk (argv strip paths)) :
    let j := (state strip paths).job
    ∃ (s : ScriptSource.State) (o : SystemLink.Options), s.files = arguments (entries paths) ∧
      (System.gathered j s o : Snapshot _).run disk =
        (System.openInputs ⟨j.finish,o⟩ s.files : Snapshot _).run disk ∧
      (job strip paths >>= System.opened).run disk =
        ((System.openInputs ⟨j.finish,o⟩ s.files : Snapshot _).run disk).map
          (fun xs => (s,o,xs)) := by
  let j := (state strip paths).job
  obtain ⟨s,read,m,files⟩ := sources domain
  rw [exactJob domain] at read
  have first : go j.read disk = .ok (s,none) := by rw [go_is]; exact read
  have machine : go (System.target s) disk = .ok .x86 := by
    rw [go_is]; exact target domain m files
  have configured : ∃ o, go (System.settings (System.yielding j) .x86 none) disk = .ok o ∧
      o.lazy = false ∧ (o.versions.cpp || o.patterns.any (·.cpp)) = false := by
    generalize h : go (System.settings (System.yielding j) .x86 none) disk = result
    have test : result.toOption.map (fun v => (v.lazy,v.versions.cpp || v.patterns.any (·.cpp))) =
        some (false,false) := by rw [← h,go_is]; cases strip <;> rfl
    cases result with
    | error => cases test
    | ok o => exact ⟨o,rfl,Prod.mk.inj (Option.some.inj test)⟩
  obtain ⟨opts,setting,gnu,plain⟩ := configured
  obtain ⟨ne,direct⟩ := suffix domain
  have same : (System.gathered j s opts : Snapshot _).run disk =
      (System.openInputs ⟨j.finish,opts⟩ s.files : Snapshot _).run disk := by
    rw [gathered j s opts gnu rfl files direct,files,openInputs _ direct]
  refine ⟨s,opts,files,same,?_⟩
  rw [exactJob domain]
  change (System.opened j : Snapshot _).run disk = _
  rw [← go_is]
  unfold System.opened
  rw [go_bind,first,ok_bind]
  dsimp only
  rw [go_bind,machine,ok_bind,go_bind,setting,ok_bind,go_bind]
  have gather := same
  rw [← go_is] at gather
  rw [gather]
  cases batch : (System.openInputs ⟨j.finish,opts⟩ s.files : Snapshot _).run disk with
  | error => rfl
  | ok xs =>
    rw [files] at batch
    have reg := recover direct (r := ⟨j.finish,opts⟩) rfl rfl batch
    obtain ⟨fs,rfl,len⟩ := reg.objects batch
    have nonempty : fs ≠ [] := by
      intro nil
      simp [nil,arguments,entries] at len
      exact ne (List.length_eq_zero_iff.mp len.symm)
    exact afterGather j s (by cases strip <;> rfl) rfl rfl rfl plain fs nonempty

/-- No indirect search or copying changes the original batch. -/
theorem opening (domain : Domain disk (argv strip paths))
    (ok : (job strip paths >>= System.opened).run disk = .ok (src,o,inputs)) :
    let j := (state strip paths).job
    src.files = arguments (entries paths) ∧
    (System.openInputs ⟨j.finish,o⟩ src.files : Snapshot _).run disk = .ok inputs ∧
    (System.gathered j src o : Snapshot _).run disk = .ok inputs ∧
    Resolved.shareds inputs = [] ∧
    (System.behind j src o inputs : Snapshot _).run disk = .ok [] ∧
    System.copied (System.copying j src) o inputs [] = .ok [] := by
  obtain ⟨s,opts,files,same,eq⟩ := pipeline domain
  rw [eq] at ok
  cases batch : (System.openInputs ⟨(state strip paths).job.finish,opts⟩ s.files :
      Snapshot _).run disk with
  | error => rw [batch] at ok; cases ok
  | ok xs =>
    rw [batch] at ok
    cases ok
    refine ⟨files,batch,same.trans batch,?_,?_,by cases strip <;> rfl⟩
    all_goals
      rw [files] at batch
      have reg := recover (suffix domain).2 (r := ⟨(state strip paths).job.finish,_⟩) rfl rfl batch
      obtain ⟨fs,rfl,_⟩ := reg.objects batch
    · exact noShared fs
    · exact behind_objects ..

/-- No program success or symbol compatibility is required to open a
nonempty list. There is no additional ELF kind premise. -/
theorem opens_iff (domain : Domain disk (argv strip paths)) :
    (∃ result, (job strip paths >>= System.opened).run disk = .ok result) ↔
    ∀ p ∈ paths, ∃ b f, disk.read p = some b ∧ ObjectFile.read p b = .ok f := by
  obtain ⟨s,opts,files,_,eq⟩ := pipeline domain
  have dom : Domain disk (argv strip ((entries paths).map Prod.fst)) := by
    rw [names]; exact domain
  have full : Full ⟨(state strip paths).job.finish,opts⟩ := by constructor <;> rfl
  have batchEq := batch_iff dom full
  rw [names] at batchEq
  rw [eq,files,← batchEq]
  cases (System.openInputs ⟨(state strip paths).job.finish,opts⟩ (arguments (entries paths)) :
      Snapshot _).run disk with
  | error => constructor <;> rintro ⟨_,h⟩ <;> cases h
  | ok xs => exact ⟨fun _ => ⟨xs,rfl⟩,fun _ => ⟨_,rfl⟩⟩

/-- Relate the reported file identities to the bytes in the final opened
list, counting earlier occurrences of each path independently. -/
theorem ordered (domain : Domain disk (argv strip paths))
    (ok : (job strip paths >>= System.opened).run disk = .ok (src,o,inputs)) (c : Chosen) :
    ∃ fs : List ObjectFile, inputs = fs.map Input.object ∧ fs.map (·.path) = paths ∧
      (report disk src c).files = Chosen.numbered paths ∧
      (report disk src c).files.Nodup ∧ (report disk src c).libraries = [] ∧
      ∀ i : Nat, ∀ hi : i < paths.length, ∃ f : ObjectFile,
        inputs[i]? = some (.object f) ∧ f.path = paths[i] ∧
        disk.read paths[i] = some f.bytes ∧ regular f.bytes = true ∧
        (Relr.Elf.Format.of f.bytes).number f.bytes 16 2 = 1 ∧
        (report disk src c).files[i]? = some (paths[i],(paths.take i).count paths[i]) := by
  obtain ⟨files,batch,_⟩ := opening domain ok
  rw [files] at batch
  have direct := (suffix domain).2
  have full : Full ⟨(state strip paths).job.finish,o⟩ := by constructor <;> rfl
  obtain ⟨fs,eq,ps,_,atIndex⟩ := positions full direct batch
  have reg := recover direct (List.isEmpty_iff.mp full.wrap) full.exports batch
  have ids : (report disk src c).files = Chosen.numbered paths := by
    change Chosen.numbered (src.files.filterMap (objectPath disk)) = _
    rw [files,decoded reg,pathList]
  rw [names] at ps
  refine ⟨fs,eq,ps,ids,ids.symm ▸ Chosen.numbered_nodup paths,?_,?_⟩
  · change src.files.filterMap (probe disk) = []
    rw [files,unread reg]
  intro i hi
  obtain ⟨f,atI,path,read,raw,_⟩ := atIndex i (by simpa [entries] using hi)
  simp only [entries,List.getElem_map] at path read
  have kind : (Relr.Elf.Format.of f.bytes).number f.bytes 16 2 = 1 := by
    obtain ⟨b,obj,found,parsed⟩ := (opens_iff domain).mp ⟨_,ok⟩ _ (List.getElem_mem hi)
    cases Option.some.inj (read.symm.trans found)
    exact (relocatable parsed).2
  exact ⟨f,atI,path,read,raw,kind,by rw [ids,Chosen.numbered_get paths i hi]⟩

reach noneChosen from DriverNoLibChoice in DriverNoLibChoice
open CoreLink (bind_ok)

private theorem noOutside {p : Selection} {ns : List Nat}
    (machine : o.machine = .x86) (gnu : o.lazy = false) (empty : Resolved.shareds inputs = [])
    (ok : Chosen.choose o inputs ns = .ok p) : p.link.source.outside = [] := by
  unfold Chosen.choose at ok
  obtain ⟨⟨first,index⟩,settle,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨_,files,c,_,_,search,chosen,⟨libs,_,_,outside⟩,_⟩ := SystemLink.settleNames_exact settle
  simp [SystemLink.Searched,gnu,SystemLink.supplied,machine] at search
  subst files
  rw [noneChosen empty chosen] at libs
  simp [Resolved.around,Resolved.indirect,gnu,empty] at outside
  obtain ⟨_,_,kept⟩ := SystemLink.trim_exact trimmed
  change last.link.source.outside = []
  rcases kept.source with ⟨_,_,eq⟩ | ⟨kept,_⟩
  · rw [eq]
    simp [Resolved.release,libs,outside]
  · rw [(SystemLink.Trimmed.same kept).2.2.2.2.1,outside]

/-- Both the selected libraries and those counted only for symbol
resolution are absent. An arbitrary existing report passes its library
condition exactly when it has no entries. -/
theorem selectionRows {p : Selection} (domain : Domain disk (argv strip paths))
    (run : (job strip paths >>= System.program).run disk = .ok p)
    (c : Chosen) (extra : List Section) :
    p.link.source.libraries = #[] ∧ p.link.source.outside = [] ∧
      (LibraryRow c (p.grown extra) ↔ c.libraries = []) ∧
      ∃ src o inputs, (job strip paths >>= System.opened).run disk = .ok (src,o,inputs) ∧
        o.machine = .x86 ∧ o.static = true ∧ o.fixed = true ∧
        Resolved.shareds inputs = [] ∧ p.link.source.indirect inputs = [] ∧
        (report disk src c).files = Chosen.numbered paths ∧
        (report disk src c).libraries = [] ∧ LibraryRow (report disk src c) (p.grown extra) := by
  obtain ⟨s,o,xs,opened,_,machine,gnu,st,fix,empty,libs,files,loads,row⟩ :=
    direct domain run c extra
  rw [exactJob domain] at run
  change (System.program (state strip paths).job : Snapshot _).run disk = _ at run
  obtain ⟨_,machEq,lazyEq,choice⟩ := programChoice opened run
  refine ⟨libs,noOutside (machEq.trans machine) (lazyEq.trans gnu) empty choice,?_,s,o,xs,?_,machine,st,fix,empty,?_,
    files,loads,row⟩
  · rw [row_iff,exactLoads (p := p.grown extra) libs]
  · rw [exactJob domain]; exact opened
  · simp [Resolved.indirect,empty]

/-- At the claim boundary the job and program already follow from Asks.
No agreement with a production library list is assumed. -/
theorem asked {args : List String} {p : Selection} (domain : Domain disk args)
    (ask : AsksSystemFor inv disk args p) (c : Chosen) (extra : List Section) :
    p.link.source.libraries = #[] ∧ p.link.source.outside = [] ∧
      (LibraryRow c (p.grown extra) ↔ c.libraries = []) := by
  obtain ⟨strip,ps,rfl,rest⟩ := domain
  have d : Domain disk (argv strip ps) := ⟨strip,ps,rfl,rest⟩
  obtain ⟨hands,_,program,_⟩ := ask
  cases hands with
  | intro _ _ interpreted _ _ _ _ =>
    rw [parsed d] at interpreted
    cases Except.ok.inj interpreted
    obtain ⟨libs,outside,row,_⟩ := selectionRows (p := p) d
      (by rw [exactJob d]; exact program) c extra
    exact ⟨libs,outside,row⟩

#print axioms probes
#print axioms batch_iff
#print axioms pipeline
#print axioms opens_iff
#print axioms opening
#print axioms ordered
#print axioms selectionRows
#print axioms asked
end LinkReference.Equivalence.DriverDirectInputs
