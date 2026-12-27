import DriverDirectLibPair
import DriverStripParity

/-! Connect the raw ld.bfd operands to the file and library observations.
The argument proof applies with or without -s, even to repeated paths. -/
namespace LinkReference.Equivalence.DriverDirectLibPair
open CoreLink (Snapshot Disk Files)
open DriverGnuDomain DriverStripParity DriverDomainOpen
open SystemLink.Stages SystemLink.Meaning
open LinkReference.System (snap_ok)
open LinkEvaluate
reach objects from LinkReferenceSystem in LinkReference.System

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

variable {disk : Files} {paths : List String} {strip : Bool}

/-- The same first byte rules out scripts and both archive formats. -/
private theorem binary {b : ByteArray} (raw : regular b = true) :
    ScriptSource.scriptText b = none ∧ CoreLink.Archive.isRegular b = false ∧
    CoreLink.Archive.recognizes b = false ∧ SystemLink.isElf b = true := by
  simp only [regular,header,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at raw
  obtain ⟨size,_,_,elf,_⟩ := raw
  have room : 0 < b.size := by omega
  have first : b.data[0]? = some 127 := by
    have magic : Relr.Elf.number b 0 4 = 0x464c457f := eq_of_beq elf
    change Relr.Elf.bytes b 0 + 256 * Relr.value
      [Relr.Elf.bytes b 1,Relr.Elf.bytes b 2,Relr.Elf.bytes b 3] = _ at magic
    rw [Relr.Elf.bytes,dite_eq_left room] at magic
    rw [Array.getElem?_eq_getElem (show 0 < b.data.size from room)]
    apply congrArg some
    apply UInt8.toNat_inj.mp
    change (b.get 0 room).toNat = 127
    have := UInt8.toNat_lt (b.get 0 room)
    omega
  have prefixByte : (b.extract 0 8).data[0]? = some 127 := by
    rw [ByteArray.data_extract,Array.getElem?_extract,ite_eq_left (by change 0 < min 8 b.size - 0; omega)]
    exact first
  have no (a : ByteArray) (h : a.data[0]? = some 33) : (b.extract 0 8 == a) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    rw [e,h] at prefixByte
    contradiction
  have reg : CoreLink.Archive.isRegular b = false := no "!<arch>\n".toUTF8 (by decide +kernel)
  have thin : CoreLink.Archive.isThin b = false := no "!<thin>\n".toUTF8 (by decide +kernel)
  exact ⟨by simp [ScriptSource.scriptText,first],reg,by simp [CoreLink.Archive.recognizes,reg,thin],elf⟩

def entries (ps : List String) : List Entry := ps.map fun p => (p,flags)

private theorem added {x : String} (direct : Direct disk x) (s : ScriptSource.State)
    (root : s.chroot = "") :
    (s.add (.file x flags) false : Snapshot _).run disk =
      .ok {s with inputs := s.inputs ++ #[.file x flags]} := by
  have literal : x.startsWith "-l" = false := by
    have good := direct.1
    simp only [path,Bool.and_eq_true] at good
    have first := good.1.2
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨_,e⟩
    rw [← e] at first
    change false = true at first
    contradiction
  obtain ⟨b,read,_,raw⟩ := direct.read
  have text : (ScriptSource.libraryScript x : Snapshot _).run disk = .ok none :=
    snap_ok.mpr ⟨b,read,congrArg Except.ok (binary raw).1⟩
  have same : ScriptSource.below s.chroot x = x := by simp [ScriptSource.below,root]
  have resolved : (ScriptSource.resolve ScriptSource.scriptDepth s flags x : Snapshot _).run disk =
      .ok (s,[.file x flags]) := by
    rw [show ScriptSource.scriptDepth = 63+1 from rfl,ScriptSource.resolve,same]
    exact snap_ok.mpr ⟨none,text,rfl⟩
  have search : ScriptSource.searched x flags = flags := by rw [ScriptSource.searched,literal]; rfl
  unfold ScriptSource.State.add
  simp only [ScriptSource.State.expand,ScriptSource.inputPath,literal,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,search]
  apply snap_ok.mpr
  refine ⟨(s,[.file x flags]),?_,rfl⟩
  apply snap_ok.mpr
  exact ⟨x,rfl,resolved⟩

private theorem readInputs (direct : ∀ x ∈ paths, Direct disk x) (dirs : List String) :
    ∃ s, (ScriptSource.read .x86 dirs "" false (paths.map item) : Snapshot _).run disk =
      .ok (s,none) ∧ s.machine = none ∧ s.files = arguments (entries paths) := by
  unfold ScriptSource.read
  generalize start : ({dirs,sysroot := "",wanted := .x86,closed := false,chroot := ""} :
    ScriptSource.State) = init
  have root : init.chroot = "" := start ▸ rfl
  have machine : init.machine = none := start ▸ rfl
  rw [show arguments (entries paths) = init.files ++ arguments (entries paths) by rw [← start]; rfl]
  clear start
  induction paths generalizing init with
  | nil => exact ⟨init,rfl,machine,by simp [entries,arguments]⟩
  | cons x xs ih =>
    let t := {init with inputs := init.inputs ++ #[ScriptSource.Argument.file x flags]}
    obtain ⟨s,ok,m,files⟩ := ih (fun q h => direct q (List.mem_cons_of_mem _ h)) t root machine
    simp only [List.map_cons,List.forIn_cons]
    obtain ⟨a,loop,last⟩ := snap_ok.mp ok
    refine ⟨s,snap_ok.mpr ⟨a,snap_ok.mpr ⟨_,snap_ok.mpr
      ⟨t,added (direct _ List.mem_cons_self) init root,rfl⟩,loop⟩,last⟩,m,?_⟩
    rw [files]
    simp [t,ScriptSource.State.files,entries,arguments]

/-- Direct ELF operands have no script expansion and no search substitutions. -/
theorem sources (domain : Domain disk (argv strip paths)) :
    ∃ s, (job strip paths >>= fun j => j.read).run disk = .ok (s,none) ∧
      s.machine = none ∧ s.files = arguments (entries paths) := by
  rw [exactJob domain]
  obtain ⟨s,ok,m,files⟩ := readInputs (directOfDomain domain) (state strip paths).job.searchDirs
  refine ⟨{s with machine := none},?_,rfl,files⟩
  change ((state strip paths).job.read : Snapshot _).run disk = _
  unfold Command.Job.read
  apply snap_ok.mpr
  refine ⟨(s,none),ok,?_⟩
  simp only [m]
  cases strip <;> rfl

private theorem target {s : ScriptSource.State} (domain : Domain disk (argv strip paths))
    (machine : s.machine = none) (files : s.files = arguments (entries paths)) :
    (System.target s : Snapshot _).run disk = .ok .x86 := by
  cases paths with
  | nil =>
    unfold System.target
    rw [machine,files]
    rfl
  | cons x xs =>
    obtain ⟨b,read,_,raw⟩ := (directOfDomain domain _ List.mem_cons_self).read
    obtain ⟨_,reg,arch,elf⟩ := binary raw
    have objs : (objects x : Snapshot _).run disk = .ok [b] := by
      unfold objects
      apply snap_ok.mpr
      refine ⟨b,read,?_⟩
      simp only [reg,arch,elf,Bool.false_eq_true,ite_false,ite_true]
      rfl
    have head : ScriptSource.filesOf s.files =
        (x,flags) :: ScriptSource.filesOf (arguments (entries xs)) := by rw [files]; rfl
    unfold System.target
    simp only [machine,head,List.forIn_cons]
    apply snap_ok.mpr
    refine ⟨(some .x86,()),snap_ok.mpr ⟨.done (some .x86,()),snap_ok.mpr ⟨_,objs,?_⟩,rfl⟩,rfl⟩
    simp only [List.head?_cons,x86 raw]
    rfl

private theorem configured {src : ScriptSource.State} {o : SystemLink.Options}
    {inputs : List SystemLink.Input} (domain : Domain disk (argv strip paths))
    (opened : (System.opened (state strip paths).job : Snapshot _).run disk =
      .ok (src,o,inputs)) :
    src.files = arguments (entries paths) ∧ o.machine = .x86 ∧ o.lazy = false ∧
      o.static = true ∧ o.fixed = true := by
  obtain ⟨s,read,m,files⟩ := sources domain
  rw [exactJob domain] at read
  change ((state strip paths).job.read : Snapshot _).run disk = _ at read
  unfold System.opened at opened
  obtain ⟨⟨st,text⟩,first,ok⟩ := snap_ok.mp opened
  rw [read] at first
  cases first
  obtain ⟨mach,got,ok⟩ := snap_ok.mp ok
  rw [target domain m files] at got
  cases got
  obtain ⟨opts,setting,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  split at ok
  · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨opt,adjust,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  have facts : opts.machine = .x86 ∧ opts.lazy = false ∧ opts.static = true ∧ opts.fixed = true := by
    have projected : ((System.settings (System.yielding (state strip paths).job) .x86 none :
        Snapshot _).run disk).toOption.map (fun v => (v.machine,v.lazy,v.static,v.fixed)) =
        some (.x86,false,true,true) := by cases strip <;> rfl
    rw [setting] at projected
    exact Prod.mk.inj (Option.some.inj projected) |>.imp_right fun h =>
      (Prod.mk.inj h).imp_right Prod.mk.inj
  obtain ⟨pulled,pull,exported⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp adjust)
  unfold System.pulling at pull
  rw [show (state strip paths).job.loading.globs = [] from rfl] at pull
  cases pull
  unfold System.exporting at exported
  obtain ⟨_,_,exported⟩ := CoreLink.bind_ok.mp exported
  rw [show (state strip paths).job.finish.exports = none from rfl] at exported
  cases exported
  exact ⟨files,facts⟩

private theorem pathList (paths : List String) :
    ScriptSource.pathsOf (arguments (entries paths)) = paths := by
  induction paths with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

/-- Only raw membership and reference program success are required. The
input observations come from the two readers on the original snapshot. -/
theorem direct {p : Selection} (domain : Domain disk (argv strip paths))
    (run : (job strip paths >>= System.program).run disk = .ok p)
    (c : Chosen) (extra : List Section) :
    ∃ src o inputs, (System.opened (state strip paths).job : Snapshot _).run disk =
      .ok (src,o,inputs) ∧ src.files = arguments (entries paths) ∧
      o.machine = .x86 ∧ o.lazy = false ∧ o.static = true ∧ o.fixed = true ∧
      SystemLink.Resolved.shareds inputs = [] ∧ p.link.source.libraries = #[] ∧
      (report disk src c).files = Chosen.numbered paths ∧
      (report disk src c).libraries = [] ∧
      DriverNoLibChoice.LibraryRow (report disk src c) (p.grown extra) := by
  rw [exactJob domain] at run
  change (System.program (state strip paths).job : Snapshot _).run disk = _ at run
  have ok := run
  unfold System.program at ok
  obtain ⟨⟨src,o,inputs⟩,opened,_⟩ := snap_ok.mp ok
  obtain ⟨files,m,g,st,fix⟩ := configured domain opened
  have dom : Domain disk (argv strip ((entries paths).map Prod.fst)) := by
    simpa [entries,Function.comp_def] using domain
  obtain ⟨shared,libs,names,empty,row⟩ := selection dom files (j := (state strip paths).job)
    rfl rfl rfl opened m g run c extra
  refine ⟨src,o,inputs,opened,files,m,g,st,fix,shared,libs,?_,empty,row⟩
  rw [names,files]
  suffices ScriptSource.pathsOf (arguments (entries paths)) = paths by rw [this]
  exact pathList paths

#print axioms sources
#print axioms direct
end LinkReference.Equivalence.DriverDirectLibPair
