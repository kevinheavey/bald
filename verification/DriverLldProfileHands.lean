import LinkEvaluate
import DriverLldProfile
import LinkReferenceSystemEquivalence

/-! A fixed-address command with a specified machine and any list of direct
object paths. No successful parse, system routing or link result is assumed. -/
namespace LinkReference.DriverLldProfile
open CoreLink (Snapshot Files Disk)
open Command LinkReference.Equivalence
open LinkReference.System (snap_ok)

def args (paths : List String) :=
  "-static" :: "-m" :: "elf_x86_64" :: "-o" :: "out" :: paths

structure Regular (disk : Files) (path : String) : Prop where
  word : path.startsWith "-" = false
  literal : path.startsWith "@" = false
  known : disk.known path = true
  object : ∃ b, disk.read path = some b ∧ ScriptSource.scriptText b = none ∧
    SystemLink.isElf b = true ∧ (Relr.Elf.Format.of b).number b 16 2 = 1

variable {disk : Files} {paths raw : List String} {exe : String} {p : Invocation.Profile}

private def initial : State :=
  (defaults.options fun o => {o with flavor := some .lld, archiveMode := .lazy}).loading
    ({· with strictVersions := true})

private def state (items : List ScriptSource.Item) : State :=
  {initial with
    flags.static := true, leading := true, job.inputs := items,
    job.machine := some 62, job.output := "out", job.given := ["--static","--m","--output"]}

def item (path : String) : ScriptSource.Item := .input (.file path {static := true})

def job (paths : List String) : Job := (state (paths.map item)).job

private theorem parsed (reg : ∀ x ∈ paths, Regular disk x) (items : List ScriptSource.Item) :
    parse (state items) paths = .ok (state (items ++ paths.map item)) := by
  induction paths generalizing items with
  | nil => rw [parse,List.map_nil,List.append_nil]; rfl
  | cons x xs ih =>
    have d := (reg x (by simp)).word
    have double : x.startsWith "--" = false := by
      simp only [String.startsWith_string_eq_false_iff] at d ⊢
      exact fun h => d (.trans (by decide) h)
    have no : longName x = none := by simp [longName,d,double]
    rw [parse]
    · simp only [no,d,Bool.not_false,Bool.true_or,↓reduceIte]
      have step := ih (fun q h => reg q (by simp [h])) (items ++ [item x])
      rw [List.append_assoc,List.singleton_append] at step
      exact step
    · rintro rfl
      exact absurd d (by decide +kernel)

private theorem plain (reg : ∀ x ∈ paths, Regular disk x) :
    ∀ w ∈ args paths, w.startsWith "@" = false := by
  intro w hw
  simp only [args,List.mem_cons] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | h
  all_goals first | exact (reg _ h).literal | decide +kernel

private theorem plugged (reg : ∀ x ∈ paths, Regular disk x) : plugins (args paths) := by
  intro w hw option
  simp only [args,List.mem_cons] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | h
  all_goals first | exact absurd option (by decide +kernel) | skip
  have d := (reg w h).word
  simp only [String.startsWith_string_eq_false_iff] at d
  simp only [String.startsWith_string_iff] at option
  exact False.elim (d (option.elim (fun a => .trans (by decide) a) (fun a => .trans (by decide) a)))

private theorem fixedArgs : (fun paths => parse initial (args paths)) = parse (state []) := by
  kernel_rfl

set_option maxRecDepth 8192 in
private theorem interpret (h : Launch exe raw p (args paths)) (reg : ∀ x ∈ paths, Regular disk x) :
    ((Invocation.driver exe).interpret raw : Snapshot _).run disk =
      .ok (state (paths.map item)) := by
  have fixed : parse initial (args paths) = parse (state []) paths := congrFun fixedArgs paths
  unfold Invocation.interpret
  rw [h.select]
  have ok : parse initial (args paths) = .ok (state (paths.map item)) :=
    fixed.trans (parsed reg [])
  apply snap_ok.mpr
  refine ⟨(p,args paths),rfl,?_⟩
  apply snap_ok.mpr
  refine ⟨args paths,?_,?_⟩
  · rw [literal _ (plain reg)]; rfl
  · simp only [h.lldMode,↓reduceIte]
    unfold initial at ok
    rw [ok]
    rfl

private theorem added {x : String} (reg : Regular disk x) (s : ScriptSource.State)
    (root : s.chroot = "") :
    ∃ t, (s.add (.file x {static := true}) false : Snapshot _).run disk = .ok t ∧
      t.chroot = "" ∧ t.machine = s.machine := by
  have direct : x.startsWith "-l" = false := by
    have d := reg.word
    simp only [String.startsWith_string_eq_false_iff] at d ⊢
    exact fun pre => d (.trans (by decide) pre)
  obtain ⟨b,found,plain,_⟩ := reg.object
  have read : (Disk.read x : Snapshot _).run disk = .ok b := by
    change (if disk.known x then match disk.read x with
      | some v => .ok v | none => .error _ else .error _ : CoreLink.Result ByteArray) = _
    rw [reg.known,found]
    rfl
  have text : (ScriptSource.libraryScript x : Snapshot _).run disk = .ok none :=
    snap_ok.mpr ⟨b,read,congrArg Except.ok plain⟩
  have same : ScriptSource.below s.chroot x = x := by simp [ScriptSource.below,root]
  have resolved (flags : ScriptSource.Flags) :
      (ScriptSource.resolve ScriptSource.scriptDepth s flags x : Snapshot _).run disk =
        .ok (s,[.file x flags]) := by
    rw [show ScriptSource.scriptDepth = 63+1 from rfl,ScriptSource.resolve,same]
    exact snap_ok.mpr ⟨none,text,rfl⟩
  unfold ScriptSource.State.add
  simp only [ScriptSource.State.expand,ScriptSource.inputPath,direct,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨_,snap_ok.mpr ⟨_,snap_ok.mpr ⟨x,rfl,resolved _⟩,rfl⟩,root,rfl⟩

private theorem inputs (reg : ∀ x ∈ paths, Regular disk x) (dirs : List String) :
    ∃ s, (ScriptSource.read .x86 dirs "" false (paths.map item) : Snapshot _).run disk =
      .ok (s,none) ∧ s.machine = none := by
  unfold ScriptSource.read
  generalize start : ({dirs,sysroot := "",wanted := .x86,closed := false,chroot := ""} :
    ScriptSource.State) = init
  have root : init.chroot = "" := start ▸ rfl
  have machine : init.machine = none := start ▸ rfl
  clear start
  induction paths generalizing init with
  | nil => exact ⟨init,rfl,machine⟩
  | cons x xs ih =>
    obtain ⟨t,step,r,m⟩ := added (reg x (by simp)) init root
    obtain ⟨s,ok,h⟩ := ih (fun q hq => reg q (by simp [hq])) t r (m.trans machine)
    simp only [List.map_cons,List.forIn_cons]
    obtain ⟨a,loop,last⟩ := snap_ok.mp ok
    exact ⟨s,snap_ok.mpr ⟨a,snap_ok.mpr ⟨_,snap_ok.mpr ⟨t,step,rfl⟩,loop⟩,last⟩,h⟩

private theorem routed (reg : ∀ x ∈ paths, Regular disk x) :
    (System.takes (job paths) : Snapshot _).run disk = .ok true := by
  obtain ⟨s,read,machine⟩ := inputs reg (job paths).searchDirs
  have src : ((job paths).read : Snapshot _).run disk =
      .ok ({s with machine := some 62},none) := by
    unfold Job.read
    apply snap_ok.mpr
    refine ⟨(s,none),read,?_⟩
    simp only [machine]
    rfl
  unfold System.takes
  split
  · exact snap_ok.mpr ⟨_,src,snap_ok.mpr ⟨_,rfl,rfl⟩⟩
  · rename_i no
    exact absurd rfl no

/-- A single job for the three ways of asking for LLD semantics. -/
theorem Launch.hands (h : Launch exe raw p (args paths)) (reg : ∀ x ∈ paths, Regular disk x) :
    HandsFor (.driver exe) disk raw (job paths) := by
  refine .intro (h.words (plain reg) disk) (plugged reg) (interpret h reg) ?_ rfl ?_ (.inr (routed reg))
  · intro o mem
    change o ∈ ["--static","--m","--output"] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide +kernel
  · rw [Invocation.matches_iff]
    unfold Invocation.agrees
    rw [h.select]
    simp only [Except.toOption,Option.any,h.lldMode]
    rfl

theorem bridge (h : Launch exe raw p (args paths)) (reg : ∀ x ∈ paths, Regular disk x) :
    (Invocation.driver exe).select raw = .ok (p,args paths) ∧ p.lld = true ∧
    ((Invocation.driver exe).expand raw : Snapshot _).run disk = .ok (args paths) ∧
    HandsFor (.driver exe) disk raw (job paths) ∧
    (job paths).options.flavor = some .lld ∧ (job paths).options.archiveMode = .lazy ∧
    (job paths).loading.strictVersions = true ∧ (job paths).inputs = paths.map item :=
  ⟨h.select,h.lldMode,h.words (plain reg) disk,h.hands reg,rfl,rfl,rfl,rfl⟩

/-- A failed selector cannot be rescued by response expansion or parsing. -/
theorem refused {err : String} (bad : (Invocation.driver exe).select raw = .error err)
    (disk : Files) (j : Job) : ¬ HandsFor (.driver exe) disk raw j := by
  rintro ⟨expanded,_,_,_,_,_,_⟩
  unfold Invocation.expand at expanded
  rw [bad] at expanded
  cases expanded

theorem bfd_excluded {rest : List String}
    (sel : (Invocation.driver exe).select raw = .ok (⟨.bfd,false⟩,rest))
    (disk : Files) (paths : List String) :
    ¬ HandsFor (.driver exe) disk raw (job paths) := by
  intro h
  generalize eq : job paths = j at h
  cases h with
  | intro _ _ _ _ _ agreed _ =>
    rw [← eq,Invocation.matches_iff] at agreed
    unfold Invocation.agrees at agreed
    rw [sel] at agreed
    contradiction

end LinkReference.DriverLldProfile
