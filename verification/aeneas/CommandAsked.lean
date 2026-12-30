import CommandClaim
import ArgumentStage
import LinkReferenceSystemOrigin

/-! Stream 90: the options that Bald's parser keeps say what the Lean linker makes of the same command, for every kind of x86-64 output. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Command bald_args CommandWords CommandInputs CommandOptions
open CoreLink (Files Snapshot Disk)
open SystemLink.Stages (Settings)
namespace CommandAsked
variable {σ : Type} [Foreign σ]

/-! ## What Bald keeps -/

def isShared : bald_args_output_mode.State → Bool
  | .Gnu .Shared => true
  | _ => false

/-- An undefined name can be an error: no option turns that into a warning, unless warnings are errors, too. With -w, such errors do not count. -/
def strict (b : Bald σ) : Bool :=
  !b.common.args.no_warnings && (!warned b.link.unresolved_diagnostics.severity || b.common.args.fatal_warnings)

/-- An option or a list names what stays open to other modules. -/
def lists (b : Bald σ) : Bool := !((b.dynamic.exports.val.flatMap exported).isEmpty && (b.dynamic.exports.val.flatMap listing).isEmpty)

/-- What the state of Bald's parser asks for. -/
def asked (b : Bald σ) : Settings where
  kind := match b.common.mode with
    | .Gnu .Shared => .shared
    | .Gnu (.Pie _) => .pie
    | _ => .exec
  loader := if b.layout.args.dynamic_linker_given then some b.layout.args.dynamic_linker else none
  soname := b.common.args.soname.map CoreLink.named
  entry := match b.common.args.entry with
    | .CommandLine x => some (CoreLink.named x)
    | _ => none
  init := CoreLink.named (b.common.args.init.getD "_init")
  fini := CoreLink.named (b.link.args.fini.getD "_fini")
  undefined := b.dynamic.args.undefined.val.map fun v => CoreLink.ofLetters (v.val.map (·.val))
  required := b.dynamic.args.require_defined.val.map CoreLink.named
  paths := b.common.args.rpath.val
  newTags := !b.dynamic.args.legacy_rpath
  now := b.link.z.now
  relro := b.link.z.relro
  packed := relative b.link.z.packing_format || b.link.z.pack_relative_relocs
  gnuHash := style b.layout.args.hash_style != .sysv
  sysvHash := style b.layout.args.hash_style != .gnu
  frameHeader := b.layout.args.eh_frame_hdr
  buildId := (identity b.layout.build_id).map (·.size)
  gc := b.layout.args.gc_sections
  exportDynamic := b.link.args.export_dynamic
  keepExported := b.link.args.gc_keep_exported
  binding := if b.dynamic.args.dynamic_list_symbolic then .all else match b.dynamic.args.bsymbolic with
    | .Off => .none
    | .All => .all
    | .Functions => if lists b then .all else .functions
    | .NonWeak => .nonWeak
    | .NonWeakFunctions => if lists b then .nonWeak else .nonWeakFunctions
  exportData := b.dynamic.args.dynamic_data
  strictVersions := b.dynamic.args.no_undefined_version
  checksObjects := strict b && match b.link.z.unresolved.objects with
    | .Inherit => !shared b.common.mode
    | .Ignore => false
    | _ => true
  checksLibraries := strict b && match b.link.z.unresolved.libraries with
    | .Inherit => !shared b.common.mode
    | .Ignore => false
    | .Report => true
  stackCode := b.link.z.execstack
  page := (b.link.z.max_page_size.map UScalar.val).getD 4096
  flags1 := b.link.z.flags.dt_flags_1.val
  origin := b.link.z.flags.dt_flags.val == 1
  tags := b.dynamic.args.audit.val.map (0x6ffffefc,·) ++ b.dynamic.args.depaudit.val.map (0x6ffffefb,·) ++
    b.dynamic.args.filter.val.map (0x7fffffff,·) ++ b.dynamic.args.auxiliary.val.map (0x7ffffffd,·)
  stack := (b.link.z.flags.stack_size.map UScalar.val).getD 0
  ibt := b.link.z.flags.cet.ibt
  shstk := b.link.z.flags.cet.shstk
  base := b.common.args.image_base.map UScalar.val
  copies := !b.link.z.flags.no_copy_reloc
  weakNull := b.link.z.flags.symbols.dynamic_undefined_weak == some false
  retpoline := b.link.z.flags.cet.retpoline_plt
  multiple := b.common.args.no_warnings || match b.link.z.multiple_definitions with
    | .Allow => true
    | _ => false
  unique := b.link.args.gnu_unique
  lone := b.link.z.flags.gnu_flags_1.val % 2 == 1
  values := (b.dynamic.exports.val.flatMap defining).map fun d => (CoreLink.named d.1,(d.2 : Int))
  ignored := b.link.args.ignore_unresolved.val.map CoreLink.named
  wraps := b.dynamic.args.wrap.val
  excluded := b.dynamic.args.exclude_libs.val
  order := sorted b.layout.args.section_order

/-! ## Lists -/

theorem alike_of {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (h : ∀ x, x ∈ xs ↔ x ∈ ys) : Settings.alike xs ys = true := by
  unfold Settings.alike
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  exact ⟨fun x m => List.contains_iff_mem.mpr ((h x).mp m),fun x m => List.contains_iff_mem.mpr ((h x).mpr m)⟩

theorem alike_refl {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : Settings.alike xs xs = true := alike_of fun _ => Iff.rfl

/-- One tag for all names of a kind. -/
def single (n : Nat) (names : List String) : List (Nat × String) := if names = [] then [] else [(n,System.together names)]

theorem auditors_eq (xs : List (Nat × String)) : System.auditors xs = xs.filter (fun t => !(t.1 == 0x6ffffefc || t.1 == 0x6ffffefb)) ++
    single 0x6ffffefc ((xs.filter (·.1 == 0x6ffffefc)).map (·.2)) ++ single 0x6ffffefb ((xs.filter (·.1 == 0x6ffffefb)).map (·.2)) := by
  unfold System.auditors
  dsimp only
  cases xs.filter (·.1 == 0x6ffffefc) <;> cases xs.filter (·.1 == 0x6ffffefb) <;> rfl

/-- Which tags the reference writes depends only on the names of each kind. -/
theorem auditors_same {xs ys : List (Nat × String)} (h : ∀ n, (xs.filter (·.1 == n)).map (·.2) = (ys.filter (·.1 == n)).map (·.2)) :
    ∀ t, t ∈ System.auditors xs ↔ t ∈ System.auditors ys := by
  have member (zs : List (Nat × String)) (t : Nat × String) : t ∈ zs ↔ t.2 ∈ (zs.filter (·.1 == t.1)).map (·.2) := by
    constructor
    · intro m; exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩
    · intro m
      obtain ⟨u,m,e⟩ := List.mem_map.mp m
      obtain ⟨m,k⟩ := List.mem_filter.mp m
      have : u = t := Prod.ext (by simpa using k) e
      exact this ▸ m
  intro t
  rw [auditors_eq,auditors_eq,h,h]
  simp only [List.mem_append,List.mem_filter]
  rw [member xs t,member ys t,h t.1]

/-! ## What the reference makes of the job -/

/-- A check that did not stop the reference. -/
theorem passed {α : Type} {files : Files} {c : Prop} [Decidable c] {e : String} {f : Unit → Snapshot α} {x : Snapshot α} {y : α}
    (h : (if c then (Disk.fail e : Snapshot Unit) >>= f else x).run files = .ok y) : x.run files = .ok y := by
  split at h
  · cases h
  · exact h

/-- The options that `settings` returns for a job without a placement script, apart from what the version script and the lists say. -/
theorem settings_made {files : Files} {j : Job} {m : SystemLink.Machine} {o : SystemLink.Options} (gnu : j.options.flavor = some .gnu)
    (starts : j.loading.starts = []) (demand : j.loading.magic = .demand)
    (ok : (System.settings j m none : Snapshot _).run files = .ok o) :
    ∃ versions patterns, o = {
      machine := m
      output := j.output
      fixed := j.fixed
      lazy := false
      kind := match j.kind with
        | .executable | .dynamic => .exec
        | .pie | .staticPie => .pie
        | .shared => .shared
      interp := match j.kind with
        | .dynamic => j.loading.interpreter
        | .pie => j.loading.interpreter.or (some SystemLink.nominalLoader)
        | _ => none
      soname := j.loading.soname.map CoreLink.named
      entry := if j.explicitEntry then some (CoreLink.ofLetters j.options.start.bytes) else none
      needsEntry := j.explicitEntry
      init := CoreLink.named j.loading.init, fini := CoreLink.named j.loading.fini
      undefined := (j.options.forced ++ []).map fun (s : LinkObjects.SymbolName) => CoreLink.ofLetters s.bytes
      runpaths := (if j.loading.rpaths.isEmpty then [] else [System.together j.loading.rpaths]).map CoreLink.named
      newTags := j.loading.output.newDtags
      now := j.loading.now
      relro := j.loading.output.relro
      magic := .demand
      order := j.loading.order
      protect := j.given.contains "-z relro"
      relr := j.loading.output.packRelative || j.packRelative == some true
      gnuHash := j.loading.output.hashStyle != .sysv
      sysvHash := j.loading.output.hashStyle != .gnu
      frameHeader := j.frameHeader
      buildId := j.finish.buildId.map (·.size)
      gc := j.gc
      erratum := j.loading.erratum843419
      exportDynamic := j.loading.exportDynamic
      keepExported := j.loading.keepExported
      symbolic := if j.loading.listed || j.loading.lists.any (·.2) then .all else match j.loading.binding with
        | .ordinary => .none
        | .functions =>
          if !(j.loading.exports.isEmpty && j.loading.lists.isEmpty) then (if j.loading.strongOnly then .nonWeak else .all)
          else if j.loading.strongOnly then .nonWeakFunctions else .functions
        | .all => if j.loading.strongOnly then .nonWeak else .all
      defs := j.loading.noUndefined && !(j.loading.missing.ignore || j.loading.missing.report)
      versions, patterns
      exportData := j.loading.exportData
      versionsDefined := j.loading.strictVersions
      loose := if j.loading.missing.report then some true else j.loading.openLibraries
      execStack := j.loading.executableStack
      pageSize := if j.given.contains "-z max-page-size" then j.loading.pageSize else m.pageSize
      flags1 := marked j.loading
      origin := j.loading.output.loader.origin
      tags := (System.auditors j.loading.tags).map fun (n,s) => (n,CoreLink.named s)
      stack := j.loading.stack, forced := j.loading.properties, base := j.loading.base, starts := []
      copies := j.loading.copies, weakNull := j.loading.weakNull, retpoline := j.loading.retpoline, multiple := j.loading.multiple, unique := j.loading.unique, lone := j.loading.lone
      definitions := j.loading.definitions.map fun d => ⟨CoreLink.named d.name,
        d.target.map fun t => SystemLink.Finish.wrapped j.finish false (CoreLink.named t),d.value⟩
      required := j.loading.required.map CoreLink.named
      tolerant := j.kind != .shared && (j.loading.missing.ignore || j.loading.missing.report)
      report := j.loading.missing.report && !j.loading.missing.ignore && !j.loading.missing.quiet && (j.kind != .shared || j.loading.noUndefined)
      ignored := if j.kind == .shared && !j.loading.noUndefined then [] else j.loading.missing.names.map CoreLink.named
      script := none
      orphans := match j.options.orphanPolicy with
        | none | some .place => .place
        | some .warn => .warn
        | some .error => .refuse
        | some .discard => .discard} := by
  have flavor : (j.options.flavor == some LinkObjects.Flavor.lld) = false := by rw [gnu]; rfl
  have other : (j.options.flavor != some LinkObjects.Flavor.lld) = true := by rw [gnu]; rfl
  unfold System.settings at ok
  simp only [starts,demand,flavor,other,Option.none_or,List.isEmpty_nil,beq_self_eq_true,Bool.true_and,Bool.true_or,Bool.false_eq_true,
    ↓reduceIte,Option.isSome_none,Option.isNone_none] at ok
  obtain ⟨_,none_,ok⟩ := System.snap_ok.mp ok
  cases none_
  have ok := passed (passed (passed (passed (passed (passed (passed ok))))))
  obtain ⟨⟨versions,patterns⟩,_,ok⟩ := System.snap_ok.mp ok
  have ok := passed (passed ok)
  cases ok
  refine ⟨if j.given.contains "--default-symver" then
      System.defaulted versions (SystemLink.named (j.loading.soname.getD (((j.output.splitOn "/").getLast?).getD "")))
    else versions,patterns,?_⟩
  simp only [marked,Bool.and_true,Option.bind_none,Option.map_none,Option.elim_none]
  rfl

/-- Without -T, no script says where sections go. -/
theorem read_none {files : Files} {js : List ScriptSource.Item} (inputs : ∀ j ∈ js, ∃ a, j = .input a) {wanted : SystemLink.Machine}
    {dirs : List String} {root : String} {closed : Bool} {chroot : String} {t : ScriptSource.State} {script : Option String}
    (h : (ScriptSource.read wanted dirs root closed js chroot : Snapshot _).run files = .ok (t,script)) : script = none := by
  unfold ScriptSource.read at h
  obtain ⟨⟨s,src⟩,loop,last⟩ := System.snap_ok.mp h
  cases last
  clear h
  have : src = #[] := by
    generalize ({dirs,sysroot := root,wanted,closed,chroot} : ScriptSource.State) = start at loop
    obtain ⟨acc,empty⟩ : ∃ acc : _root_.Array String, acc = #[] := ⟨_,rfl⟩
    rw [← empty] at loop ⊢
    induction js generalizing start acc with
    | nil => cases loop; rfl
    | cons j js ih =>
      obtain ⟨a,rfl⟩ := inputs j (by simp)
      rw [List.forIn_cons] at loop
      obtain ⟨x,one,more⟩ := System.snap_ok.mp loop
      obtain ⟨m,_,made⟩ := System.snap_ok.mp one
      cases made
      exact ih (fun j m => inputs j (by simp [m])) _ _ more empty
  subst this
  rfl

/-- What the inputs add to the options. -/
theorem informed_made {j : Job} {o own : SystemLink.Options} {inputs : List SystemLink.Input} (ok : System.informed j o inputs = .ok own) :
    ∃ asks more, own = {o with execStack := asks, inputs := more} ∧ (j.stacked = true → asks = o.execStack) := by
  unfold System.informed at ok
  dsimp only at ok
  split at ok <;> rename_i c <;> (obtain ⟨asks,made,same⟩ := CoreLink.bind_ok.mp ok; cases same; refine ⟨_,_,rfl,fun yes => ?_⟩)
  · simp [yes] at c
  · cases made; exact Bool.or_false _

/-- One successful reading of a job. -/
theorem opened_made {files : Files} {j : Job} {src : ScriptSource.State} {o : SystemLink.Options} {inputs : List SystemLink.Input}
    (named : ∀ i ∈ j.inputs, ∃ a, i = .input a) (exports : j.finish.exports = none) (globs : j.loading.globs = [])
    (calm : j.loading.missing.force = false) (ok : (System.opened j : Snapshot _).run files = .ok (src,o,inputs)) :
    ∃ m, (System.settings j m none : Snapshot _).run files = .ok o := by
  unfold System.opened at ok
  obtain ⟨⟨src',text⟩,read,ok⟩ := System.snap_ok.mp ok
  obtain ⟨m,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨o',made,ok⟩ := System.snap_ok.mp ok
  have yields : System.yielding j = j := by simp [System.yielding,Job.forced,calm]
  rw [yields] at made
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  have ok := passed ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨last,same,ok⟩ := System.snap_ok.mp ok
  -- Only two options, which are not covered, change the options after this, and one before.
  have same := System.lift_ok.mp same
  unfold System.pulling System.exporting at same
  rw [globs] at same
  simp only [exports] at same
  obtain ⟨_,pulled,same⟩ := CoreLink.bind_ok.mp same
  cases pulled
  obtain ⟨_,_,same⟩ := CoreLink.bind_ok.mp same
  cases same
  cases ok
  unfold Job.read at read
  obtain ⟨⟨s,text'⟩,first,rest⟩ := System.snap_ok.mp read
  cases read_none named first
  have : text = none := by
    dsimp only at rest
    split at rest
    · split at rest
      · cases rest; rfl
      · cases rest
    · cases rest; rfl
  subst this
  exact ⟨m,made⟩

section same
variable {t : State} {b : Bald σ}

/-- The kinds of output, before and after the last step. -/
theorem kinds (h : Carries t b) :
    (isShared b.common.mode = true ∧ (asked b).kind = .shared ∧ t.job.kind = .shared ∧ CommandPlain.settled t = .shared) ∨
    (isShared b.common.mode = false ∧ (asked b).kind = .pie ∧ t.job.kind = .pie ∧
      (CommandPlain.settled t = .pie ∧ t.dynamicLinker = true ∨ CommandPlain.settled t = .staticPie)) ∨
    (isShared b.common.mode = false ∧ (asked b).kind = .exec ∧ t.job.kind = .executable ∧
      (CommandPlain.settled t = .executable ∨ CommandPlain.settled t = .dynamic ∧ t.dynamicLinker = true)) := by
  obtain ⟨g,mode,k⟩ := h.kind
  have part : t.job.finish.relocatable = partly b.common.mode := by rw [h.finish]; rfl
  unfold CommandPlain.settled
  rw [part]
  simp only [asked,mode]
  generalize t.job.kind = kind at k ⊢
  cases k <;> simp only [partly,isShared] <;> cases t.dynamicLinker <;>
    cases t.job.loading.interpreter <;> cases t.job.given.contains "--static" <;> simp

/-- The rules of -shared stay exactly if Bald remembers it. -/
theorem left_same (h : Carries t b) : CommandPlain.left t = (shared b.common.mode && !isShared b.common.mode) := by
  unfold CommandPlain.left
  rw [h.more.left,h.more.flavor]
  rcases kinds h with ⟨a,_,k,_⟩ | ⟨a,_,k,_⟩ | ⟨a,_,k,_⟩ <;> rw [a,k] <;> cases shared b.common.mode <;> rfl

/-- The last step only changes what is said about undefined names. -/
theorem loose_eq (gnu : t.job.options.flavor = some .gnu) : CommandPlain.loose t = {t.job.loading with
    multiple := t.job.loading.missing.quiet || t.job.loading.multiple
    openLibraries := if CommandPlain.left t then t.job.loading.openLibraries.or (some true) else t.job.loading.openLibraries
    missing := {t.job.loading.missing with
      ignore := t.job.loading.missing.ignore || CommandPlain.left t && !t.job.loading.noUndefined
      report := t.job.loading.missing.quiet || t.job.loading.missing.report && !t.job.loading.missing.fatal}} := by
  unfold CommandPlain.loose CommandPlain.hushed Loading.hushed Loading.open
  rw [gnu]
  generalize CommandPlain.left t = c
  generalize t.job.loading = l
  match l with
  | {missing := {fatal := fatal, quiet := quiet, ..}, ..} => cases c <;> cases fatal <;> cases quiet <;> simp

theorem strict_same (h : Carries t b) : (CommandPlain.loose t).missing.report = !strict b := by
  rw [loose_eq h.more.flavor]
  simp only
  rw [h.more.report]
  unfold strict
  have quiet := h.more.quiet
  have fatal := h.more.fatal
  rw [quiet] at fatal ⊢
  cases none_ : b.common.args.no_warnings
  · rw [fatal none_]
    cases warned b.link.unresolved_diagnostics.severity <;> cases b.common.args.fatal_warnings <;> rfl
  · rfl

theorem ignore_same (h : Carries t b) : (CommandPlain.loose t).missing.ignore =
    (t.job.loading.missing.ignore || CommandPlain.left t && !t.job.loading.noUndefined) := by rw [loose_eq h.more.flavor]

theorem open_same (h : Carries t b) : (CommandPlain.loose t).openLibraries =
    if CommandPlain.left t then t.job.loading.openLibraries.or (some true) else t.job.loading.openLibraries := by rw [loose_eq h.more.flavor]

theorem came {m : bald_args_output_mode.State} (h : isShared m = true) : shared m = true := by
  unfold isShared at h
  split at h
  · rfl
  · cases h

/-- Both programs check the undefined names of objects. -/
theorem objects_same (h : Carries t b) : (asked b).checksObjects =
    if isShared b.common.mode then t.job.loading.noUndefined && !((CommandPlain.loose t).missing.ignore || (CommandPlain.loose t).missing.report)
    else !((CommandPlain.loose t).missing.ignore || (CommandPlain.loose t).missing.report) := by
  rw [strict_same h,ignore_same h,left_same h]
  have u := h.more.undefined.1
  simp only [asked]
  generalize b.link.z.unresolved.objects = p at u ⊢
  cases p <;> (obtain ⟨u1,u2⟩ := u; rw [u1,u2]) <;> cases s : isShared b.common.mode <;> cases c : shared b.common.mode <;>
    first | (cases strict b <;> rfl) | (rw [came s] at c; cases c)

/-- And those of libraries. -/
theorem libraries_same (h : Carries t b) : (asked b).checksLibraries =
    !(if (CommandPlain.loose t).missing.report then some true else (CommandPlain.loose t).openLibraries).getD (isShared b.common.mode) := by
  rw [strict_same h,open_same h,left_same h,h.more.undefined.2]
  simp only [asked]
  generalize b.link.z.unresolved.libraries = p
  cases p <;> cases s : isShared b.common.mode <;> cases c : shared b.common.mode <;>
    first | (cases strict b <;> rfl) | (rw [came s] at c; cases c)

/-- The names of each kind of tag. -/
theorem tags_same (h : Carries t b) (plain : CommandPlain.Plain t) (n : Nat) :
    ((asked b).tags.filter (·.1 == n)).map (·.2) = (t.job.loading.tags.filter (·.1 == n)).map (·.2) := by
  have own (m : Nat) (xs : List String) : ((xs.map (m,·)).filter (·.1 == n)).map (·.2) = if m = n then xs else [] := by
    split
    · rename_i e; subst e
      rw [List.filter_eq_self.mpr (by simp)]; simp
    · rename_i e
      rw [List.filter_eq_nil_iff.mpr (by simp [e])]; rfl
  have theirs : (t.job.loading.tags.filter (·.1 == n)).map (·.2) = tagged t.job.loading n := rfl
  simp only [asked,List.filter_append,List.map_append,own]
  by_cases known : n ∈ CommandPlain.tagKinds
  · simp only [CommandPlain.tagKinds,List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl | rfl | rfl | rfl
    · rw [theirs,h.more.audit]; simp
    · rw [theirs,h.more.depaudit]; simp
    · rw [theirs,h.more.filter]; simp
    · rw [theirs,h.more.auxiliary]; simp
  · rw [List.filter_eq_nil_iff.mpr fun x m e => known (by simpa using (eq_of_beq e) ▸ plain.2.2.1 x m)]
    simp only [CommandPlain.tagKinds,List.mem_cons,List.not_mem_nil,or_false,not_or] at known
    simp [Ne.symm known.1,Ne.symm known.2.1,Ne.symm known.2.2.1,Ne.symm known.2.2.2]

/-- The command loads whole pages and gives no section an address. Otherwise the reference places the sections with a script, which can also
name an entry point. -/
def Whole (j : Job) : Prop := j.loading.magic = .demand ∧ j.loading.starts = []

/-- **The claim about the options.** Bald and the reference keep the same options of a command. -/
theorem agrees (h : Carries t b) (plain : CommandPlain.Plain t) {j : Job} {more : List String} (whole : Whole j)
    (job : j = {t.job with
      kind := CommandPlain.settled t, finish := CommandPlain.finished t.job.finish, fixed := CommandPlain.fixed t
      loading := CommandPlain.loose t, given := t.job.given ++ more})
    (named : ∀ i ∈ t.job.inputs, ∃ a, i = .input a) {files : Files} {src : ScriptSource.State} {o own : SystemLink.Options}
    {inputs : List SystemLink.Input} (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs))
    (informed : System.informed j o inputs = .ok own) (x86 : own.machine = .x86) : (asked b).Agrees own j.finish := by
  obtain ⟨asks,listed,rfl,decided⟩ := informed_made informed
  have old := h.more
  have loose := loose_eq old.flavor
  obtain ⟨m,made⟩ := opened_made (by rw [job]; exact named) (by rw [job]; simp only [CommandPlain.finished,h.finish,finishing])
    (by rw [job]; simp only [loose]; exact plain.2.2.2.1) (by rw [job]; simp only [loose]; exact plain.2.2.2.2.1) opened
  obtain ⟨versions,patterns,rfl⟩ := settings_made (by rw [job]; exact old.flavor) whole.2 whole.1 made
  obtain rfl : m = .x86 := x86
  have stacked : b.link.z.execstack.isSome = true → j.stacked = true := fun is => by
    rw [job]
    exact CommandLine.stacked_more (j := {t.job with
      kind := CommandPlain.settled t, finish := CommandPlain.finished t.job.finish, fixed := CommandPlain.fixed t, loading := CommandPlain.loose t})
      (old.stacked is) more
  subst job
  clear opened informed made
  unfold Settings.Agrees Settings.conditions
  simp only [List.forall_mem_cons,loose]
  refine ⟨?kind,?loader,?soname,?entry,?init,?fini,?undefined,?required,?paths,?tags',?now,?relro,?packed,?gnuHash,?sysvHash,?header,?identity,?gc,?exports,?visible,?binding,?data,rfl,?strict,?objects,?libraries,?stack,?page,?flags,?origin,?tags,?size,?features,?base,?copies,?weak,?calls,?multiple,?unique,?lone,?values,?aliases,?ignored,?wraps,?excluded,?order,nofun⟩
  case kind =>
    rcases kinds h with ⟨_,a,_,k⟩ | ⟨_,a,_,⟨k,_⟩ | k⟩ | ⟨_,a,_,k | ⟨k,_⟩⟩ <;> rw [a,k] <;> rfl
  case loader =>
    have given := h.loader
    unfold Loader at given
    rcases kinds h with ⟨_,_,_,k⟩ | ⟨_,_,_,⟨k,l⟩ | k⟩ | ⟨_,_,_,k | ⟨k,l⟩⟩ <;> rw [k]
    all_goals try rfl
    all_goals
      rw [l] at given
      obtain ⟨is,_,same⟩ := given
      cases i : t.job.loading.interpreter with
      | none => rw [i] at is; simp only [asked,is]; simp
      | some x => rw [i] at is; simp only [asked,is,same x i]; simp
  case soname => simp only [asked,old.soname,beq_self_eq_true,Bool.or_true]
  case entry =>
    have e := h.entry
    unfold Start at e
    cases c : t.job.explicitEntry
    · rw [c] at e
      simp only [asked,show b.common.args.entry = _ from e]
      rfl
    · rw [c] at e
      obtain ⟨x,e,sym⟩ := e
      simp only [asked,e]
      rw [← BaldStageCommand.symbol_bytes sym]
      simp [CoreLink.named,CoreLink.spell]
  case init => simp only [asked,old.init,beq_self_eq_true]
  case fini => simp only [asked,old.fini,beq_self_eq_true]
  case undefined =>
    have same : b.dynamic.args.undefined.val.map (fun v => CoreLink.ofLetters (v.val.map (·.val))) =
        (t.job.options.forced ++ []).map fun (s : LinkObjects.SymbolName) => CoreLink.ofLetters s.bytes := by
      rw [List.append_nil]
      have f := h.forced
      generalize b.dynamic.args.undefined.val = ours at f ⊢
      generalize t.job.options.forced = theirs at f ⊢
      clear * - f
      induction f with
      | nil => rfl
      | cons a _ ih => simp only [List.map_cons,ih]; exact congrArg (CoreLink.ofLetters · :: _) a
    simp only [asked,same,Bool.and_eq_true,List.all_eq_true]
    exact ⟨fun x m => List.contains_iff_mem.mpr m,fun x m => by rw [List.contains_iff_mem.mpr m]; rfl⟩
  case required => simp only [asked,old.required]; exact alike_refl _
  case paths =>
    have one (xs : List String) : ((if xs.isEmpty then [] else [CoreLink.named (System.together xs)]) ==
        (if xs.isEmpty then [] else [System.together xs]).map CoreLink.named) = true := by cases xs <;> simp
    simp only [asked,old.paths]
    exact one _
  case tags' => simp only [asked,old.tags,beq_self_eq_true]
  case now => simp only [asked,h.switches.1,beq_self_eq_true]
  case relro => simp only [asked,h.switches.2.1,beq_self_eq_true]
  case packed => simp only [asked,old.packed,old.packs,beq_self_eq_true]
  case gnuHash => simp only [asked,old.hash,beq_self_eq_true]
  case sysvHash => simp only [asked,old.hash,beq_self_eq_true]
  case header => simp only [asked,h.header,beq_self_eq_true]
  case identity => simp only [asked,CommandPlain.finished,h.finish,finishing,beq_self_eq_true]
  case gc => simp only [asked,h.gc,beq_self_eq_true]
  case exports => simp only [asked,old.exports,beq_self_eq_true,Bool.or_true]
  case visible => simp only [asked,old.visible,beq_self_eq_true]
  case binding =>
    have binds := old.binds
    unfold Binds at binds
    have named : (!(t.job.loading.exports.isEmpty && t.job.loading.lists.isEmpty)) = lists b := by
      unfold lists
      rw [old.shown,← old.lists,List.isEmpty_map]
    simp only [asked,old.listed,named]
    cases b.dynamic.args.dynamic_list_symbolic
    · generalize b.dynamic.args.bsymbolic = x at binds
      cases x <;> simp only at binds
      · rw [binds]; rfl
      all_goals (rw [binds.1,binds.2]; cases lists b <;> rfl)
    · rfl
  case data => simp only [asked,old.data,beq_self_eq_true]
  case strict => simp only [asked,old.strict,beq_self_eq_true]
  case objects =>
    have same := objects_same h
    rw [loose] at same
    rw [same]
    rcases kinds h with ⟨s,_,_,k⟩ | ⟨s,_,_,⟨k,_⟩ | k⟩ | ⟨s,_,_,k | ⟨k,_⟩⟩ <;> rw [s,k] <;> simp
  case libraries =>
    have same := libraries_same h
    rw [loose] at same
    rw [same]
    rcases kinds h with ⟨s,_,_,k⟩ | ⟨s,_,_,⟨k,_⟩ | k⟩ | ⟨s,_,_,k | ⟨k,_⟩⟩ <;> rw [s,k] <;> exact beq_self_eq_true _
  case stack =>
    have word := h.switches.2.2.2
    simp only [asked]
    cases c : b.link.z.execstack with
    | none => rfl
    | some v =>
      rw [decided (stacked (by rw [c]; rfl))]
      rw [c] at word
      simp only [loose]
      cases v <;> cases l : t.job.loading.executableStack <;> simp [l] at word ⊢
  case page =>
    have usual := plain.2.1
    simp only [asked,← old.page]
    split
    · exact beq_self_eq_true _
    · rename_i none_
      rw [usual]
      · rfl
      · simp only [Bool.not_eq_true] at none_
        rw [List.contains_append,Bool.or_eq_false_iff] at none_
        exact none_.1
  case flags => simp only [asked,old.marks,marked,beq_self_eq_true]
  case origin => simp only [asked,old.origin]; cases t.job.loading.output.loader.origin <;> rfl
  case tags =>
    refine alike_of fun x => ?_
    simp only [List.mem_map]
    exact exists_congr fun y => and_congr_left fun _ => auditors_same (tags_same h plain) y
  case size => simp only [asked,old.stack,beq_self_eq_true]
  case features =>
    have bits (x y : Bool) : ((if x then 1 else 0)+(if y then 2 else 0) == ((if x then 1 else 0) ||| (if y then 2 else 0)) &&& 3) = true := by
      cases x <;> cases y <;> rfl
    simp only [asked,old.properties]
    exact bits _ _
  case base => simp only [asked,old.base,beq_self_eq_true]
  case copies => simp only [asked,h.switches.2.2.1,Bool.not_not,beq_self_eq_true]
  case weak => simp only [asked,old.weak,beq_self_eq_true]
  case calls => simp only [asked,old.retpoline,beq_self_eq_true]
  case multiple =>
    simp only [asked,old.multiple,old.quiet]
    cases b.common.args.no_warnings <;> cases t.job.loading.multiple <;> rfl
  case unique => simp only [asked,old.unique,beq_self_eq_true]
  case lone => simp only [asked,old.lone]; cases t.job.loading.lone <;> rfl
  case values =>
    simp only [asked,old.definitions,List.map_map,List.filterMap_map]
    have : ∀ l : List (String × Nat), l.filterMap ((fun d : SystemLink.Definition => if d.target.isNone then some (d.name,d.value) else none) ∘
        (fun d : Command.Definition => (⟨CoreLink.named d.name,d.target.map fun x => SystemLink.Finish.wrapped (CommandPlain.finished t.job.finish) false (CoreLink.named x),
          d.value⟩ : SystemLink.Definition)) ∘ fun d => ⟨d.1,none,d.2⟩) = l.map fun d => (CoreLink.named d.1,(d.2 : Int)) := by
      intro l
      induction l with
      | nil => rfl
      | cons d l ih => rw [List.filterMap_cons,ih]; rfl
    rw [this]
    exact beq_self_eq_true _
  case aliases =>
    simp only [asked,old.definitions,List.map_map,List.filterMap_map]
    have : ∀ l : List (String × Nat), l.filterMap ((fun d : SystemLink.Definition => d.target.map (d.name,·)) ∘
        (fun d : Command.Definition => (⟨CoreLink.named d.name,d.target.map fun x => SystemLink.Finish.wrapped (CommandPlain.finished t.job.finish) false (CoreLink.named x),
          d.value⟩ : SystemLink.Definition)) ∘ fun d => ⟨d.1,none,d.2⟩) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons d l ih => rw [List.filterMap_cons,ih]; rfl
    rw [this]
    rfl
  case ignored =>
    simp only [asked,← old.overlooked]
    have : Settings.alike (t.job.loading.missing.names.reverse.map CoreLink.named) (t.job.loading.missing.names.map CoreLink.named) = true :=
      alike_of fun x => by simp
    rcases kinds h with ⟨_,_,_,k⟩ | ⟨_,_,_,⟨k,_⟩ | k⟩ | ⟨_,_,_,k | ⟨k,_⟩⟩ <;> rw [k] <;>
      cases t.job.loading.noUndefined <;> first | exact (Bool.or_eq_true ..).mpr (.inr this) | rfl
  case wraps =>
    simp only [asked,CommandPlain.finished,h.finish,finishing,List.map_map]
    have : (fun n => String.fromUTF8! n) ∘ LinkEdit.ascii = id := by
      funext x
      change String.fromUTF8! x.toByteArray = x
      unfold String.fromUTF8!
      split
      · rfl
      · rename_i no; exact absurd x.isValidUTF8 no
    rw [this,List.map_id]
    exact alike_refl _
  case order => simp only [asked,old.sections,beq_self_eq_true]
  case excluded => simp only [asked,CommandPlain.finished,h.finish,finishing]; exact alike_refl _

end same

/-! ## The claim -/

open CommandClaim (Driver Handled)

/-- Bald's parser reads these options from the command. -/
def Read (d : Driver σ) (files : Files) (args : List String) (s : Settings) : Prop :=
  ∃ raw rust b, (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw ∧ List.Forall₂ Text rust.val raw ∧
    BaldStageCommand.ReadAll rust d.first d.before b ∧ s = asked b

theorem Read.unique {d : Driver σ} {files : Files} {args : List String} {s u : Settings} (h : Read d files args s) (k : Read d files args u) : s = u := by
  obtain ⟨raw,rust,b,e,texts,run,rfl⟩ := h
  obtain ⟨raw',rust',b',e',texts',run',rfl⟩ := k
  cases e.symm.trans e'
  cases Slice.eq_iff _ _ |>.mpr (CommandClaim.line_unique texts texts')
  rw [CommandClaim.read_unique run run']

open Classical in
/-- The options that Bald's parser keeps. -/
noncomputable def read (d : Driver σ) (files : Files) (args : List String) : Option Settings :=
  if h : ∃ s, Read d files args s then some h.choose else none

/-- Bald reads a command whose words are all known here, and keeps the options of the Lean linker. -/
theorem reads (d : Driver σ) {files : Files} {args : List String} {j : Job} (hands : Equivalence.Hands files args j)
    (sized : BaldStage.Sized files args) (handled : Handled files args) :
    ∃ s, Read d files args s ∧ (Whole j → ∀ own, Settings.Asked files args own j.finish → s.Agrees own j.finish) := by
  obtain @⟨raw,u,expanded,_,accepted,_,_,_,_⟩ := hands
  obtain ⟨words,spelled⟩ := handled raw expanded
  obtain ⟨many,size,_⟩ := sized.command raw expanded
  have small := CommandClaim.each_small size
  obtain ⟨rust,texts⟩ := CommandClaim.command_texts (by scalar_tac) small
  obtain ⟨t,parsed,finished⟩ := BaldStageCommand.accepted_steps expanded spelled accepted
  have plain := CommandPlain.plain (CommandSpelled.covered spelled) parsed CommandPlain.start_plain
  obtain ⟨⟨more,job⟩,_⟩ := CommandPlain.finish_job plain.2.2.2.2.2 finished
  obtain ⟨b,run,h,closed,_⟩ := BaldStageCommand.command spelled texts parsed (CommandClaim.spelled_short spelled many size) d.start
  have items := h.inputs.items
  rw [closed,show t.lib = false from CommandInputs.outside h.inputs closed] at items
  obtain ⟨_,rest,n,_,shut,none_,_⟩ := items
  refine ⟨_,⟨raw,rust,b,expanded,texts,run,rfl⟩,?_⟩
  rintro whole own ⟨j,src,o,inputs,⟨_,_,again,_,_,_,_⟩,opened,informed,_,x86⟩
  cases accepted.symm.trans again
  exact agrees h plain whole job
    (CommandOpens.closed_inputs shut).1 opened informed x86

/-- What `Whole` says, for the job of a command. -/
def Paged (files : Files) (args : List String) : Prop := ∀ j, Equivalence.Hands files args j → Whole j

/-- **`Settings.Claim` for the commands of `Handled`** without `-n`, `-N`, `-Ttext`, `-Tdata` and `-Tbss`. -/
theorem options_claim (d : Driver σ) {files : Files} {args : List String} {own : SystemLink.Options} {f : LinkFinish.Options}
    (asks : Settings.Asked files args own f) (sized : BaldStage.Sized files args) (paged : Paged files args) (handled : Handled files args) :
    ∃ s, read d files args = some s ∧ s.Agrees own f := by
  obtain ⟨j,src,o,inputs,hands,opened,informed,rfl,x86⟩ := asks
  obtain ⟨s,run,good⟩ := reads d hands sized handled
  have some_ : ∃ s, Read d files args s := ⟨s,run⟩
  refine ⟨s,?_,good (paged _ hands) own ⟨j,src,o,inputs,hands,opened,informed,rfl,x86⟩⟩
  unfold read
  rw [dite_eq_left some_]
  exact congrArg some (some_.choose_spec.unique run)

/-- The claim, if `Handled` holds for every command that it is about and that meets `also`. `CommandComplete.settings_claim` proves this. -/
theorem options_whole (d : Driver σ) {also : Files → List String → Prop}
    (all : ∀ files args j, BaldStage.Sized files args → also files args → Equivalence.Hands files args j → Handled files args) :
    Settings.Claim (read d) fun files args => BaldStage.Sized files args ∧ Paged files args ∧ also files args where
  sound files args own f s sized asks run := by
    obtain ⟨_,_,_,_,hands,_⟩ := id asks
    obtain ⟨u,here,good⟩ := options_claim d asks sized.1 sized.2.1 (all _ _ _ sized.1 sized.2.2 hands)
    cases here.symm.trans run
    exact good
  complete files args p asks sized := by
    obtain ⟨hands,_,_,_,_⟩ := asks
    obtain ⟨s,run,_⟩ := reads d hands sized.1 (all _ _ _ sized.1 sized.2.2 hands)
    unfold read
    rw [dite_eq_left ⟨s,run⟩]
    rfl

#print axioms settings_made
#print axioms agrees
#print axioms options_claim
#print axioms options_whole
end CommandAsked
