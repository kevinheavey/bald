import CommandPlain
import CommandTaken
import CommandStart
import BaldStageNames

/-! Stream 90: from the words of a command to the inputs and options of a link. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions CommandLine
namespace BaldStageCommand
variable {σ : Type} [Foreign σ]

/-- `ParseState::default` for the parts that a covered option can change. The
Mach-O part needs only its two settings that ELF drivers leave off. -/
structure Default (b : Bald σ) : Prop where
  input : bald_args_state.InputState.Insts.CoreDefaultDefault.default = ok b.input
  stack : b.stack.val = []
  common : bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok b.common
  layout : bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default = ok b.layout
  link : bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default = ok b.link
  dynamic : bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default = ok b.dynamic
  names : ∃ l, bald_symbol_list.SymbolList.Insts.CoreDefaultDefault.default = ok l
  macho : bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default = ok b.macho

/-- Both start alike. -/
theorem starts {b : Bald σ} (d : Default b) {k : Nat} (short : k ≤ U32.max) : Carries defaults b ∧ Spare b k := by
  obtain ⟨i,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9⟩ := CommandStart.input
  obtain ⟨c,c0,c1,c2,c3,c4,c5,c6,c7⟩ := CommandStart.common
  obtain ⟨_,names⟩ := d.names
  obtain ⟨l,l0,l1,l2,l3,l4,l5,l6⟩ := CommandStart.layout names
  obtain ⟨z,z0,z1,z2,z3,z4,z5,z6,z7,z8⟩ := CommandStart.link
  obtain ⟨y,y0,y1⟩ := CommandStart.dynamic (σ := σ)
  obtain ⟨m,m0,m1⟩ := CommandStart.macho
  obtain rfl : i = b.input := by simpa using i0.symm.trans d.input
  obtain rfl : c = b.common := by simpa using c0.symm.trans d.common
  obtain rfl : l = b.layout := by simpa using l0.symm.trans d.layout
  obtain rfl : z = b.link := by simpa using z0.symm.trans d.link
  obtain rfl : y = b.dynamic := by simpa using y0.symm.trans d.dynamic
  obtain rfl : m = b.macho := by simpa using m0.symm.trans d.macho
  have output : Text (str "a.out") "a.out" := CommandRead.text_str (by rw [U32.max_eq]; decide +kernel)
  refine ⟨⟨⟨i1,?_,⟨i3,i6⟩,?_,?_,?_,?_,⟨0#u32,?_,rfl⟩,?_⟩,⟨m1.1,m1.2,?_⟩,⟨_,c1,.executable false⟩,
    ⟨_,output,?_⟩,?_,?_,?_,l1,l2,?_,⟨z3,z4,z5,by simp [z6]; rfl⟩,l6,nofun⟩,⟨?_,?_,?_,?_⟩,?_,?_,by simpa [z7,z8] using short⟩
  · simp [i2,i4,i5]; rfl
  · rw [d.stack]; exact .nil
  · rw [i9]
  · rw [i9]; rfl
  · rw [i9]; exact ⟨rfl,rfl⟩
  · rw [i9]
  · rw [i7]; exact ⟨[],[],0,rfl,.nil,.nil,by simp [defaults],by simp [defaults],nofun⟩
  · rw [z1]; nofun
  · rw [c2,toStr_str]
  · exact c3
  · rw [i8]; exact .nil
  · rw [y1]; exact .nil
  · simp only [finishing,c4,c5,c6,c7,l5]; rfl
  · simpa [i7] using short
  · simpa [d.stack] using short
  · simpa [i9] using short
  · rw [i9]; rintro _ ⟨⟩; simpa using short
  · simpa [i8] using short
  · simpa [y1] using short

section parts
open bald_args_unresolved bald_args_elf_formats.relocation_packing

theorem policy (u : UnresolvedPolicy) (left : Bool) : ∃ p, UnresolvedPolicy.resolve u left = ok p := by
  obtain ⟨objects,library⟩ := u
  cases left
  · exact ⟨_,rfl⟩
  simp only [UnresolvedPolicy.resolve,UnresolvedPolicy.impl.libraries,↓reduceIte,bind_ok,
    Preference.Insts.CoreCmpPartialEqPreference.eq]
  have next (v : UnresolvedPolicy) : ∃ p, (do
      let p1 ← UnresolvedPolicy.impl.objects v
      let b1 ← ok (decide (Discriminant.read_discriminant p1 = Discriminant.read_discriminant Preference.Inherit))
      if b1 then ok {v with objects := ObjectPolicy.Ignore} else ok v) = ok p := by
    have : ∃ q, UnresolvedPolicy.impl.objects v = ok q := by
      cases o : v.objects <;> simp [UnresolvedPolicy.impl.objects,o]
    obtain ⟨q,q0⟩ := this
    simp only [q0,bind_ok]
    split <;> exact ⟨_,rfl⟩
  split <;> simpa only [bind_ok] using next _

theorem undefined_mode (u : ResolvedPolicy) : ∃ p, ResolvedPolicy.mode u = ok p := by
  obtain ⟨objects,library⟩ := u
  cases objects <;>
    simp only [ResolvedPolicy.mode,ResolvedPolicy.libraries,UnresolvedPolicy.impl.libraries,
      Preference.Insts.CoreCmpPartialEqPreference.eq,bind_ok,bald_args_elf.Unresolved.with_shlib_undefined] <;> (repeat' split) <;> exact ⟨_,rfl⟩

theorem no_undefined (u : ResolvedPolicy) : ∃ p, ResolvedPolicy.no_undefined u = ok p := by
  obtain ⟨objects,library⟩ := u
  cases objects <;> simp [ResolvedPolicy.no_undefined,UnresolvedPolicy.defs]

theorem action (d : DiagnosticPolicy) (lld : Bool) : ∃ p, DiagnosticPolicy.action d lld = ok p := by
  obtain ⟨severity,keep⟩ := d
  cases keep <;> cases lld <;> cases severity <;> simp [DiagnosticPolicy.action]

theorem packing {f : PackingFormat} (known : ∀ m, f ≠ .Invalid m) (glibc : Bool) :
    ∃ p, PackingFormat.resolve f glibc = ok (.Ok p) := by
  cases f <;> cases glibc <;> simp_all [PackingFormat.resolve]

theorem packed (r : ResolvedPacking) : ∃ x y z, ResolvedPacking.relr r = ok x ∧ ResolvedPacking.glibc r = ok y ∧
    ResolvedPacking.android r = ok z := by
  cases r <;> simp [ResolvedPacking.relr,ResolvedPacking.glibc,ResolvedPacking.android,
    ResolvedPacking.Insts.CoreCmpPartialEqResolvedPacking.eq]

/-- Go past a step that cannot fail. -/
theorem past {α β : Type} {m : Result α} {f : α → Result β} {p : β → Prop} (total : ∃ v, m = ok v)
    (rest : ∀ v, m = ok v → ∃ r, f v = ok r ∧ p r) : ∃ r, (do let v ← m; f v) = ok r ∧ p r := by
  obtain ⟨v,e⟩ := total
  simpa only [e,bind_ok] using rest v e

end parts

/-- `build_elf_args` hands on what the options said. It cannot fail, and changes
only the search index of the unwind records, for an incremental link. RELRO also needs the ordinary memory layout. -/
theorem builds {t : State} {b : Bald σ} (h : Carries t b) (states : bald_args_build_elf.ElfBuildStates (σ := σ))
    (same : states.elf_layout = b.layout ∧ states.elf_link = b.link ∧ states.elf_dynamic = b.dynamic)
    (kind : bald_args_elf.OutputKind) (left : Bool) (debug hash dirs) (static needed : Bool) :
    ∃ elf, bald_args_build_elf.build_elf_args states (kind,left) debug hash dirs static needed = ok (.Ok elf) ∧
      elf.output_kind = kind ∧ elf.layout.gc_sections = t.job.gc ∧
      (elf.layout.eh_frame_hdr = true ↔ t.job.frameHeader = true ∨
        b.link.args.incremental = true ∧ b.layout.eh_frame_hdr_explicit = false ∧ kind ≠ .Relocatable) ∧
      elf.linking.static_mode = b.layout.static_mode ∧
      List.Forall₂ Symbol elf.dynamic.undefined.val t.job.options.forced ∧
      elf.layout.now = t.job.loading.now ∧ elf.linking.z_flags.no_copy_reloc = !t.job.loading.copies ∧
      (elf.layout.execstack = some true ↔ t.job.loading.executableStack = true) ∧
      (b.layout.args.magic = .Normal → b.layout.args.control.section_order.val = [] →
        elf.layout.relro = t.job.loading.output.relro) ∧
      elf.layout.dynamic_linker_given = t.job.loading.interpreter.isSome ∧
      ∀ x, t.job.loading.interpreter = some x → elf.layout.dynamic_linker = x := by
  obtain ⟨build,lld,layout,link,dynamic,diagnostics,script,optimization⟩ := states
  obtain ⟨rfl,rfl,rfl⟩ := same
  obtain ⟨u,u0⟩ := action b.link.unresolved_diagnostics lld
  obtain ⟨r,r0⟩ := packing h.elf.2.2 b.link.z.pack_relative_relocs
  obtain ⟨x,y,z,x0,y0,z0⟩ := packed r
  have forced := h.forced
  obtain ⟨now,relro_,copies,stack⟩ := h.switches
  obtain ⟨given,path⟩ := h.loader
  rw [← h.gc,← h.header,← now,← relro_,← copies,← stack]
  unfold bald_args_build_elf.build_elf_args
  let handed (elf : bald_args_elf.ElfArgs (σ := σ)) := elf.output_kind = kind ∧
    elf.layout.gc_sections = b.layout.args.gc_sections ∧
    (elf.layout.eh_frame_hdr = true ↔ b.layout.args.eh_frame_hdr = true ∨
      b.link.args.incremental = true ∧ b.layout.eh_frame_hdr_explicit = false ∧ kind ≠ .Relocatable) ∧
    elf.linking.static_mode = b.layout.static_mode ∧
    List.Forall₂ Symbol elf.dynamic.undefined.val t.job.options.forced ∧ elf.layout.now = b.link.z.now ∧
    elf.linking.z_flags.no_copy_reloc = b.link.z.flags.no_copy_reloc ∧
    (elf.layout.execstack = some true ↔ b.link.z.execstack = some true) ∧
    (b.layout.args.magic = .Normal → b.layout.args.control.section_order.val = [] → elf.layout.relro = b.link.z.relro) ∧
    elf.layout.dynamic_linker_given = t.job.loading.interpreter.isSome ∧
    ∀ x, t.job.loading.interpreter = some x → elf.layout.dynamic_linker = x
  suffices ∃ r, bald_args_build_elf.build_elf_args ⟨build,lld,b.layout,b.link,b.dynamic,diagnostics,script,optimization⟩
      (kind,left) debug hash dirs static needed = ok r ∧ ∃ elf, r = .Ok elf ∧ handed elf by
    obtain ⟨_,e,elf,rfl,rest⟩ := this
    exact ⟨elf,e,rest⟩
  unfold bald_args_build_elf.build_elf_args
  refine past (policy _ _) fun p _ => ?_
  obtain ⟨m,m0⟩ := undefined_mode p
  obtain ⟨n,n0⟩ := no_undefined p
  refine past ?_ fun linker _ => ?_
  · split <;> exact ⟨_,rfl⟩
  refine past ?_ fun nmagic _ => ?_
  · split <;> exact ⟨_,rfl⟩
  refine past ?_ fun relro protect => ?_
  · split
    · simp only [alloc.vec.Vec.is_empty,bind_ok]
      (repeat' split) <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  refine past ?_ fun list _ => ?_
  · split
    · exact ⟨_,rfl⟩
    · simp only [bald_version_script.DynamicList.set_explicit_input,bind_ok]
      exact ⟨_,rfl⟩
  refine past ?_ fun symbolic _ => ?_
  · split <;> exact ⟨_,rfl⟩
  refine past ?_ fun data _ => ?_
  · split <;> exact ⟨_,rfl⟩
  simp only [r0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine past ?_ fun optimize _ => ?_
  · cases optimization.opt_level <;> simp [core.option.Option.is_some_and,
      bald_args_build_elf.build_elf_args.closure_1.Insts.CoreOpsFunctionFnOnceTupleU8Bool.call_once]
  refine past ?_ fun held kept => ?_
  · unfold bald_args_z_loader.stack_permission
    split
    · rcases b.link.z.execstack with _ | _ | _ <;> simp [core.cmp.impls.PartialEqBool.eq]
    · exact ⟨_,rfl⟩
  refine past ?_ fun header index => ?_
  · (repeat' split) <;> first | exact ⟨_,rfl⟩ | (cases kind <;> exact ⟨_,bind_ok _ _⟩)
  simp only [x0,y0,z0,bind_ok]
  refine past ?_ fun library _ => ?_
  · split <;> exact ⟨_,rfl⟩
  simp only [u0,bind_ok,bald_args_unresolved.DiagnosticPolicy.retains_output,
    bald_args_unresolved.ResolvedPolicy.libraries,bald_args_unresolved.UnresolvedPolicy.impl.libraries,
    bald_args_unresolved.Preference.Insts.CoreCmpPartialEqPreference.eq,n0,m0]
  refine past ?_ fun sections _ => ?_
  · cases script.script_sections <;> simp [core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleTArc.call_once,alloc.rcs.arc.Arc.new]
  simp only [lift,bind_ok]
  refine ⟨_,rfl,_,rfl,rfl,rfl,?_,rfl,forced,rfl,rfl,?_,fun normal order => ?_,given,path⟩
  rotate_left
  · change held = _ ↔ _
    clear * - kept
    unfold bald_args_z_loader.stack_permission at kept
    generalize b.link.z.execstack = asked at kept ⊢
    generalize b.link.z.flags.execstack_if_needed = needed at kept
    rcases asked with _ | _ | _ <;> cases needed <;>
      simp [core.cmp.impls.PartialEqBool.eq] at kept <;>
      simp [← kept]
  · change relro = _
    clear * - protect normal order
    cases e : b.link.z.relro <;>
      simp_all [alloc.vec.Vec.is_empty,bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq]
  change header = true ↔ _
  replace index := index.symm
  clear * - index
  generalize b.layout.args.eh_frame_hdr = asked at index ⊢
  generalize b.link.args.incremental = incremental at index ⊢
  generalize b.layout.eh_frame_hdr_explicit = explicit at index ⊢
  cases asked <;> cases incremental <;> cases explicit <;> cases kind <;>
    simp [bald_args_elf.OutputKind.is_relocatable] at index <;> simp [index]

/-- The kind that Bald settles on is the reference's. -/
def same : bald_args_elf.OutputKind → Kind → Prop
  | .Executable, .executable | .Pie, .pie | .Shared, .shared => True
  | _, _ => False

theorem settles {t : State} {b : Bald σ} (h : Carries t b) (macho : Bool) :
    ∃ k, bald_args_output_mode.OutputMode.resolve b.common.mode macho = ok (.Ok k) ∧ same k t.job.kind := by
  obtain ⟨g,mode,kind⟩ := h.kind
  rw [mode]
  generalize t.job.kind = q at kind
  cases kind
  · exact ⟨.Executable,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],trivial⟩
  · exact ⟨.Pie,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],trivial⟩
  · exact ⟨.Shared,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],trivial⟩

/-- A leading `-static` makes Bald search for archives alone, even after `-Bdynamic`. That only happens if
the reference makes a static executable, which refuses a shared library. For any other library
`LibraryReference.archive_first` says that both find the same file. `builds` gives `given`, and `finish_plain`
gives `position` and says that the reference then keeps this kind. -/
theorem archives {t : State} {b : Bald σ} (h : Carries t b) {args : bald_args_elf.LinkArgs (σ := σ)}
    (shared : bald_args_output_mode.OutputMode.shared b.common.mode = ok args.common.shared)
    (static : bald_args_output_mode.static_output args = ok true)
    (given : args.elf.layout.dynamic_linker_given = t.job.loading.interpreter.isSome)
    (position : t.job.kind = .pie → t.job.loading.interpreter.isSome = true) :
    t.job.kind = .executable ∧ t.job.loading.interpreter = none := by
  have both : args.common.shared = false ∧ args.elf.layout.dynamic_linker_given = false := by
    unfold bald_args_output_mode.static_output at static
    constructor
    · cases e : args.common.shared
      · rfl
      · simp [e] at static
    · cases e : args.elf.layout.dynamic_linker_given
      · rfl
      · simp [e] at static
  obtain ⟨apart,no⟩ := both
  rw [no] at given
  have nobody : t.job.loading.interpreter = none := by simpa using given.symm
  refine ⟨?_,nobody⟩
  replace position : t.job.kind ≠ .pie := fun pie => by simpa [nobody] using position pie
  obtain ⟨g,mode,kind⟩ := h.kind
  rw [mode,apart] at shared
  generalize t.job.kind = q at kind position
  cases kind
  · rfl
  · exact (position rfl).elim
  · simp [bald_args_output_mode.OutputMode.shared,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,
      bald_args_elf.OutputKind.is_relocatable] at shared

/-- What `words::read` returns if it read all of the line. The machine that `-m` names is the only
other thing it changes. -/
def ReadAll (line : Slice Str) (b b' : Bald σ) : Prop := ∃ n e, n.val = line.val.length ∧ (e = none ∨ e = some .X86_64) ∧
  bald_args_plain.words.read line b.input b.stack b.common b.layout b.link b.dynamic b.macho none =
    ok (n,b'.input,b'.common,b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho,e)

/-- **The stage.** Bald reads each covered command line that the reference
accepts to its end. Every list of inputs, setting and
option below then says the same as the reference's job, and no group is open. -/
theorem command {raw words : List String} (spelled : CommandSpelled.Spelled raw words) {line : Slice Str}
    (texts : List.Forall₂ Text line.val raw)
    {t : State} (accepted : parse defaults words = .ok t) (short : words.length ≤ U32.max)
    {b : Bald σ} (start : Default b) :
    ∃ b', ReadAll line b b' ∧ Carries t b' ∧ t.groups = [] ∧
      ∃ k, bald_args_output_mode.OutputMode.resolve b'.common.mode false = ok (.Ok k) ∧ same k t.job.kind := by
  obtain ⟨carries,spare⟩ := starts start short
  obtain ⟨b',e,n,run,all,h,closed,machine⟩ := CommandTaken.read_all spelled texts accepted carries spare none
  exact ⟨b',⟨n,e,all,machine,run⟩,h,closed,settles h false⟩

open LinkReference.Command (interpret)
open CoreLink (Files Snapshot)

/-- Bald's options as the later stages see them. The driver turns the first
state of the entry into `_start`. No covered word defines a name, so `defined` is a constant here: the theorem
does not say what Bald's code does with it. Of the options in `finish` it covers those that leave out symbols and `--build-id`. -/
def settings (b : Bald σ) (words : List String) : BaldStage.Settings where
  entry := match b.common.args.entry with
    | .CommandLine x => x.toUTF8.data.toList.map UInt8.toNat
    | _ => LinkReserved.ascii "_start"
  forced := b.dynamic.args.undefined.val.map fun v => v.val.map (·.val)
  defined := []
  gc := b.layout.args.gc_sections
  index := b.layout.args.eh_frame_hdr
  finish := finishing b.common.args b.layout.build_id
  words := words

theorem symbol_bytes {x : String} {n : LinkObjects.SymbolName} (h : symbol x = .ok n) :
    x.toUTF8.data.toList.map UInt8.toNat = n.bytes := by
  unfold symbol at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h

/-- Where both programs look for libraries: the directories of the command, then the usual ones. -/
def searched (dirs : List String) : List String := (dirs ++ standardDirs .x86).map (LinkReference.ScriptSource.rooted "")

/-- **Stage 90, for the options of covered lines.** They say the same in both programs, and so do the
inputs and search directories. `raw` is the command without response files, and `words` has
each value in a word of its own. -/
theorem options {files : Files} {args raw words : List String}
    (expanded : (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw)
    (spelled : CommandSpelled.Spelled raw words) {rust : Slice Str} (texts : List.Forall₂ Text rust.val raw) {s : State}
    (accepted : (interpret args : Snapshot State).run files = .ok s) (short : words.length ≤ U32.max)
    {b : Bald σ} (start : Default b) :
    ∃ b' last, ReadAll rust b b' ∧ BaldStage.SameOptions (settings b' args) s.job ∧
      Items s.job.inputs [] false last b'.input.inputs.val ∧ List.Forall₂ Path b'.input.lib_dirs.val s.job.dirs ∧
      Path b'.common.args.output s.job.output ∧ s.job.sysroot = "" ∧ s.job.searchDirs = searched s.job.dirs := by
  have steps : (interpret args : Snapshot State).run files =
      ((CoreLink.Command.expand .gnu 16 args : Snapshot _).run files >>= fun w =>
        (CoreLink.Disk.lift (parse defaults w >>= State.finish) : Snapshot State).run files) := rfl
  rw [steps,expanded] at accepted
  have whole : parse defaults raw >>= State.finish = .ok s := by
    change (CoreLink.Disk.lift (parse defaults raw >>= State.finish) : Snapshot State).run files = .ok s at accepted
    cases e : parse defaults raw >>= State.finish with
    | error => rw [e] at accepted; cases accepted
    | ok => rw [e] at accepted; cases accepted; rfl
  rw [CommandSpelled.same_line spelled] at whole
  obtain ⟨t,parsed,finished⟩ := CommandLine.then_ok whole
  have covered := CommandSpelled.covered spelled
  have plain := CommandPlain.plain covered parsed CommandPlain.start_plain
  obtain ⟨_,same,_⟩ := CommandPlain.finish_plain plain finished
  obtain ⟨b',run,h,closed,_⟩ := command spelled texts parsed short start
  have items := h.inputs.items
  have shut : t.lib = false := outside h.inputs closed
  rw [closed,shut] at items
  refine ⟨b',_,run,?_,by rw [same]; exact items,by rw [same]; exact h.dirs,by rw [same]; exact h.output,by rw [same]; exact plain.2.2.2.2.1,?_⟩
  rotate_left
  · rw [same]
    unfold Job.searchDirs searched
    simp only [plain.2.2.2.2.1,plain.2.2.2.2.2.1]
    rcases plain.2.2.2.1 with m | m <;> rw [m] <;> rfl
  rw [same]
  refine ⟨?_,?_,?_,h.gc,h.header,?_⟩
  · have e := h.entry
    unfold Start at e
    split at e
    · obtain ⟨x,e,sym⟩ := e
      simp only [settings,e]
      exact symbol_bytes sym
    · rename_i no
      simp only [settings,e,plain.2.2.2.2.2.2.2 (by simpa using no)]
      rfl
  · have f := h.forced
    simp only [settings]
    generalize b'.dynamic.args.undefined.val = ours at f ⊢
    generalize t.job.options.forced = theirs at f ⊢
    clear * - f
    induction f with
    | nil => rfl
    | cons a _ ih => simp only [List.map_cons,ih]; exact congrArg (· :: _) a
  · rw [plain.2.2.2.2.2.2.1]; rfl
  · exact h.finish.symm

#print axioms command
#print axioms options
#print axioms builds
#print axioms settles
#print axioms archives
end BaldStageCommand
