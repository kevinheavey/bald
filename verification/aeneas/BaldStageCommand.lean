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
  optimization : bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default = ok b.optimization
  macho : bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default = ok b.macho

/-- Both start alike. -/
theorem starts {b : Bald σ} (d : Default b) {k : Nat} (short : k ≤ U32.max) : Carries defaults b ∧ Spare b k := by
  obtain ⟨i,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9⟩ := CommandStart.input
  obtain ⟨c,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18⟩ := CommandStart.common
  obtain ⟨_,names⟩ := d.names
  obtain ⟨l,l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩ := CommandStart.layout names
  obtain ⟨z,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27⟩ := CommandStart.link
  obtain ⟨y,y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15⟩ := CommandStart.dynamic (σ := σ)
  obtain ⟨p,p0,p1,p2,p3⟩ := CommandStart.optimization
  obtain ⟨m,m0,m1⟩ := CommandStart.macho
  obtain rfl : i = b.input := by simpa using i0.symm.trans d.input
  obtain rfl : c = b.common := by simpa using c0.symm.trans d.common
  obtain rfl : l = b.layout := by simpa using l0.symm.trans d.layout
  obtain rfl : z = b.link := by simpa using z0.symm.trans d.link
  obtain rfl : y = b.dynamic := by simpa using y0.symm.trans d.dynamic
  obtain rfl : p = b.optimization := by simpa using p0.symm.trans d.optimization
  obtain rfl : m = b.macho := by simpa using m0.symm.trans d.macho
  have output : Text (str "a.out") "a.out" := CommandRead.text_str (by rw [U32.max_eq]; decide +kernel)
  have more : More defaults b := by
    constructor
    · rfl
    · rw [z9]; rfl
    · rw [y2]; rfl
    · rw [y3]; rfl
    · rw [z10]; rfl
    · rw [y4]; rfl
    · rw [z11]; exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rw [z12]; rfl
    · rw [z13]; rfl
    · rw [z14]; rfl
    · rw [z15]; rfl
    · rw [z16]; rfl
    · rw [p2]; rfl
    · rw [p3]; rfl
    · rw [z17]; rfl
    · rw [c9]; rfl
    · rw [c10]; rfl
    · rw [z18]; rfl
    · rw [y6]; rfl
    · rw [y7]; rfl
    · rw [y8]; rfl
    · rw [y9]; rfl
    · rw [z19]; rfl
    · rw [y10]; rfl
    · rw [l9]; rfl
    · rw [z1]; rfl
    · rw [z20]; rfl
    · rw [c11]; rfl
    · rw [c12]; rfl
    · rw [c15]; rfl
    · rw [y5]; rfl
    · rw [z21]; rfl
    · rw [z22,z23]; rfl
    · exact z24
    · rw [z25]; rfl
    · rw [z26]; rfl
    · rw [c16]; rfl
    · rw [c17]; rfl
    · intro _; rw [c18]; rfl
    · rw [y12]; rfl
    · rw [y14]; rfl
    · rw [y12]; rfl
    · rw [y12]; rfl
    · rw [y12]; rfl
    · unfold numbers; rw [y12]; rfl
    · rw [y15]; rfl
    · exact show b.layout.static_mode = false by assumption
  refine ⟨⟨⟨i1,?_,⟨i3,i6⟩,?_,?_,?_,?_,⟨0#u32,?_,rfl⟩,?_⟩,⟨m1.1,m1.2,?_⟩,⟨_,c1,.executable false⟩,
    ⟨_,output,?_⟩,?_,?_,?_,l1,l2,?_,⟨z3,z4,z5,by simp [z6]; rfl⟩,⟨l6,nofun⟩,more⟩,⟨?_,?_,?_,?_⟩,?_,?_,
      by simpa [z7,z8] using short,by simpa [lengths,c9,y5,y6,y7,y8,y9,z19,y10,l8,y11,z27,y12,y13] using short⟩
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
  · simp only [finishing,c1,c4,c5,c6,c7,c8,c13,c14,l5,l7,l8,l10,y11,y13,p1]; rfl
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

/-- What `build_elf_args` takes over from the settings that `More` and `finishing` compare. -/
structure Kept (b : Bald σ) (elf : bald_args_elf.ElfArgs (σ := σ)) : Prop where
  exports : elf.linking.export_dynamic = b.link.args.export_dynamic
  unique : elf.linking.gnu_unique = b.link.args.gnu_unique
  commons : elf.linking.fortran_common = b.link.args.fortran_common
  root : elf.linking.sysroot = b.link.args.sysroot
  fini : elf.linking.fini = b.link.args.fini
  overlooked : elf.linking.ignore_unresolved = b.link.args.ignore_unresolved
  flags : elf.linking.z_flags = b.link.z.flags
  tags : elf.dynamic.legacy_rpath = b.dynamic.args.legacy_rpath
  strict : elf.dynamic.no_undefined_version = b.dynamic.args.no_undefined_version
  hash : elf.layout.hash_style = b.layout.args.hash_style
  compression : elf.layout.compress_debug = b.layout.args.compress_debug
  orphans : elf.linking.orphan_handling = b.link.args.orphan_handling
  binds : elf.dynamic.bsymbolic = b.dynamic.args.bsymbolic
  audit : elf.dynamic.audit = b.dynamic.args.audit
  depaudit : elf.dynamic.depaudit = b.dynamic.args.depaudit
  filter : elf.dynamic.filter = b.dynamic.args.filter
  auxiliary : elf.dynamic.auxiliary = b.dynamic.args.auxiliary
  required : elf.dynamic.require_defined = b.dynamic.args.require_defined
  wrap : elf.dynamic.wrap = b.dynamic.args.wrap
  folds : elf.layout.print_icf_sections = b.layout.args.print_icf_sections
  unfolded : elf.layout.keep_unique = b.layout.args.keep_unique
  relax : elf.optimization.relax = b.optimization.args.relax
  relocations : elf.optimization.emit_relocs = b.optimization.args.emit_relocs
  machine : elf.optimization.emulation = b.optimization.args.emulation

/-- `build_elf_args` hands on what the options said. It cannot fail, and changes
only the search index of the unwind records, for an incremental link. RELRO also needs the ordinary memory layout. -/
theorem builds {t : State} {b : Bald σ} (h : Carries t b) (states : bald_args_build_elf.ElfBuildStates (σ := σ))
    (same : states.elf_layout = b.layout ∧ states.elf_link = b.link ∧ states.elf_dynamic = b.dynamic ∧
      states.optimization = b.optimization)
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
      (if t.dynamicLinker then ∀ x, t.job.loading.interpreter = some x → elf.layout.dynamic_linker = x
        else elf.layout.dynamic_linker = "") ∧ Kept b elf := by
  obtain ⟨build,lld,layout,link,dynamic,diagnostics,script,_⟩ := states
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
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
    (if t.dynamicLinker then ∀ x, t.job.loading.interpreter = some x → elf.layout.dynamic_linker = x
      else elf.layout.dynamic_linker = "") ∧ Kept b elf
  suffices ∃ r, bald_args_build_elf.build_elf_args ⟨build,lld,b.layout,b.link,b.dynamic,diagnostics,script,b.optimization⟩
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
  refine past ?_ fun symbolic binds => ?_
  · split <;> exact ⟨_,rfl⟩
  have binds : symbolic.1 = b.dynamic.args.bsymbolic := by
    split at binds <;> rename_i e <;> simp only [ok.injEq] at binds <;> rw [← binds,e]
  refine past ?_ fun data _ => ?_
  · split <;> exact ⟨_,rfl⟩
  simp only [r0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine past ?_ fun optimize _ => ?_
  · cases b.optimization.opt_level <;> simp [core.option.Option.is_some_and,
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
  refine ⟨_,rfl,_,rfl,rfl,rfl,?_,rfl,forced,rfl,rfl,?_,fun normal order => ?_,given,path,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,binds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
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

/-- The kind that Bald settles on is the reference's, which calls an object file an executable. -/
def same (j : Job) : bald_args_elf.OutputKind → Prop
  | .Executable => j.kind = .executable ∧ j.finish.relocatable = false
  | .Pie => j.kind = .pie ∧ j.finish.relocatable = false
  | .Shared => j.kind = .shared ∧ j.finish.relocatable = false
  | .Relocatable => j.finish.relocatable = true

theorem settles {t : State} {b : Bald σ} (h : Carries t b) (macho : Bool) :
    ∃ k, bald_args_output_mode.OutputMode.resolve b.common.mode macho = ok (.Ok k) ∧ same t.job k := by
  obtain ⟨g,mode,kind⟩ := h.kind
  have whole : t.job.finish.relocatable = partly b.common.mode := by rw [h.finish]; rfl
  rw [mode] at whole ⊢
  generalize q : t.job.kind = k at kind
  cases kind
  · exact ⟨.Executable,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],q,whole⟩
  · exact ⟨.Pie,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],q,whole⟩
  · exact ⟨.Shared,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],q,whole⟩
  · exact ⟨.Relocatable,by simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind],whole⟩

/-- With `-static` before every input, Bald refuses each shared library, even after `-Bdynamic`. So does the reference
then (`Options.fixed`). `builds` gives `mode`, `given` and `path`, and `finish_job` says that the last step keeps `fixed`. -/
theorem archives {t : State} {b : Bald σ} (h : Carries t b) {args : bald_args_elf.LinkArgs (σ := σ)}
    (shared : bald_args_output_mode.OutputMode.shared b.common.mode = ok args.common.shared)
    (static : bald_args_output_mode.static_output args = ok true)
    (mode : args.elf.linking.static_mode = b.layout.static_mode)
    (given : args.elf.layout.dynamic_linker_given = t.job.loading.interpreter.isSome)
    (path : t.dynamicLinker = false → args.elf.layout.dynamic_linker = "") : CommandPlain.fixed t = true := by
  have parts : args.elf.linking.static_mode = true ∧ args.common.shared = false ∧
      args.elf.layout.dynamic_linker_given = false ∧ args.elf.layout.dynamic_linker ≠ "" := by
    unfold bald_args_output_mode.static_output at static
    refine ⟨?_,?_,?_,?_⟩
    · cases e : args.elf.linking.static_mode
      · simp [e] at static
      · rfl
    · cases e : args.common.shared
      · rfl
      · simp [e] at static
    · cases e : args.elf.layout.dynamic_linker_given
      · rfl
      · simp [e] at static
    · intro e
      simp only [e,alloc.string.String.is_empty,bind_ok] at static
      (repeat' split at static) <;> simp at static
  obtain ⟨leads,apart,no,full⟩ := parts
  have nobody : t.job.loading.interpreter = none := by simpa [no] using given.symm
  have linker : t.dynamicLinker = true := by
    cases e : t.dynamicLinker
    · exact (full (path e)).elim
    · rfl
  have leading : t.leading = true := by rw [← h.more.leading,← mode,leads]
  obtain ⟨g,which,kind⟩ := h.kind
  rw [which,apart] at shared
  have other : t.job.kind ≠ .shared := by
    intro q
    rw [q] at kind
    cases kind
    simp [bald_args_output_mode.OutputMode.shared,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,
      bald_args_elf.OutputKind.is_relocatable] at shared
  simp [CommandPlain.fixed,leading,linker,nobody,other,h.more.flavor]

/-- What `words::read` returns if it read all of the line. -/
def ReadAll (line : Slice Str) (b b' : Bald σ) : Prop := ∃ n, n.val = line.val.length ∧
  bald_args_plain.words.read line b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization =
    ok (n,b'.input,b'.common,b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho,b'.optimization)

/-- **The stage.** Bald reads each covered command line that the reference
accepts to its end. Every list of inputs, setting and
option below then says the same as the reference's job, and no group is open. -/
theorem command {raw words : List String} (spelled : CommandSpelled.Spelled raw words) {line : Slice Str}
    (texts : List.Forall₂ Text line.val raw)
    {t : State} (accepted : parse defaults words = .ok t) (short : words.length ≤ U32.max)
    {b : Bald σ} (start : Default b) :
    ∃ b', ReadAll line b b' ∧ Carries t b' ∧ t.groups = [] ∧
      ∃ k, bald_args_output_mode.OutputMode.resolve b'.common.mode false = ok (.Ok k) ∧ same t.job k := by
  obtain ⟨carries,spare⟩ := starts start short
  obtain ⟨b',n,run,all,h,closed⟩ := CommandTaken.read_all spelled texts accepted carries spare
  exact ⟨b',⟨n,all,run⟩,h,closed,settles h false⟩

open LinkReference.Command (interpret absent)
open CoreLink (Files Snapshot)

/-- Bald's options as the later stages see them. The driver turns the first
state of the entry into `_start`. An object file keeps its relocations without `--emit-relocs`. -/
def settings (b : Bald σ) (words : List String) : BaldStage.Settings where
  entry := match b.common.args.entry with
    | .CommandLine x => x.toUTF8.data.toList.map UInt8.toNat
    | _ => LinkReserved.ascii "_start"
  forced := b.dynamic.args.undefined.val.map fun v => v.val.map (·.val)
  defined := numbers b
  gc := b.layout.args.gc_sections
  index := b.layout.args.eh_frame_hdr
  finish := CommandPlain.finished (finishing b)
  words := words

theorem symbol_bytes {x : String} {n : LinkObjects.SymbolName} (h : symbol x = .ok n) :
    x.toUTF8.data.toList.map UInt8.toNat = n.bytes := by
  unfold symbol at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h

/-- The directory in place of `/`. -/
def root (b : Bald σ) : String := match b.link.args.sysroot with
  | none => ""
  | some p => if named p == "/" then "" else named p

theorem root_same {b : Bald σ} {w : String} (h : Rooted b.link.args.sysroot w) : w = root b := by
  unfold Rooted at h
  unfold root
  split at h
  · rename_i e; rw [e]; exact h
  · rename_i e
    obtain ⟨v,⟨a,text,rfl⟩,rfl⟩ := h
    rw [e]
    simp only [named_text text]

/-- The machine of `-m`, or else x86-64. -/
def wanted (b : Bald σ) : SystemLink.Machine :=
  ((b.optimization.args.emulation.map CommandOptions.code).bind SystemLink.Machine.ofCode).getD .x86

/-- Where both programs look for libraries: the directories of the command, then the usual ones of the target. -/
def searched (b : Bald σ) (dirs : List String) : List String :=
  (dirs ++ if b.common.information.no_standard_libraries then [] else
    standardDirs (wanted b)).map (LinkReference.ScriptSource.rooted (root b))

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
      Path b'.common.args.output s.job.output ∧ s.job.sysroot = root b' ∧ s.job.searchDirs = searched b' s.job.dirs ∧
      s.job.wanted = wanted b' := by
  have steps : (interpret args : Snapshot State).run files =
      ((CoreLink.Command.expand .gnu 16 args : Snapshot _).run files >>= fun w =>
        (CoreLink.Disk.lift (parse defaults w >>= State.finish) : Snapshot State).run files >>= fun s =>
          (absent s.separate : Snapshot Unit).run files >>= fun _ => .ok s) := rfl
  rw [steps,expanded] at accepted
  have whole : parse defaults raw >>= State.finish = .ok s := by
    obtain ⟨_,word,accepted⟩ := then_ok accepted
    cases word
    obtain ⟨u,accepted,rest⟩ := then_ok accepted
    obtain ⟨_,_,same⟩ := then_ok rest
    cases same
    cases e : parse defaults raw >>= State.finish with
    | error => rw [e] at accepted; cases accepted
    | ok => rw [e] at accepted; cases accepted; rfl
  rw [CommandSpelled.same_line spelled] at whole
  obtain ⟨t,parsed,finished⟩ := then_ok whole
  have covered := CommandSpelled.covered spelled
  have plain := CommandPlain.plain covered parsed CommandPlain.start_plain
  obtain ⟨⟨_,_,same⟩,_⟩ := CommandPlain.finish_job finished
  obtain ⟨b',run,h,closed,_⟩ := command spelled texts parsed short start
  have items := h.inputs.items
  have shut : t.lib = false := outside h.inputs closed
  rw [closed,shut] at items
  have wanted : t.job.wanted = wanted b' := by
    unfold Job.wanted BaldStageCommand.wanted
    rw [h.more.machine]
  refine ⟨b',_,run,?_,by rw [same]; exact items,by rw [same]; exact h.dirs,by rw [same]; exact h.output,by rw [same]; exact root_same h.more.root,?_,
    by rw [same]; exact wanted⟩
  rotate_left
  · rw [same]
    unfold Job.searchDirs Job.wanted searched BaldStageCommand.wanted
    simp only [root_same h.more.root,h.more.machine,h.more.standard]
    cases b'.common.information.no_standard_libraries <;> rfl
  rw [same]
  refine ⟨?_,?_,?_,h.gc,h.header,?_⟩
  · have e := h.entry
    unfold Start at e
    split at e
    · obtain ⟨x,e,sym⟩ := e
      simp only [settings,e]
      exact symbol_bytes sym
    · rename_i no
      simp only [settings,e,plain (by simpa using no)]
      rfl
  · have f := h.forced
    simp only [settings]
    generalize b'.dynamic.args.undefined.val = ours at f ⊢
    generalize t.job.options.forced = theirs at f ⊢
    clear * - f
    induction f with
    | nil => rfl
    | cons a _ ih => simp only [List.map_cons,ih]; exact congrArg (· :: _) a
  · exact h.more.assigned.symm
  · exact congrArg CommandPlain.finished h.finish.symm

#print axioms command
#print axioms options
#print axioms builds
#print axioms settles
#print axioms archives
end BaldStageCommand
