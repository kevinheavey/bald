import CommandAsked
import CommandSettle

/-! The options in `LinkArgs`, which the driver hands to the later stages. `CommandAsked.asked` reads them from the state of the parser,
and `build_elf_args` moves them from there. `told` reads them again, in the words of the example `show_options`, whose output
[the test](../argument_stage.py) compares with the Lean linker. -/
open Aeneas Aeneas.Std Result
open bald_args CommandOptions CommandAsked
open SystemLink.Stages (Settings)
open LinkReference.Command (State)
open bald_args_unresolved bald_args_elf_formats.relocation_packing
namespace CommandHanded
variable {σ : Type} [Foreign σ]

/-- A command without `--unresolved-symbols=ignore-all` and the like stops at an undefined name, unless this is only a warning. -/
def fails (a : bald_args_elf.LinkArgs (σ := σ)) : Bool := match a.elf.linking.undef_action with
  | .Fail => true
  | .Warn => a.common.fatal_warnings && !a.common.no_warnings
  | .ReportOnly => false

/-- The options that decide what the output means. `data` says whether the list of names exports all data. -/
def told (a : bald_args_elf.LinkArgs (σ := σ)) (data : Bool) : Result Settings := do
  let objects ← bald_args_elf.Unresolved.checks_object_undefined a.elf.linking.unresolved a.elf.output_kind a.elf.linking.no_undefined
  let libraries ← bald_args_elf.Unresolved.checks_shlib_undefined a.elf.linking.unresolved a.elf.output_kind a.elf.linking.allow_shlib_undefined
    a.elf.linking.report_shlib_undefined
  let functions := a.elf.dynamic.bsymbolic matches .Functions | .NonWeakFunctions
  ok {
    kind := match a.elf.output_kind with
      | .Shared => .shared
      | .Pie => .pie
      | _ => .exec
    loader := if a.elf.layout.dynamic_linker_given then some a.elf.layout.dynamic_linker else none
    soname := a.common.soname.map CoreLink.named
    entry := match a.common.entry with
      | .CommandLine x => some (CoreLink.named x)
      | _ => none
    init := CoreLink.named (a.common.init.getD "_init")
    fini := CoreLink.named (a.elf.linking.fini.getD "_fini")
    undefined := a.elf.dynamic.undefined.val.map fun v => CoreLink.ofLetters (v.val.map (·.val))
    required := a.elf.dynamic.require_defined.val.map CoreLink.named
    paths := a.common.rpath.val
    newTags := !a.elf.dynamic.legacy_rpath
    now := a.elf.layout.now
    relro := a.elf.layout.relro
    packed := a.elf.layout.pack_relative_relocs
    gnuHash := style a.elf.layout.hash_style != .sysv
    sysvHash := style a.elf.layout.hash_style != .gnu
    -- Bald adds the table to an incremental link on its own.
    frameHeader := a.elf.layout.eh_frame_hdr && !a.elf.layout.eh_frame_hdr_implied
    buildId := (a.elf.layout.build_id.bind fun id => identity (.Selected id)).map (·.size)
    gc := a.elf.layout.gc_sections
    exportDynamic := a.elf.linking.export_dynamic
    keepExported := a.elf.linking.gc_keep_exported
    -- If the command names what stays open to other modules, the flag for data is off, and all other names are bound.
    binding := if a.elf.dynamic.dynamic_list_symbolic then .all else match a.elf.dynamic.bsymbolic with
      | .Off => .none
      | .All => .all
      | .Functions => if a.elf.dynamic.dynamic_data then .functions else .all
      | .NonWeak => .nonWeak
      | .NonWeakFunctions => if a.elf.dynamic.dynamic_data then .nonWeakFunctions else .nonWeak
    exportData := if functions then data else a.elf.dynamic.dynamic_data
    strictVersions := a.elf.dynamic.no_undefined_version
    checksObjects := fails a && objects
    checksLibraries := fails a && libraries
    stackCode := a.elf.layout.execstack
    page := (a.elf.layout.max_page_size.map UScalar.val).getD 4096
    flags1 := a.elf.linking.z_flags.dt_flags_1.val
    origin := a.elf.linking.z_flags.dt_flags.val == 1
    tags := a.elf.dynamic.audit.val.map (0x6ffffefc,·) ++ a.elf.dynamic.depaudit.val.map (0x6ffffefb,·) ++
      a.elf.dynamic.filter.val.map (0x7fffffff,·) ++ a.elf.dynamic.auxiliary.val.map (0x7ffffffd,·)
    stack := (a.elf.linking.z_flags.stack_size.map UScalar.val).getD 0
    ibt := a.elf.linking.z_flags.cet.ibt
    shstk := a.elf.linking.z_flags.cet.shstk
    base := a.common.image_base.map UScalar.val
    copies := !a.elf.linking.z_flags.no_copy_reloc
    weakNull := a.elf.linking.z_flags.symbols.dynamic_undefined_weak == some false
    retpoline := a.elf.linking.z_flags.cet.retpoline_plt
    multiple := a.common.allow_multiple_def || a.common.no_warnings
    unique := a.elf.linking.gnu_unique
    lone := a.elf.linking.z_flags.gnu_flags_1.val % 2 == 1
    values := a.elf.dynamic.defsyms.val.map fun d => (CoreLink.named d.1,(d.2.val : Int))
    aliases := a.elf.dynamic.defsym_aliases.val.map fun d => (CoreLink.named d.1,CoreLink.named d.2)
    ignored := a.elf.linking.ignore_unresolved.val.map CoreLink.named
    wraps := a.elf.dynamic.wrap.val
    excluded := a.elf.dynamic.exclude_libs.val
    order := sorted a.elf.layout.section_order }

/-! ## What `build_elf_args` makes -/

/-- What it computes for the options in `told`, and what it only moves. -/
structure Handed (s : bald_args_build_elf.ElfBuildStates (σ := σ)) (kind : bald_args_elf.OutputKind) (left : Bool)
    (elf : bald_args_elf.ElfArgs (σ := σ)) : Prop where
  kind_ : elf.output_kind = kind
  permits : bald_args_z_loader.stack_permission s.elf_link.z = ok elf.layout.execstack
  relro : s.elf_layout.args.magic = .Normal → s.elf_layout.args.control.section_order.val = [] → elf.layout.relro = s.elf_link.z.relro
  relative : ∃ r, PackingFormat.resolve s.elf_link.z.packing_format s.elf_link.z.pack_relative_relocs = ok (.Ok r) ∧
    ResolvedPacking.relr r = ok elf.layout.pack_relative_relocs
  acts : DiagnosticPolicy.action s.elf_link.unresolved_diagnostics s.lld = ok elf.linking.undef_action
  policy : ∃ p l, UnresolvedPolicy.resolve s.elf_link.z.unresolved left = ok p ∧ ResolvedPolicy.mode p = ok elf.linking.unresolved ∧
    ResolvedPolicy.no_undefined p = ok elf.linking.no_undefined ∧ ResolvedPolicy.libraries p = ok l ∧
    Preference.Insts.CoreCmpPartialEqPreference.eq l .Ignore = ok elf.linking.allow_shlib_undefined ∧
    Preference.Insts.CoreCmpPartialEqPreference.eq l .Report = ok elf.linking.report_shlib_undefined
  header : (elf.layout.eh_frame_hdr && !elf.layout.eh_frame_hdr_implied) = s.elf_layout.args.eh_frame_hdr
  data : elf.dynamic.dynamic_data = (s.elf_dynamic.args.dynamic_data ||
    (s.elf_dynamic.args.bsymbolic matches .Functions | .NonWeakFunctions) && !s.elf_dynamic.dynamic_list_explicit)
  layout : elf.layout = {s.elf_layout.args with
    execstack := elf.layout.execstack, relro := elf.layout.relro, eh_frame_hdr := elf.layout.eh_frame_hdr
    eh_frame_hdr_implied := elf.layout.eh_frame_hdr_implied, pack_relative_relocs := elf.layout.pack_relative_relocs
    pack_relative_relocs_glibc := elf.layout.pack_relative_relocs_glibc, android_packed_relocs := elf.layout.android_packed_relocs
    control := elf.layout.control, no_section_headers := s.elf_link.z.no_section_headers, build_id := s.build_id
    now := s.elf_link.z.now, mark_plt := s.elf_link.z.mark_plt, max_page_size := s.elf_link.z.max_page_size}
  linking : elf.linking = {s.elf_link.args with
    standard_library_dirs := elf.linking.standard_library_dirs, no_standard_libraries := elf.linking.no_standard_libraries
    late_static := elf.linking.late_static, late_as_needed := elf.linking.late_as_needed, undef_action := elf.linking.undef_action
    noinhibit_exec := elf.linking.noinhibit_exec, allow_shlib_undefined := elf.linking.allow_shlib_undefined
    report_shlib_undefined := elf.linking.report_shlib_undefined, no_undefined := elf.linking.no_undefined
    unresolved := elf.linking.unresolved, static_mode := s.elf_layout.static_mode, z_flags := s.elf_link.z.flags}
  dynamic : elf.dynamic = {s.elf_dynamic.args with
    dynamic_list := elf.dynamic.dynamic_list, dynamic_data := elf.dynamic.dynamic_data, aux_hash := elf.dynamic.aux_hash}

theorem handed {s : bald_args_build_elf.ElfBuildStates (σ := σ)} (known : ∀ m, s.elf_link.z.packing_format ≠ .Invalid m)
    (kind : bald_args_elf.OutputKind) (left : Bool) (debug hash dirs) (static needed : Bool) :
    ∃ elf, bald_args_build_elf.build_elf_args s (kind,left) debug hash dirs static needed = ok (.Ok elf) ∧ Handed s kind left elf := by
  obtain ⟨build,lld,layout,link,dynamic,diagnostics,script,opt⟩ := s
  obtain ⟨u,u0⟩ := BaldStageCommand.action link.unresolved_diagnostics lld
  obtain ⟨r,r0⟩ := BaldStageCommand.packing known link.z.pack_relative_relocs
  obtain ⟨x,y,z,x0,y0,z0⟩ := BaldStageCommand.packed r
  unfold bald_args_build_elf.build_elf_args
  suffices ∃ r, bald_args_build_elf.build_elf_args ⟨build,lld,layout,link,dynamic,diagnostics,script,opt⟩
      (kind,left) debug hash dirs static needed = ok r ∧ ∃ elf, r = .Ok elf ∧ Handed ⟨build,lld,layout,link,dynamic,diagnostics,script,opt⟩ kind left elf by
    obtain ⟨_,e,elf,rfl,rest⟩ := this
    exact ⟨elf,e,rest⟩
  unfold bald_args_build_elf.build_elf_args
  refine BaldStageCommand.past (BaldStageCommand.policy _ _) fun p p0 => ?_
  obtain ⟨m,m0⟩ := BaldStageCommand.undefined_mode p
  obtain ⟨n,n0⟩ := BaldStageCommand.no_undefined p
  refine BaldStageCommand.past ?_ fun linker _ => ?_
  · split <;> exact ⟨_,rfl⟩
  refine BaldStageCommand.past ?_ fun nmagic _ => ?_
  · split <;> exact ⟨_,rfl⟩
  refine BaldStageCommand.past ?_ fun relro protect => ?_
  · split
    · simp only [alloc.vec.Vec.is_empty,bind_ok]
      (repeat' split) <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  refine BaldStageCommand.past ?_ fun list _ => ?_
  · split
    · exact ⟨_,rfl⟩
    · simp only [bald_version_script.DynamicList.set_explicit_input,bind_ok]
      exact ⟨_,rfl⟩
  refine BaldStageCommand.past ?_ fun symbolic binds => ?_
  · split <;> exact ⟨_,rfl⟩
  have binds : symbolic.1 = dynamic.args.bsymbolic ∧ symbolic.2 = (dynamic.args.bsymbolic matches .Functions | .NonWeakFunctions) := by
    split at binds <;> rename_i e <;> simp only [ok.injEq] at binds <;> rw [← binds,e] <;> exact ⟨rfl,rfl⟩
  refine BaldStageCommand.past ?_ fun data opens => ?_
  · split <;> exact ⟨_,rfl⟩
  simp only [r0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine BaldStageCommand.past ?_ fun optimize _ => ?_
  · cases opt.opt_level <;> simp [core.option.Option.is_some_and,
      bald_args_build_elf.build_elf_args.closure_1.Insts.CoreOpsFunctionFnOnceTupleU8Bool.call_once]
  refine BaldStageCommand.past ?_ fun held kept => ?_
  · unfold bald_args_z_loader.stack_permission
    split
    · rcases link.z.execstack with _ | _ | _ <;> simp [core.cmp.impls.PartialEqBool.eq]
    · exact ⟨_,rfl⟩
  refine BaldStageCommand.past ?_ fun header index => ?_
  · (repeat' split) <;> first | exact ⟨_,rfl⟩ | (cases kind <;> exact ⟨_,bind_ok _ _⟩)
  simp only [x0,y0,z0,bind_ok]
  refine BaldStageCommand.past ?_ fun library _ => ?_
  · split <;> exact ⟨_,rfl⟩
  obtain ⟨l,l0⟩ : ∃ l, ResolvedPolicy.libraries p = ok l := ⟨_,rfl⟩
  obtain ⟨i,i0⟩ : ∃ i, Preference.Insts.CoreCmpPartialEqPreference.eq l .Ignore = ok i := ⟨_,rfl⟩
  obtain ⟨j,j0⟩ : ∃ j, Preference.Insts.CoreCmpPartialEqPreference.eq l .Report = ok j := ⟨_,rfl⟩
  simp only [u0,bind_ok,DiagnosticPolicy.retains_output,l0,i0,j0,n0,m0]
  refine BaldStageCommand.past ?_ fun sections _ => ?_
  · cases script.script_sections <;> simp [core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleTArc.call_once,alloc.rcs.arc.Arc.new]
  simp only [lift,bind_ok]
  refine ⟨_,rfl,_,rfl,{
    kind_ := rfl, permits := kept, relative := ⟨r,r0,x0⟩, acts := u0, policy := ⟨p,l,p0,m0,n0,l0,i0,j0⟩
    layout := rfl, linking := rfl, dynamic := by rw [binds.1]
    relro := fun normal order => ?_, header := ?_, data := ?_}⟩
  · change relro = _
    clear * - protect normal order
    cases e : link.z.relro <;>
      simp_all [alloc.vec.Vec.is_empty,bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq]
  · change (header && !!layout.args.eh_frame_hdr) = layout.args.eh_frame_hdr
    replace index := index.symm
    clear * - index
    cases asked : layout.args.eh_frame_hdr
    · simp
    · simpa [asked] using index
  · change (dynamic.args.dynamic_data || data) = _
    congr 1
    rw [← binds.2]
    clear * - opens
    cases e : symbolic.2 <;> simp_all

/-! ## The way from the parser's state -/

/-- The parts of the state that `told` reads and `finish_parse` only moves. It fills in others: the starts of sections for `-Ttext`, the
script for `--version-script`, whether a later link can patch the output. So this can't say that the arguments stay the same. -/
structure Kept (b : Bald σ) (layout : bald_args_elf.LayoutArgs) (link : bald_args_elf.LinkingArgs) (dynamic : bald_args_elf.DynamicArgs (σ := σ)) :
    Prop where
  header : layout.eh_frame_hdr = b.layout.args.eh_frame_hdr
  magic : layout.magic = b.layout.args.magic
  order : layout.control.section_order = b.layout.args.control.section_order
  given : layout.dynamic_linker_given = b.layout.args.dynamic_linker_given
  linker : layout.dynamic_linker = b.layout.args.dynamic_linker
  hash : layout.hash_style = b.layout.args.hash_style
  sections : layout.section_order = b.layout.args.section_order
  gc : layout.gc_sections = b.layout.args.gc_sections
  fini : link.fini = b.link.args.fini
  exports : link.export_dynamic = b.link.args.export_dynamic
  exported : link.gc_keep_exported = b.link.args.gc_keep_exported
  unique : link.gnu_unique = b.link.args.gnu_unique
  ignored : link.ignore_unresolved = b.link.args.ignore_unresolved
  required : dynamic.require_defined = b.dynamic.args.require_defined
  legacy : dynamic.legacy_rpath = b.dynamic.args.legacy_rpath
  versions : dynamic.no_undefined_version = b.dynamic.args.no_undefined_version
  audit : dynamic.audit = b.dynamic.args.audit
  depaudit : dynamic.depaudit = b.dynamic.args.depaudit
  filter : dynamic.filter = b.dynamic.args.filter
  auxiliary : dynamic.auxiliary = b.dynamic.args.auxiliary
  wrap : dynamic.wrap = b.dynamic.args.wrap
  excluded : dynamic.exclude_libs = b.dynamic.args.exclude_libs
  binds : dynamic.bsymbolic = b.dynamic.args.bsymbolic
  symbolic : dynamic.dynamic_list_symbolic = b.dynamic.args.dynamic_list_symbolic
  data : dynamic.dynamic_data = b.dynamic.args.dynamic_data
  aliases : dynamic.defsym_aliases = b.dynamic.args.defsym_aliases

/-- What `finish_parse` in `bald-args` gives to `build_elf_args`, and the options that it keeps for all formats. GNU ld adds the entry point to
the undefined names (`more`). `values` holds if each `--defsym` gives a number: with others, they can become assignments of a script.
`CommandEnd.finished` proves it for commands without a script. `CommandSettle.settled` is about `defsyms` and `dynamic_list_explicit`. -/
structure Passed (b : Bald σ) (s : bald_args_build_elf.ElfBuildStates (σ := σ)) (a : bald_args_common.CommonArgs)
    (kind : bald_args_elf.OutputKind) (left data : Bool) (more : List bald_script_name.Name) : Prop where
  lld : s.lld = false
  kept : Kept b s.elf_layout.args s.elf_link.args s.elf_dynamic.args
  z : s.elf_link.z = b.link.z
  reports : s.elf_link.unresolved_diagnostics = b.link.unresolved_diagnostics
  undefined : s.elf_dynamic.args.undefined.val = b.dynamic.args.undefined.val ++ more
  values : s.elf_dynamic.args.defsyms.val = b.dynamic.args.defsyms.val ++ b.dynamic.exports.val.flatMap CommandSettle.numbers'
  explicit : s.elf_dynamic.dynamic_list_explicit = lists b
  data : data = b.dynamic.args.dynamic_data
  build : (s.build_id.bind fun id => identity (.Selected id)) = identity b.layout.build_id
  kind : ∃ macho, bald_args_output_mode.OutputMode.resolve b.common.mode macho = ok (.Ok kind)
  left : left = (shared b.common.mode && !isShared b.common.mode)
  soname : a.soname = b.common.args.soname
  entry : a.entry = b.common.args.entry
  init : a.init = b.common.args.init
  paths : a.rpath = b.common.args.rpath
  base : a.image_base = b.common.args.image_base
  fatal : a.fatal_warnings = b.common.args.fatal_warnings
  hidden : a.no_warnings = b.common.args.no_warnings
  multiple : a.allow_multiple_def = !(b.link.z.multiple_definitions matches .Reject)

/-- Two preferences are the same. -/
def agree : Preference → Preference → Bool
  | .Inherit,.Inherit | .Report,.Report | .Ignore,.Ignore => true
  | _,_ => false

theorem agree_eq (x y : Preference) : Preference.Insts.CoreCmpPartialEqPreference.eq x y = ok (agree x y) := by
  cases x <;> cases y <;> simp [Preference.Insts.CoreCmpPartialEqPreference.eq,agree,Discriminant.read_discriminant,
    Preference.read_discriminant]

theorem value {α : Type} {m : Result α} {x y : α} (h : m = ok y) (e : m = ok x) : x = y := by
  rw [h] at e; simpa using e.symm

/-- `LinkArgs` say about undefined names what the state of the parser says. -/
theorem checks {b : Bald σ} {s : bald_args_build_elf.ElfBuildStates (σ := σ)} {a} {kind} {left data more} {elf : bald_args_elf.ElfArgs (σ := σ)}
    {w} (settled : Settled b w) (gnu : ∃ g, b.common.mode = .Gnu g) (whole : partly b.common.mode = false) (p : Passed b s a kind left data more) (m : Handed s kind left elf) :
    ∃ objects libraries,
      bald_args_elf.Unresolved.checks_object_undefined elf.linking.unresolved elf.output_kind elf.linking.no_undefined = ok objects ∧
      bald_args_elf.Unresolved.checks_shlib_undefined elf.linking.unresolved elf.output_kind elf.linking.allow_shlib_undefined
        elf.linking.report_shlib_undefined = ok libraries ∧
      (fails ⟨a,elf⟩ && objects) = (asked b).checksObjects ∧ (fails ⟨a,elf⟩ && libraries) = (asked b).checksLibraries := by
  have acts : fails ⟨a,elf⟩ = strict b := by
    have acts := m.acts
    have keep := settled.2.2.2.1
    rw [p.lld,p.reports] at acts
    unfold fails strict
    simp only [p.fatal,p.hidden]
    generalize elf.linking.undef_action = act at acts ⊢
    generalize b.link.unresolved_diagnostics = d at acts keep ⊢
    obtain ⟨severity,kept⟩ := d
    obtain rfl : kept = b.common.args.no_warnings := keep
    generalize b.common.args.no_warnings = quiet at acts ⊢
    cases quiet <;> cases severity <;> simp [DiagnosticPolicy.action] at acts <;> subst acts <;> cases b.common.args.fatal_warnings <;> rfl
  obtain ⟨u,l,r0,r1,r2,r3,r4,r5⟩ := m.policy
  rw [p.z] at r0
  rw [acts,m.kind_]
  obtain ⟨macho,resolved⟩ := p.kind
  obtain ⟨g,mode⟩ := gnu
  have l0 := p.left
  simp only [asked]
  generalize strict b = stops
  generalize elf.linking.unresolved = u' at r1 ⊢
  generalize elf.linking.no_undefined = n' at r2 ⊢
  generalize elf.linking.allow_shlib_undefined = i' at r4 ⊢
  generalize elf.linking.report_shlib_undefined = j' at r5 ⊢
  rw [mode] at whole resolved l0 ⊢
  generalize b.link.z.unresolved = v at r0 ⊢
  clear * - r0 r1 r2 r3 r4 r5 resolved l0 whole
  subst l0
  obtain ⟨objects,library⟩ := v
  rcases g with c | c | _ | c
  · cases c <;> cases objects <;> cases library <;>
      (simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind] at resolved
       subst resolved
       simp [UnresolvedPolicy.resolve,UnresolvedPolicy.impl.libraries,UnresolvedPolicy.impl.objects,agree_eq,agree,shared,isShared] at r0
       subst r0
       simp [ResolvedPolicy.mode,ResolvedPolicy.libraries,UnresolvedPolicy.impl.libraries,agree_eq,agree,
         bald_args_elf.Unresolved.with_shlib_undefined] at r1
       subst r1
       obtain rfl := value r2 rfl
       obtain rfl := value r3 rfl
       simp [agree_eq,agree] at r4 r5
       subst r4 r5
       simp [bald_args_elf.Unresolved.checks_object_undefined,bald_args_elf.Unresolved.checks_shlib_undefined,
         bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_shared,bald_args_elf.Unresolved.ignores_shared_libs,shared,
         bald_args_elf.Unresolved.Insts.CoreCmpPartialEqUnresolved.eq,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
         Discriminant.read_discriminant,bald_args_elf.Unresolved.read_discriminant])
  · cases c <;> cases objects <;> cases library <;>
      (simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind] at resolved
       subst resolved
       simp [UnresolvedPolicy.resolve,UnresolvedPolicy.impl.libraries,UnresolvedPolicy.impl.objects,agree_eq,agree,shared,isShared] at r0
       subst r0
       simp [ResolvedPolicy.mode,ResolvedPolicy.libraries,UnresolvedPolicy.impl.libraries,agree_eq,agree,
         bald_args_elf.Unresolved.with_shlib_undefined] at r1
       subst r1
       obtain rfl := value r2 rfl
       obtain rfl := value r3 rfl
       simp [agree_eq,agree] at r4 r5
       subst r4 r5
       simp [bald_args_elf.Unresolved.checks_object_undefined,bald_args_elf.Unresolved.checks_shlib_undefined,
         bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_shared,bald_args_elf.Unresolved.ignores_shared_libs,shared,
         bald_args_elf.Unresolved.Insts.CoreCmpPartialEqUnresolved.eq,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
         Discriminant.read_discriminant,bald_args_elf.Unresolved.read_discriminant])
  · cases objects <;> cases library <;>
      (simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind] at resolved
       subst resolved
       obtain rfl := value r0 rfl
       simp [ResolvedPolicy.mode,ResolvedPolicy.libraries,UnresolvedPolicy.impl.libraries,agree_eq,agree,
         bald_args_elf.Unresolved.with_shlib_undefined] at r1
       subst r1
       obtain rfl := value r2 rfl
       obtain rfl := value r3 rfl
       simp [agree_eq,agree] at r4 r5
       subst r4 r5
       simp [bald_args_elf.Unresolved.checks_object_undefined,bald_args_elf.Unresolved.checks_shlib_undefined,
         bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_shared,bald_args_elf.Unresolved.ignores_shared_libs,shared,
         bald_args_elf.Unresolved.Insts.CoreCmpPartialEqUnresolved.eq,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
         Discriminant.read_discriminant,bald_args_elf.Unresolved.read_discriminant])
  · cases whole

/-- **`LinkArgs` keep the options that the state of the parser asks for.** Only the entry point can be new among the undefined names. -/
theorem told_same {t : State} {b : Bald σ} (h : Carries t b) (paged : t.job.loading.magic = .demand) (whole : partly b.common.mode = false)
    {s : bald_args_build_elf.ElfBuildStates (σ := σ)} {a} {kind} {left data more} {elf : bald_args_elf.ElfArgs (σ := σ)}
    (p : Passed b s a kind left data more) (m : Handed s kind left elf) :
    told ⟨a,elf⟩ data = ok {asked b with
      undefined := (asked b).undefined ++ more.map fun v => CoreLink.ofLetters (v.val.map (·.val))} := by
  have settled := h.more.settled
  rw [paged] at settled
  obtain ⟨g,mode,_⟩ := h.kind
  obtain ⟨objects,libraries,o0,l0,checks1,checks2⟩ := checks settled ⟨g,mode⟩ whole p m
  obtain ⟨magic,order,needed,_,listed,none_,free⟩ := settled
  have same := p.kept
  -- What only moves.
  have layout := m.layout
  have linking := m.linking
  have dynamic := m.dynamic
  rw [p.z] at layout linking
  have relro := m.relro
  rw [p.z] at relro
  have relro := relro (same.magic.trans (magic whole)) (by rw [same.order]; exact order)
  have header := m.header
  rw [same.header] at header
  have permits := m.permits
  rw [p.z] at permits
  have permits : elf.layout.execstack = b.link.z.execstack := by
    unfold bald_args_z_loader.stack_permission at permits
    simpa [needed] using permits.symm
  obtain ⟨r,r0,r1⟩ := m.relative
  rw [p.z] at r0
  have packed : elf.layout.pack_relative_relocs = (relative b.link.z.packing_format || b.link.z.pack_relative_relocs) := by
    have known := h.elf.2.2
    clear * - r0 r1 known
    generalize b.link.z.packing_format = f at *
    generalize b.link.z.pack_relative_relocs = glibc at *
    cases glibc <;> cases f <;> first
      | exact absurd rfl (known _)
      | (simp [PackingFormat.resolve] at r0
         subst r0
         simp [ResolvedPacking.relr] at r1
         simp [← r1,relative])
  have opens := m.data
  rw [same.data,same.binds,p.explicit] at opens
  have kind_ : (match elf.output_kind with
      | .Shared => SystemLink.Output.shared
      | .Pie => .pie
      | _ => .exec) = (asked b).kind := by
    obtain ⟨macho,resolved⟩ := p.kind
    rw [m.kind_]
    simp only [asked]
    rw [mode] at whole resolved ⊢
    clear * - resolved whole
    rcases g with c | c | _ | c <;>
      simp [bald_args_output_mode.OutputMode.resolve,bald_args_output_mode.Gnu.kind,partly] at resolved whole <;> subst resolved <;> rfl
  have binds : elf.dynamic.bsymbolic = b.dynamic.args.bsymbolic := by rw [dynamic]; exact same.binds
  have symbolic : elf.dynamic.dynamic_list_symbolic = b.dynamic.args.dynamic_list_symbolic := by rw [dynamic]; exact same.symbolic
  -- A list that names something turns the flag for data off.
  have bound : (if b.dynamic.args.dynamic_list_symbolic then SystemLink.Symbolic.all else match b.dynamic.args.bsymbolic with
      | .Off => .none
      | .All => .all
      | .Functions => if elf.dynamic.dynamic_data then .functions else .all
      | .NonWeak => .nonWeak
      | .NonWeakFunctions => if elf.dynamic.dynamic_data then .nonWeakFunctions else .nonWeak) = (asked b).binding := by
    simp only [asked,opens]
    clear * - listed
    cases e : b.dynamic.args.dynamic_list_symbolic
    · have off : b.dynamic.args.dynamic_data = false := by simpa [e] using listed
      rw [off]
      cases b.dynamic.args.bsymbolic <;> cases lists b <;> rfl
    · rfl
  have exports : (if (elf.dynamic.bsymbolic matches .Functions | .NonWeakFunctions) then data else elf.dynamic.dynamic_data) =
      b.dynamic.args.dynamic_data := by
    rw [binds,opens,p.data]
    cases b.dynamic.args.bsymbolic <;> simp
  have build : (elf.layout.build_id.bind fun id => identity (.Selected id)).map (·.size) = (asked b).buildId := by
    rw [show elf.layout.build_id = s.build_id from congrArg (·.build_id) layout,p.build]
    rfl
  have names : elf.dynamic.undefined.val.map (fun v => CoreLink.ofLetters (v.val.map (·.val))) =
      (asked b).undefined ++ more.map fun v => CoreLink.ofLetters (v.val.map (·.val)) := by
    rw [show elf.dynamic.undefined = s.elf_dynamic.args.undefined by rw [dynamic],p.undefined,List.map_append]
    rfl
  have values : elf.dynamic.defsyms.val.map (fun d => (CoreLink.named d.1,(d.2.val : Int))) = (asked b).values := by
    rw [show elf.dynamic.defsyms = s.elf_dynamic.args.defsyms by rw [dynamic],p.values,none_,List.nil_append]
    simp only [asked,List.map_flatMap]
    congr 1
    funext x
    cases x <;> rfl
  have aliases : elf.dynamic.defsym_aliases.val = [] := by rw [dynamic]; exact (congrArg (·.val) same.aliases).trans free
  have several : (a.allow_multiple_def || a.no_warnings) = (asked b).multiple := by
    rw [p.multiple,p.hidden]
    simp only [asked,h.more.multiple]
    cases b.common.args.no_warnings <;> cases t.job.loading.multiple <;> rfl
  unfold told
  simp only [o0,l0,bind_ok,checks1,checks2,kind_,build,names,values,aliases,several,relro,header,permits,packed,symbolic,exports]
  rw [binds,bound]
  rw [show elf.layout.dynamic_linker_given = b.layout.args.dynamic_linker_given by rw [layout]; exact same.given,
    show elf.layout.dynamic_linker = b.layout.args.dynamic_linker by rw [layout]; exact same.linker,
    show elf.layout.now = b.link.z.now by rw [layout],show elf.layout.hash_style = b.layout.args.hash_style by rw [layout]; exact same.hash,
    show elf.layout.section_order = b.layout.args.section_order by rw [layout]; exact same.sections,
    show elf.layout.gc_sections = b.layout.args.gc_sections by rw [layout]; exact same.gc,show elf.layout.max_page_size = b.link.z.max_page_size by rw [layout],
    show elf.linking.z_flags = b.link.z.flags by rw [linking],show elf.linking.fini = b.link.args.fini by rw [linking]; exact same.fini,
    show elf.linking.export_dynamic = b.link.args.export_dynamic by rw [linking]; exact same.exports,
    show elf.linking.gc_keep_exported = b.link.args.gc_keep_exported by rw [linking]; exact same.exported,
    show elf.linking.gnu_unique = b.link.args.gnu_unique by rw [linking]; exact same.unique,
    show elf.linking.ignore_unresolved = b.link.args.ignore_unresolved by rw [linking]; exact same.ignored,
    show elf.dynamic.require_defined = b.dynamic.args.require_defined by rw [dynamic]; exact same.required,
    show elf.dynamic.legacy_rpath = b.dynamic.args.legacy_rpath by rw [dynamic]; exact same.legacy,
    show elf.dynamic.no_undefined_version = b.dynamic.args.no_undefined_version by rw [dynamic]; exact same.versions,
    show elf.dynamic.audit = b.dynamic.args.audit by rw [dynamic]; exact same.audit,show elf.dynamic.depaudit = b.dynamic.args.depaudit by rw [dynamic]; exact same.depaudit,
    show elf.dynamic.filter = b.dynamic.args.filter by rw [dynamic]; exact same.filter,show elf.dynamic.auxiliary = b.dynamic.args.auxiliary by rw [dynamic]; exact same.auxiliary,
    show elf.dynamic.wrap = b.dynamic.args.wrap by rw [dynamic]; exact same.wrap,show elf.dynamic.exclude_libs = b.dynamic.args.exclude_libs by rw [dynamic]; exact same.excluded,
    p.soname,p.entry,p.init,p.paths,p.base]
  rfl

/-- **`LinkArgs` agree with the options of the Lean linker.** `CommandAsked.agrees` says so for the state of the parser. The driver may add the
entry point to the undefined names, by the name that the command gives or `_start`. -/
theorem told_agrees {t : State} {b : Bald σ} (h : Carries t b) (paged : t.job.loading.magic = .demand) (whole : partly b.common.mode = false)
    {s : bald_args_build_elf.ElfBuildStates (σ := σ)} {a} {kind} {left data more} {elf : bald_args_elf.ElfArgs (σ := σ)}
    (p : Passed b s a kind left data more) (m : Handed s kind left elf) {own : SystemLink.Options} {f : LinkFinish.Options}
    (agrees : (asked b).Agrees own f) (start : own.needsEntry = false → own.entry = none)
    (entry : ∀ v ∈ more, CoreLink.ofLetters (v.val.map (·.val)) = (asked b).entry.getD "_start" ∧
      ((asked b).kind = .shared → (asked b).entry.isSome = true)) :
    ∃ now, told ⟨a,elf⟩ data = ok now ∧ now.Agrees own f := by
  refine ⟨_,told_same h paged whole p m,?_⟩
  generalize asked b = s at agrees entry ⊢
  unfold Settings.Agrees Settings.conditions at agrees ⊢
  simp only [List.forall_mem_cons] at agrees ⊢
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,rest⟩ := agrees
  refine ⟨c1,c2,c3,c4,c5,c6,?_,rest⟩
  have c1 := eq_of_beq c1
  have c4 := eq_of_beq c4
  simp only [Bool.and_eq_true,List.all_eq_true] at c7 ⊢
  refine ⟨fun x m => List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp (c7.1 x m))),fun x m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact c7.2 x m
  · obtain ⟨v,here,rfl⟩ := List.mem_map.mp m
    obtain ⟨called,given⟩ := entry v here
    rw [called]
    have same : own.entry = s.entry := by
      cases needs : own.needsEntry
      · rw [start needs,c4,needs]; rfl
      · rw [c4,needs]; rfl
    rw [same,← c1]
    cases k : s.kind
    case shared =>
      obtain ⟨x,is⟩ := Option.isSome_iff_exists.mp (given k)
      simp [is]
    all_goals simp

#print axioms told_agrees
#print axioms handed
#print axioms checks
#print axioms told_same
end CommandHanded
