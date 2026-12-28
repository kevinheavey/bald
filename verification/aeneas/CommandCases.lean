import Args

/-! Run short command lines on the parser's first state. -/
open Aeneas Aeneas.Std Result
open bald_args
namespace CommandCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  function0 s := ok (.Ok (),s)
  function1 := ok ()
  function2 := ok ()
  function3 := ok ()
  function4 := ok ()

/-- Every part of the parser's state that `step` can change. -/
structure Parser where
  input : bald_args_state.InputState
  stack : alloc.vec.Vec bald_args_state.SavedInputState
  common : bald_args_state.CommonState
  layout : bald_args_state.ElfLayoutState (σ := Unit)
  link : bald_args_state.ElfLinkState
  dynamic : bald_args_state.ElfDynamicState (σ := Unit)
  macho : bald_args_macho.MachoArgs
  optimization : bald_args_state.OptimizationState

def start : Result Parser := do
  let input ← bald_args_state.InputState.Insts.CoreDefaultDefault.default
  let common ← bald_args_state.CommonState.Insts.CoreDefaultDefault.default
  let layout ← bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default
  let link ← bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default
  let dynamic ← bald_args_state.ElfDynamicState.Insts.CoreDefaultDefault.default
  let macho ← bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default
  let optimization ← bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default
  ok ⟨input,alloc.vec.Vec.new _,common,layout,link,dynamic,macho,optimization⟩

def list : core.iter.traits.iterator.Iterator (List Std.Str) Std.Str where
  next xs := ok (xs.head?,xs.tail)

def step (a : Std.Str) (rest : List Std.Str) (p : Parser) : Result (List Std.Str × Parser) := do
  let r ← bald_args_plain.step list ⟨false,false⟩ a rest p.input p.stack p.common p.layout p.link p.dynamic p.macho p.optimization
  match r with
  | (.Ok .Handled,input,common,rest,stack,layout,link,dynamic,macho,optimization) =>
    ok (rest,⟨input,stack,common,layout,link,dynamic,macho,optimization⟩)
  | _ => fail .panic

def steps : Nat → List Std.Str → Parser → Result Parser
  | _,[],p => ok p
  | 0,_,_ => fail .panic
  | n+1,a::rest,p => do
    let (rest,p) ← step a rest p
    steps n rest p

def number (v : List Std.U8) : List Nat := v.map (·.val)
def text (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

/-- What one line of options leaves behind. -/
def seen {α : Type} (words : List Std.Str) (view : Parser → α) : Option α :=
  match (do steps 9 words (← start)).match with
  | .ok p => some (view p)
  | _ => none

def flags (i : bald_args_common.Input) : List Bool := [i.as_needed,i.whole_archive,i.lazy,i.link_static]

def input (p : Parser) : Option (List Bool) := p.input.inputs.val.head?.map flags
def lib := toStr "-l"
def word := toStr "c"

def ArgsScopeWord := seen [toStr "--no-whole-archive",lib,word] input
def ScopeApply := seen [toStr "--whole-archive",lib,word] input
def SectionSwitch := seen [toStr "--no-gc-sections"] (·.layout.args.gc_sections)
def ForcedName := seen [toStr "-u",word] fun p => p.dynamic.args.undefined.val.map fun v => number v.val
def ArgsSearchStatic := seen [toStr "-Bstatic",toStr "-Bdynamic",lib,word] input
def StripLast := seen [toStr "-s",toStr "-S"] fun p => [p.common.args.strip_all,p.common.args.strip_debug]
def DiscardLast := seen [toStr "-x",toStr "--discard-none"] fun p =>
  (p.common.args.discard_locals,p.common.args.temporaries matches .All)
def LoaderNamed := seen [toStr "-dynamic-linker",word] fun p =>
  (p.layout.args.dynamic_linker_given,text p.layout.args.dynamic_linker)
/-- A short name leaves `-static` alone. -/
def LoaderShort := seen [toStr "-I",word] fun p =>
  (p.layout.args.dynamic_linker_long,text p.layout.args.dynamic_linker)
def IdentityOff := seen [toStr "--build-id",toStr "--no-build-id"] (·.layout.build_id matches .Disabled)
/-- What `-z` with this keyword makes of the first settings, with `now` on. -/
def keyed (word : Std.Str) : Option (Bool × Bool × Bool) :=
  match (do
    let link ← bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default
    match ← bald_args_z_switches.Switch.parse word false with
    | some (switch,on) => switch.set {link.z with now := true} on
    | none => fail .panic).match with
  | .ok z => some (z.now,z.relro,z.relro_explicit)
  | _ => none

def KeywordLast := keyed (toStr "lazy")
def RelroOff := keyed (toStr "norelro")
/-- Whether `-z` with this keyword leaves an executable stack, if one was asked for before. -/
def StackKeyword := match (do
    let link ← bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default
    match ← bald_args_z_switches.Switch.parse (toStr "noexecstack") false with
    | some (switch,on) => switch.set {link.z with execstack := some true} on
    | none => fail .panic).match with
  | .ok z => z.execstack
  | _ => none
def Settled := match (do bald_args_output_mode.OutputMode.resolve (← start).common.mode false).match with
  | .ok (.Ok .Executable) => true
  | _ => false

/-- What the driver gets for one line, without an incremental link. -/
def built (words : List Std.Str) (incremental : Bool) : Option (Parser × bald_args_elf.ElfArgs (σ := Unit)) :=
  match (do
    let p ← steps 9 words (← start)
    let diagnostics ← bald_args_state.DiagnosticsState.Insts.CoreDefaultDefault.default
    let script ← bald_args_state.ScriptState.Insts.CoreDefaultDefault.default
    let optimization ← bald_args_state.OptimizationState.Insts.CoreDefaultDefault.default
    let link := {p.link with args := {p.link.args with incremental}}
    let r ← bald_args_build_elf.build_elf_args ⟨none,false,p.layout,link,p.dynamic,diagnostics,script,optimization⟩
      (.Executable,false) none 0#u64 (true,false) false false
    ok (p,r)).match with
  | .ok (p,.Ok a) => some (p,a)
  | _ => none

def DataBound := (built [toStr "-Bsymbolic-functions"] false).map fun (_,a) => a.dynamic.dynamic_data
def IndexRefused := (built [toStr "--no-eh-frame-hdr"] true).map fun (_,a) => (a.layout.gc_sections,a.layout.eh_frame_hdr)

/-- Whether only archives are searched, for an output with a dynamic linker by default. -/
def StaticShared := (built [toStr "-static"] false).bind fun (p,a) =>
  let elf := {a with layout := {a.layout with dynamic_linker := "ld.so"}}
  let alone (shared : Bool) :=
    match (bald_args_output_mode.static_output ⟨{p.common.args with shared},elf⟩).match with
    | .ok b => some b
    | _ => none
  return [← alone false,← alone true]

/-- What `words::read` makes of a whole line: how many words it reads, whether they name x86-64, and the state. -/
def line {α : Type} (words : List Std.Str) (view : Parser → α) : Option (Nat × Bool × α) :=
  if h : words.length ≤ Usize.max then
    match (do
      let p ← start
      let (n,input,common,stack,layout,link,dynamic,macho,optimization) ← bald_args_plain.words.read (Slice.from words h)
        p.input p.stack p.common p.layout p.link p.dynamic p.macho p.optimization
      ok (n,(⟨input,stack,common,layout,link,dynamic,macho,optimization⟩ : Parser))).match with
    | .ok (n,p) => some (n.val,p.optimization.args.emulation matches some .X86_64,view p)
    | _ => none
  else none

def inputs (p : Parser) : Nat := p.input.inputs.val.length

def LineMachine := line [toStr "-m",toStr "elf_x86_64",word] inputs
def LineCount := line [toStr "--gc-sections",word] inputs
def LineNext := line [toStr "-o",word] fun p => number p.common.args.output
def JoinedLong := line [toStr "--output=c"] fun p => number p.common.args.output
def JoinedLibrary := line [word,toStr "-library"] inputs
def LineLevel := line [toStr "-O1",word] fun p => (p.macho.optimize.val,inputs p)
def LinePlugin := line [toStr "-plugin",word,word] inputs
def LineHint := line [toStr "-plugin-opt=c",word] inputs

def DashRow := line [toStr "-no-gnu-unique"] (·.link.args.gnu_unique)
def DashNext := line [toStr "-require-defined",word,word] inputs

def JoinedEntry := line [toStr "-ec"] fun p => (p.common.args.entry matches .CommandLine _,p.dynamic.args.undefined.val.length)
def LevelMerge := line [toStr "-O0"] (·.optimization.args.merge_sections)

def SettingRow := seen [toStr "--no-gnu-unique"] (·.link.args.gnu_unique)
def SettingSet := seen [toStr "--enable-new-dtags"] (·.dynamic.args.legacy_rpath)
def audits (p : Parser) := (p.dynamic.args.audit.val.length,p.dynamic.args.depaudit.val.length)
def NamedRow := seen [toStr "-P",word] audits
def NamedSet := NamedRow
def TargetSet := LineMachine
def KeywordUndefined := line [toStr "-z",toStr "undefs"] (·.link.z.unresolved.objects matches .Ignore)
def ModeLeft := line [toStr "-shared",toStr "-pie"] (·.common.mode matches .Gnu (.Pie true))
def WeakSwitch := line [toStr "-z",toStr "nodynamic-undefined-weak"] (·.link.z.flags.symbols.dynamic_undefined_weak)
def LoaderMark := line [toStr "-z",toStr "nodump"] (·.link.z.flags.dt_flags_1.val)
def ChoiceRow := line [toStr "--build-id=md5"] (·.layout.build_id matches .Selected (.Hash .Md5))
def ChoiceSet := line [toStr "--pack-dyn-relocs",toStr "relr"] (·.link.z.packing_format matches .Relr)
def ChooseNext := line [toStr "--icf",toStr "all"] (·.common.icf matches .Mode .All)
def MapLast := seen [toStr "--print-map",toStr "-Map",word] (·.common.print_map)
def GroupMark := line [toStr "-z",toStr "nodump",toStr "-Bgroup"] (·.link.z.flags.dt_flags_1.val)
def FeatureRow := line [toStr "-z",toStr "shstk"] (·.link.z.flags.cet.shstk)
def FeatureSet := FeatureRow
def ThunkRow := line [toStr "-z",toStr "retpolineplt"] (·.link.z.flags.cet.retpoline_plt)
def WordIgnored := line [toStr "-z",toStr "copyreloc"] (·.link.ignored_z.val.length)
def SectionSort := line [toStr "--sort-section",toStr "name"] (·.layout.args.section_order matches .SortByName)
def HexNumber := line [toStr "-z",toStr "stack-size=0x10"] (·.link.z.flags.stack_size.map (·.val))
def StackSize := line [toStr "-z",toStr "stack-size=16"] (·.link.z.flags.stack_size.map (·.val))
def BaseAddress := line [toStr "--image-base=10"] (·.common.args.image_base.map (·.val))
def RequestRow := line [toStr "--fatal-warnings"] (·.common.args.fatal_warnings)
def RequestSet := line [toStr "-w"] (·.common.args.no_warnings)
def ShortFilter := line [toStr "-F",word] (·.dynamic.args.filter.val.length)
def RunpathRow := line [toStr "-R",word] (·.common.args.rpath.val.length)
def PackageText := line [toStr "--package-metadata=[]"] (·.layout.args.package_metadata.isSome)
def KeepSet := line [toStr "--gc-keep-exported"] (·.link.args.gc_keep_exported)
def PagesRow := line [toStr "-r",toStr "--no-omagic"] (·.layout.args.magic matches .Normal)
def HintRow := line [toStr "--no-warn-common"] (·.link.reports.common)
def HintSet := line [toStr "--no-warn-mismatch"] fun p => (p.link.z.flags.no_warn_mismatch,p.link.z.flags.no_copy_reloc)
def JoinedTrace := line [toStr "-yname"] fun p => (p.link.reports.traced.val.length,p.dynamic.args.depaudit.val.length)
def TraceCount := line [toStr "-t"] (·.common.args.trace.val)
def DataPlaced := line [toStr "-Tdata=1000"] (·.layout.args.control.short_segment_starts.val.map (·.map (·.val)))
def CompactStatic := line [toStr "-n"] (·.input.link_static)
def ErrorSet := line [toStr "--error-execstack"] fun p => (p.link.reports.stack_error,p.link.reports.writable_code_error)
/-- The definitions after the parser settles these words, with a reader that finds nothing in a file. -/
def NumberSettled := (line [toStr "--defsym=c=6",toStr "--defsym=d=7"] id).bind fun (_,_,p) =>
  let files : bald_args_plain.settle.Files Unit Unit :=
    ⟨fun _ _ t => ok (.Ok (),(),t),fun _ _ l => ok (.Ok (),(),l),fun _ o _ _ => ok ((),o)⟩
  match (bald_args_plain.settle.settle (core.iter.traits.iterator.IteratorSliceIter bald_args_exports.Export) files
    ⟨p.dynamic.exports.slice,0⟩ () p.dynamic (alloc.vec.Vec.new _)).match with
  | .ok (.Ok _,_,d,_) => some (d.args.defsyms.val.map fun d => (d.1,d.2.val))
  | _ => none
/-- The undefined names after the last word, when the parser has added the entry point. -/
def EntryJoined := (line [toStr "-s"] id).bind fun (_,_,p) =>
  match (bald_args_plain.finish.require_entry p.common p.dynamic false false).match with
  | .ok d => some (d.args.undefined.val.map fun v => v.val.map (·.val))
  | _ => none
def MultipleHanded := (line [toStr "-z",toStr "muldefs"] id).bind fun (_,_,p) =>
  match (bald_args_plain.finish.common_args p.common.args p.common.mode p.link.z (alloc.vec.Vec.new _,alloc.vec.Vec.new _) ([],none)
    .None none).match with
  | .ok a => some a.allow_multiple_def
  | _ => none
def ArchiveKept := line [toStr "--exclude-libs",toStr "ALL"] (·.dynamic.args.exclude_libs.val.length)
def ArchiveList := line [toStr "--exclude-libs",toStr "a:b,c"] (·.dynamic.args.exclude_libs.val.length)
def SonameKept := line [toStr "-soname=c",toStr "-soname="] fun p => (p.common.args.soname.isSome,p.link.reports.kept_names.val)
def MarkersHidden := line [toStr "-z",toStr "start-stop-visibility=hidden"] (·.link.z.flags.symbols.start_stop_visibility.map (·.val))
def IdentityRandom := line [toStr "--build-id=uuid"] (·.layout.build_id matches .Random)
def VersionsKept := line [toStr "--version-script",word] fun p =>
  p.dynamic.exports.val.map fun | .Versions x => text x.path | _ => []
def NumberDefined := line [toStr "--defsym=c=6"] fun p =>
  p.dynamic.exports.val.map fun | .Definition d => (text d.name,d.value.val) | _ => ([],0)
def IdentityBytes := line [toStr "--build-id=0x1c"] fun p => match p.layout.build_id with
  | .Selected (.Hex x) => number x.val
  | _ => []

/-- What GNU ld's driver makes of one word: how many words are done, the option, and whether the mode is GNU ld's. -/
def begun : Option (Nat × Bool × Bool) :=
  match (do
    let state : bald_args_state.ParseState (σ := Unit) ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    bald_args_plain.words.start state ⟨none,none,none,state.input.native_argv,alloc.vec.Vec.new _,false,true⟩
      (Slice.from [toStr "-s"] (by simp; scalar_tac))).match with
  | .ok (n,t) => some (n.val,t.common.args.strip_all,match t.common.mode with | .Gnu _ => true | _ => false)
  | _ => none

def VerboseSections : Option (Bool × Nat) :=
  match (do
    let p ← start
    let order := {p.optimization.args.balanced_order with
      sections := .from [⟨(),7#u32,some 2#u32⟩] (by simp; scalar_tac)}
    let optimization := {p.optimization with args := {p.optimization.args with balanced_order := order}}
    bald_args_tables.hint.Hint.set .VerboseOrder p.input p.common p.layout p.link optimization).match with
  | .ok (_,_,_,_,o) => some (o.args.balanced_order.verbose,o.args.balanced_order.sections.val.length)
  | _ => none

def StartGnu := begun
def StartMode := begun

/-! ## The steps after the last word -/

/-- Nothing comes from files, and the steps for other commands fail. -/
def quiet : bald_args_finish.Rest (σ := Unit) Unit where
  thumb _ _ := fail .panic
  formats _ _ := fail .panic
  lld _ _ := fail .panic
  startup _ _ := fail .panic
  bare_metal _ _ := fail .panic
  scripts _ _ := fail .panic
  arrange _ _ := fail .panic
  output_format _ _ := fail .panic
  script_entry _ _ := fail .panic
  fragment _ _ := fail .panic
  safe_thunks _ _ := fail .panic
  mode_error _ _ _ := fail .panic
  check _ _ := ok (.Ok (),())
  check_words _ _ := ok (.Ok (),())
  check_pages _ _ := ok (.Ok (),())
  check_bundle _ _ := ok (.Ok (),())
  check_inputs _ _ := ok (.Ok (),())
  check_link _ _ := ok (.Ok (),())
  style_error _ _ := fail .panic
  incremental _ _ := ok (none,())
  address _ _ := ok (false,())
  replaces _ _ := ok (true,())
  position _ _ := fail .panic
  warnings _ _ _ v w m := ok (.Ok (),(),v,w,m)
  definitions _ o _ := ok ((),o)
  static_inputs _ v := ok (v,())
  version_script _ _ _ := fail .panic
  default_version _ _ _ _ := fail .panic
  input_paths _ i _ _ _ := ok (i,())
  outputs _ o _ _ _ _ := ok ((o,⟨none,none⟩),())
  map_file _ m _ := ok (m,())
  pe _ p _ _ _ _ := ok (.Ok (),(),p)
  out_implib _ _ := ok (none,())

/-- A step from the parser's first state, changed by `change`. -/
def after {α : Type} (change : bald_args_state.ParseState (σ := Unit) → bald_args_state.ParseState (σ := Unit))
    (run : bald_args_state.ParseState (σ := Unit) → Result α) : Option α :=
  match (do run (change (← bald_args_state.ParseState.Insts.CoreDefaultDefault.default))).match with
  | .ok p => some p
  | _ => none

def HeaderLost := (after (fun s => {s with elf_layout := {s.elf_layout with args := {s.elf_layout.args with eh_frame_hdr := true}}})
  (bald_args_finish.frame_header quiet · ())).map fun p => p.1.elf_layout.args.eh_frame_hdr
def ScriptAsked := (after id (bald_args_finish.define quiet · false ())).isSome
def EntryKept := (after id (bald_args_finish.enter quiet · ⟨true,true,false⟩ ())).map fun p => p.1.elf_dynamic.args.undefined.val.length
end CommandCases
