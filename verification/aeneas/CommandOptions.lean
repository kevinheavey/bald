import CommandInputs
import IteratorStream

/-! The other options of an ordinary link, one word at a time: the output and
its kind, the entry, search directories, forced names and kept sections. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs
open LinkReference.ScriptSource (Flags Argument Item)
namespace CommandOptions
variable {σ : Type} [Foreign σ]

/-- The parts of the parser's state that these options change. -/
structure Bald (σ : Type) [Foreign σ] where
  input : bald_args_state.InputState
  stack : alloc.vec.Vec bald_args_state.SavedInputState
  common : bald_args_state.CommonState
  layout : bald_args_state.ElfLayoutState
  link : bald_args_state.ElfLinkState
  dynamic : bald_args_state.ElfDynamicState
  macho : bald_args_macho.MachoArgs

inductive Kinds : Kind → bald_args_output_mode.Gnu → Prop
  | executable (b : Bool) : Kinds .executable (.Executable b)
  | pie (b : Bool) : Kinds .pie (.Pie b)
  | shared : Kinds .shared .Shared

/-- A path is the bytes of its text. -/
def Path (p : List Std.U8) (w : String) : Prop := ∃ a, Text a w ∧ p = a.val

/-- Both name the same symbol. -/
def Symbol (v : alloc.vec.Vec Std.U8) (n : LinkObjects.SymbolName) : Prop := v.val.map (·.val) = n.bytes

/-- An entry option replaces the default start on both sides. -/
def Start (e : bald_args_common.EntryPoint) (j : Job) : Prop :=
  if j.explicitEntry then ∃ x, e = .CommandLine x ∧ symbol x = .ok j.options.start else e = .DriverDefault

/-- The build ID that Bald writes. The reference has no name for SHA-256. -/
def identity : bald_args_build_id.Selection → Option LinkFinish.BuildId
  | .Selected (.Hash .Sha1) => some .sha1
  | .Selected (.Hash .Md5) => some .md5
  | .Selected (.Hash .Fast) => some .fast
  | .Selected (.Uuid _) => some .uuid
  | .Selected (.Hex b) => some (.bytes ⟨(b.val.map (·.val.toUInt8)).toArray⟩)
  | .Selected (.Hash .Sha256) | .Disabled | .IgnoredStyle | .Invalid _ => none

/-- What Bald's options ask to leave out of the file, and its build ID. -/
def finishing (a : bald_args_common.CommonArgs) (id : bald_args_build_id.Selection) : LinkFinish.Options where
  buildId := identity id
  strip := if a.strip_all then .all else if a.strip_debug then .debug else .nothing
  discard := if a.discard_locals then .all else match a.temporaries with
    | .OutsideMerge => .merged
    | .None => .temporaries
    | .All => .nothing

/-- The covered keywords of `-z`, and what Bald makes of them. -/
def keywords : List (String × bald_args_z_switches.Switch × Bool) :=
  [("now",.Now,true),("lazy",.Now,false),("relro",.Relro,true),("norelro",.Relro,false),
   ("nocopyreloc",.CopyRelocs,false),("execstack",.ExecutableStack,true),("noexecstack",.ExecutableStack,false)]

/-- All rows of `Switch::parse`. GNU ld has no `copyreloc`. -/
def switches : List (String × Option (bald_args_z_switches.Switch × Bool)) :=
  [("combreloc",some (.CombineRelocs,true)),("nocombreloc",some (.CombineRelocs,false)),
   ("copyreloc",none),("nocopyreloc",some (.CopyRelocs,false)),
   ("now",some (.Now,true)),("lazy",some (.Now,false)),("relro",some (.Relro,true)),("norelro",some (.Relro,false)),
   ("text",some (.PureText,true)),("notext",some (.PureText,false)),("textoff",some (.PureText,false)),
   ("sectionheader",some (.SectionHeaders,true)),("nosectionheader",some (.SectionHeaders,false)),
   ("keep-text-section-prefix",some (.TextSectionPrefix,true)),
   ("nokeep-text-section-prefix",some (.TextSectionPrefix,false)),
   ("pack-relative-relocs",some (.RelativeRelocs,true)),("nopack-relative-relocs",some (.RelativeRelocs,false)),
   ("dynamic-undefined-weak",some (.DynamicUndefinedWeak,true)),
   ("nodynamic-undefined-weak",some (.DynamicUndefinedWeak,false)),
   ("rel",some (.ImplicitAddends,true)),("rela",some (.ImplicitAddends,false)),
   ("start-stop-gc",some (.StartStopGc,true)),("nostart-stop-gc",some (.StartStopGc,false)),
   ("execstack",some (.ExecutableStack,true)),("noexecstack",some (.ExecutableStack,false))]

theorem parse_switch (a : Str) :
    bald_args_z_switches.Switch.parse a false = ok (pick switches a).join := by
  simp only [bald_args_z_switches.Switch.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    switches,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok,apply_ite Option.join,Option.join_some,Option.join_none]
  rfl

/-- What a keyword changes in the reference's job. -/
def told (k : bald_args_z_switches.Switch × Bool) (l : LinkReference.Command.Loading) : LinkReference.Command.Loading :=
  match k with
  | (.Now,on) => {l with now := on}
  | (.Relro,on) => {l with output := {l.output with relro := on}}
  | (.CopyRelocs,on) => {l with copies := on}
  | (.ExecutableStack,on) => {l with executableStack := on}
  | _ => l

/-- What the covered `-z` keywords set. Without one for the stack, Bald keeps `none` and asks the inputs. -/
def Switches (z : bald_args_state.ZOptions) (l : LinkReference.Command.Loading) : Prop :=
  z.now = l.now ∧ z.relro = l.output.relro ∧ z.flags.no_copy_reloc = !l.copies ∧
    (z.execstack = some true ↔ l.executableStack = true)

/-- Whether the command names a dynamic linker, and which. -/
def Loader (a : bald_args_elf.LayoutArgs (σ := σ)) (l : LinkReference.Command.Loading) : Prop :=
  a.dynamic_linker_given = l.interpreter.isSome ∧ ∀ x, l.interpreter = some x → a.dynamic_linker = x

theorem told_loader {a : bald_args_elf.LayoutArgs (σ := σ)} {k l} (h : Loader a l) : Loader a (told k l) := by
  unfold told
  split <;> exact h

/-- Bald's `Switch::set` keeps the two alike, and touches no format of relocations. -/
theorem set_switch {w k} (m : (w,k) ∈ keywords) {z : bald_args_state.ZOptions} {l}
    (h : Switches z l) : ∃ z', bald_args_z_switches.Switch.set k.1 z k.2 = ok z' ∧ Switches z' (told k l) ∧
      z'.packing_format = z.packing_format := by
  obtain ⟨now,relro,copies,stack⟩ := h
  simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ := m
  · exact ⟨_,rfl,⟨rfl,relro,copies,stack⟩,rfl⟩
  · exact ⟨_,rfl,⟨rfl,relro,copies,stack⟩,rfl⟩
  · exact ⟨_,rfl,⟨now,rfl,copies,stack⟩,rfl⟩
  · exact ⟨_,rfl,⟨now,rfl,copies,stack⟩,rfl⟩
  · exact ⟨_,rfl,⟨now,relro,rfl,stack⟩,rfl⟩
  · exact ⟨_,rfl,⟨now,relro,copies,by simp [told]⟩,rfl⟩
  · exact ⟨_,rfl,⟨now,relro,copies,by simp [told]⟩,rfl⟩

/-- Bald and the reference agree after the same words, for the driver that
follows GNU ld. -/
structure Carries (s : State) (b : Bald σ) : Prop where
  inputs : Inputs s b.input b.stack
  elf : b.macho.ld64_syntax = false ∧ b.macho.output_option = none ∧ ∀ m, b.link.z.packing_format ≠ .Invalid m
  kind : ∃ g, b.common.mode = .Gnu g ∧ Kinds s.job.kind g
  output : Path b.common.args.output s.job.output
  entry : Start b.common.args.entry s.job
  dirs : List.Forall₂ Path b.input.lib_dirs.val s.job.dirs
  forced : List.Forall₂ Symbol b.dynamic.args.undefined.val s.job.options.forced
  gc : b.layout.args.gc_sections = s.job.gc
  header : b.layout.args.eh_frame_hdr = s.job.frameHeader
  finish : s.job.finish = finishing b.common.args b.layout.build_id
  switches : Switches b.link.z s.job.loading
  loader : Loader b.layout.args s.job.loading

/-- Room for `k` more words. -/
structure Spare (b : Bald σ) (k : Nat) : Prop where
  inputs : Room b.input b.stack k
  dirs : b.input.lib_dirs.val.length + k ≤ U32.max
  forced : b.dynamic.args.undefined.val.length + k ≤ U32.max
  plugins : b.link.args.plugins.val.length + k ≤ U32.max ∧ b.link.args.plugin_opts.val.length + k ≤ U32.max

/-- Neither LLVM's grammar nor PE. -/
def gnu : bald_args_plain.Grammar := ⟨false,false⟩

/-- Bald's `step` accepts the word `a`, whatever iterator holds the next words
`ws`, and leaves `ws'`. -/
def Took (a : Str) (ws : List Str) (b : Bald σ) (ws' : List Str) (b' : Bald σ) : Prop :=
  ∀ {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (j : I), IteratorStream.Reads it.next j ws →
    ∃ j', IteratorStream.Reads it.next j' ws' ∧
      bald_args_plain.step it gnu a j b.input b.stack b.common b.layout b.link b.dynamic b.macho =
        ok (.Ok .Handled,b'.input,b'.common,j',b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho)

theorem took_scope {a : Str} {ws : List Str} {b : Bald σ} {o i stack} (p : pick scopes a = some o)
    (c : bald_args_state.scope.InputState.change_scope b.input b.stack o = ok (.Ok (),i,stack)) :
    Took a ws b ws {b with input := i, stack := stack} := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,p,bind_ok,c]
  rfl

inductive Section | collect (on : Bool) | index (on : Bool) | identity (on : Bool) | hash (s : bald_args_elf.HashStyle)

/-- The options that keep or drop unused sections, and that add an index of
the unwind records, a build ID or hash tables. -/
def sections : List (String × Section) :=
  [("--gc-sections",.collect true),("--no-gc-sections",.collect false),
   ("--eh-frame-hdr",.index true),("--no-eh-frame-hdr",.index false),
   ("--build-id",.identity true),("--no-build-id",.identity false),
   ("--hash-style=sysv",.hash .Sysv),("--hash-style=gnu",.hash .Gnu),("--hash-style=both",.hash .Both)]

def section_ (l : bald_args_state.ElfLayoutState (σ := σ)) : Section → bald_args_state.ElfLayoutState (σ := σ)
  | .collect on => {l with args := {l.args with gc_sections := on}}
  | .index on => {l with args := {l.args with eh_frame_hdr := on}, eh_frame_hdr_explicit := true}
  | .identity on => {l with build_id := if on then .Selected (.Hash .Sha1) else .Disabled}
  | .hash s => {l with args := {l.args with hash_style := s}}

theorem select_sections_eq (l : bald_args_state.ElfLayoutState (σ := σ)) (a : Str) :
    bald_args_plain.select_sections l a =
      ok ((pick sections a).isSome,((pick sections a).map (section_ l)).getD l) := by
  simp only [bald_args_plain.select_sections,core.str.traits.PartialEqStr.eq,bind_ok,
    sections,pick,decide_eq_true_eq,toStr_str]
  by_cases h1 : a = str "--gc-sections"
  · simp only [ite_eq_left h1]; rfl
  by_cases h2 : a = str "--no-gc-sections"
  · simp only [ite_eq_right h1,ite_eq_left h2]; rfl
  by_cases h3 : a = str "--eh-frame-hdr"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,decide_eq_true h3]; rfl
  by_cases h4 : a = str "--no-eh-frame-hdr"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4,decide_eq_false h3]; rfl
  by_cases h5 : a = str "--build-id"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_left h5,
      bald_args_build_id.Selection.apply,bind_ok]; rfl
  by_cases h6 : a = str "--no-build-id"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_left h6,
      bald_args_build_id.Selection.apply,bind_ok]; rfl
  by_cases h7 : a = str "--hash-style=sysv"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,
      ite_eq_left h7]; rfl
  by_cases h8 : a = str "--hash-style=gnu"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,
      ite_eq_right h7,ite_eq_left h8]; rfl
  by_cases h9 : a = str "--hash-style=both"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,
      ite_eq_right h7,ite_eq_right h8,ite_eq_left h9]; rfl
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,
      ite_eq_right h7,ite_eq_right h8,ite_eq_right h9]; rfl

theorem took_section {a : Str} {ws : List Str} {b : Bald σ} {o} (n : pick scopes a = none)
    (p : pick sections a = some o) : Took a ws b ws {b with layout := section_ b.layout o} := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,n,select_sections_eq,p,bind_ok]
  rfl

inductive Removal | all | debug | locals | temporaries | nothing

/-- The options that leave out debug sections or symbols. -/
def removals : List (String × Removal) :=
  [("-s",.all),("--strip-all",.all),("-S",.debug),("--strip-debug",.debug),
   ("-X",.temporaries),("--discard-locals",.temporaries),("-discard-locals",.temporaries),("--discard-none",.nothing),
   ("-x",.locals),("--discard-all",.locals),("-discard-all",.locals)]

def removed (c : bald_args_state.CommonState) : Removal → bald_args_state.CommonState
  | .all => {c with args := {c.args with strip_all := true}}
  | .debug => {c with args := {c.args with strip_debug := true, strip_all := false}}
  | .locals => {c with args := {c.args with discard_locals := true}}
  | .temporaries => {c with args := {c.args with temporaries := .None, discard_locals := false}}
  | .nothing => {c with args := {c.args with temporaries := .All, discard_locals := false}}

/-- In GNU ld a strip option also cancels `--retain-symbols-file`. -/
def kept_names (l : bald_args_state.ElfLinkState) : Removal → bald_args_state.ElfLinkState
  | .all | .debug => {l with args := {l.args with retain_symbols := none}}
  | .locals | .temporaries | .nothing => l

theorem leave_none {a : Str} (n : pick removals a = none) (c : bald_args_state.CommonState)
    (l : bald_args_state.ElfLinkState) (ld64 : Bool) :
    bald_args_plain.leave_out c l a ld64 = ok (false,c,l) := by
  simp only [removals,pick] at n
  repeat' split at n
  all_goals first
    | (cases n; done)
    | simp only [bald_args_plain.leave_out,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq,toStr_str,
        ↓reduceIte, *]

theorem leave_some {a : Str} {o} (p : pick removals a = some o) {c : bald_args_state.CommonState}
    {l : bald_args_state.ElfLinkState} {g} (mode : c.mode = .Gnu g) :
    bald_args_plain.leave_out c l a false = ok (true,removed c o,kept_names l o) := by
  have keep (args) : bald_args_values.retain_mode false {c with args := args} l =
      ok ({c with args := args},{l with args := {l.args with retain_symbols := none}}) := by
    simp [bald_args_values.retain_mode,mode,bald_args_output_mode.OutputMode.lld]
  clear mode
  simp only [removals,pick] at p
  repeat' split at p
  all_goals
    first
      | (cases p; done)
      | (cases p
         rename_i word
         replace word := eq_true word
         simp only [bald_args_plain.leave_out,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq,toStr_str,
           ↓reduceIte,Bool.and_false, *]
         rfl)

theorem took_removal {a : Str} {ws : List Str} {b : Bald σ} {o g} (n1 : pick scopes a = none)
    (n2 : pick sections a = none) (p : pick removals a = some o) (mode : b.common.mode = .Gnu g)
    (ld64 : b.macho.ld64_syntax = false) :
    Took a ws b ws {b with common := removed b.common o, link := kept_names b.link o} := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,bind_ok,ld64,leave_some p mode]
  rfl

/-- `step` itself reads the value of these words. -/
def Free (a : Str) : Prop :=
  a ≠ str "-u" ∧ a ≠ str "--undefined" ∧ a ≠ str "-dynamic-linker" ∧ a ≠ str "--dynamic-linker"

/-- The words that none of these tables has. -/
structure Later (a : Str) : Prop where
  scope : pick scopes a = none
  section_ : pick sections a = none
  removal : pick removals a = none
  forced : Free a

theorem select_ok {g : bald_args_output_mode.Gnu} {k : Kind} (h : Kinds k g) :
    (∃ x, bald_args_output_mode.Gnu.select g .Executable = ok (.Ok (),.Executable x)) ∧
    (∃ x, bald_args_output_mode.Gnu.select g .Pie = ok (.Ok (),.Pie x)) ∧
    bald_args_output_mode.Gnu.select g .Shared = ok (.Ok (),.Shared) := by
  cases h <;> simp [bald_args_output_mode.Gnu.select,bald_args_output_mode.Gnu.was_shared,bald_args_output_mode.Gnu.kind]

/-- What the reference does for the options in `modes`, apart from the last few. -/
def chosen : bald_args_spelling.link_mode.LinkMode → State → State
  | .Static, s | .Archive, s => {s with flags.static := true}
  | .Dynamic, s => {s with flags.static := false}
  | .Pie, s => s.kind .pie
  | .Executable, s => s.kind .executable
  | .Shared _, s => s.kind .shared
  | .Relocatable _, s => s

theorem took_mode {a : Str} {ws : List Str} {b : Bald σ} {s : State} {k : Nat} (h : Carries s b) (r : Spare b k)
    (later : Later a) {m : bald_args_spelling.link_mode.LinkMode} (p : pick modes a = some m)
    (plain : m ≠ .Shared true ∧ ∀ c, m ≠ .Relocatable c) :
    ∃ b', Took a ws b ws b' ∧ Carries (chosen m s) b' ∧ Spare b' k := by
  obtain ⟨input,stack,common,layout,link,dynamic,macho⟩ := b
  obtain ⟨inputs,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩ := h
  obtain ⟨room,r1,r2,r3⟩ := r
  obtain ⟨⟨x,ex⟩,⟨y,pie⟩,shared⟩ := select_ok kind
  have quiet : Inputs {s with flags.static := true} {input with link_static := true} stack :=
    ⟨inputs.argv,by simp [inputs.settings],inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,
      inputs.depth,inputs.items⟩
  have loud : Inputs {s with flags.static := false} {input with link_static := false} stack :=
    ⟨inputs.argv,by simp [inputs.settings],inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,
      inputs.depth,inputs.items⟩
  have room' (t) : Room {input with link_static := t} stack k := ⟨room.inputs,room.stack,room.ordinal,room.depth⟩
  obtain ⟨args,threads,icf,m0,hash,orders,trace,repro,version,print,grammar,apart,cross,goldOrMold,gold,ppc,info,map⟩ := common
  simp only at ld64 out mode output entry finish
  subst mode
  have start {b' : Bald σ} (run : ∀ {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (j : I),
      bald_args_plain.step it gnu a j input stack ⟨args,threads,icf,.Gnu g,hash,orders,trace,repro,version,print,
        grammar,apart,cross,goldOrMold,gold,ppc,info,map⟩ layout link dynamic macho =
        ok (.Ok .Handled,b'.input,b'.common,j,b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho)) :
      Took a ws ⟨input,stack,⟨args,threads,icf,.Gnu g,hash,orders,trace,repro,version,print,
        grammar,apart,cross,goldOrMold,gold,ppc,info,map⟩,layout,link,dynamic,macho⟩ ws b' := fun it j reads => ⟨j,reads,run it j⟩
  let common (g) : bald_args_state.CommonState := ⟨args,threads,icf,.Gnu g,hash,orders,trace,repro,version,print,
    grammar,apart,cross,goldOrMold,gold,ppc,info,map⟩
  have whole : bald_args_output_mode.OutputMode.relocatable (.Gnu g) = ok false := by
    generalize s.job.kind = q at kind
    cases kind <;> simp [bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,
      bald_args_elf.OutputKind.is_relocatable]
  have same (q) : Inputs (s.kind q) input stack :=
    ⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
      inputs.items⟩
  cases m with
  | Static =>
    refine ⟨⟨{input with link_static := true},stack,common g,
      {layout with static_mode := layout.static_mode || decide (input.inputs.length = 0)},link,dynamic,
      {macho with static_executable := true}⟩,start fun it j => ?_,
      ⟨quiet,⟨ld64,out,packs⟩,⟨g,rfl,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩,⟨room' _,r1,r2,r3⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,whole,alloc.vec.Vec.is_empty,core.result.Result.Insts.CoreOpsTry.branch]
  | Archive =>
    refine ⟨⟨{input with link_static := true},stack,common g,
      {layout with static_mode := layout.static_mode || decide (input.inputs.length = 0)},link,dynamic,macho⟩,
      start fun it j => ?_,
      ⟨quiet,⟨ld64,out,packs⟩,⟨g,rfl,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩,⟨room' _,r1,r2,r3⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
      bald_args_output_mode.OutputMode.lld,alloc.vec.Vec.is_empty]
    cases macho; simp_all
  | Dynamic =>
    refine ⟨⟨{input with link_static := false},stack,common g,layout,link,dynamic,macho⟩,start fun it j => ?_,
      ⟨loud,⟨ld64,out,packs⟩,⟨g,rfl,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩,⟨room' _,r1,r2,r3⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch]
    cases macho; simp_all
  | Pie =>
    refine ⟨⟨input,stack,common (.Pie y),layout,link,dynamic,
      {macho with pie := true}⟩,start fun it j => ?_,
      ⟨same _,⟨ld64,out,packs⟩,⟨_,rfl,.pie y⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩,⟨room,r1,r2,r3⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,pie,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
      bald_args_output_mode.OutputMode.select]
  | Executable =>
    refine ⟨⟨input,stack,common (.Executable x),layout,link,dynamic,macho⟩,start fun it j => ?_,
      ⟨same _,⟨ld64,out,packs⟩,⟨_,rfl,.executable x⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩,⟨room,r1,r2,r3⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,ex,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
      bald_args_output_mode.OutputMode.select]
    cases macho; simp_all
  | Shared dll =>
    cases dll
    · refine ⟨⟨input,stack,common .Shared,layout,link,dynamic,macho⟩,start fun it j => ?_,
        ⟨same _,⟨ld64,out,packs⟩,⟨_,rfl,.shared⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩,⟨room,r1,r2,r3⟩⟩
      simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
        core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2,ld64,out,gnu]
      simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,shared,
        core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
        bald_args_output_mode.OutputMode.select]
      cases macho; simp_all
    · exact (plain.1 rfl).elim
  | Relocatable c => exact (plain.2 c rfl).elim

/-- What an option does with the word after it. -/
inductive Want | output | entry | directory | library | forced | loader

def operands : List (String × Want) :=
  [("-u",.forced),("--undefined",.forced),("-dynamic-linker",.loader),("--dynamic-linker",.loader),
   ("-o",.output),("--output",.output),("-e",.entry),("--entry",.entry),
   ("-L",.directory),("--library-path",.directory),("-l",.library),("--library",.library)]

/-- What the reference does for them. -/
def wanted : Want → State → String → LinkObjects.ResultOf State
  | .output, s, x => pure (s.link ({· with output := x}))
  | .entry, s, x => do
    let start ← symbol x
    return (s.options ({· with start})).link ({· with explicitEntry := true})
  | .directory, s, x => pure (s.link fun j => {j with dirs := j.dirs ++ [x]})
  | .library, s, x => pure (s.add ("-l" ++ x))
  | .forced, s, x => do
    let n ← symbol x
    return s.options fun o => {o with forced := o.forced ++ [n]}
  | .loader, s, x => pure {s.loading ({· with interpreter := some x}) with dynamicLinker := true}

open bald_args_state.operand (Operand)

def operand (x : Str) : Want → Option Operand
  | .output => some (.Output x true)
  | .entry => some (.Entry x)
  | .directory => some (.Directory x)
  | .library => some (.Library x)
  | .forced | .loader => none

theorem take_eq {I : Type} (it : core.iter.traits.iterator.Iterator I Str) {j j' : I} {a x : Str} {w : Want} {o}
    (p : pick operands a = some w) (e : operand x w = some o)
    (later : Free a) (n : it.next j = ok (some x,j')) :
    Operand.take it a j false false false = ok (some o,j') := by
  simp only [operands,pick,later.1,later.2.1,later.2.2.1,later.2.2.2,↓reduceIte] at p
  simp only [Operand.take,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_eq_true_eq,n,
    Bool.false_eq_true,↓reduceIte,ite_self]
  repeat' split at p
  all_goals first | (cases p; cases e) | cases p
  all_goals (repeat' split) <;> first | rfl | contradiction

theorem output_path {i : bald_native_argv.Parse} (h : i.active = false) (x : Str) :
    bald_native_argv.Parse.output i x = ok (.Ok x.val,i) := by
  simp [bald_native_argv.Parse.output,bald_native_argv.Parse.operand,
    bald_native_argv.Parse.word_bytes,h,core.option.Option.map,core.option.OptionResult.transpose,core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.unwrap_or_else,
    bald_native_argv.Parse.output.closure.Insts.CoreOpsFunctionFnOnceTuplePathBuf.call_once,
    std.path.PathBuf.Insts.CoreConvertFromShared0T.from,Str.Insts.CoreConvertAsRefOsStr.as_ref]

theorem symbol_bytes {w : String} {n : LinkObjects.SymbolName} (h : symbol w = .ok n) {x : Str} (t : Text x w) :
    x.val.map (·.val) = n.bytes := by
  unfold symbol at h
  simp only at h
  split at h
  · cases h
    simp only [show w.toUTF8 = w.toByteArray from rfl,t.bytes,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp,Nat.toUInt8,UInt8.toNat_ofNat']
    scalar_tac
  · cases h

theorem route_value {I : Type} (it : core.iter.traits.iterator.Iterator I Str) {j j' : I} {a x : Str} {w : Want} {o}
    {g : bald_args_output_mode.Gnu} (n : pick modes a = none)
    (p : pick operands a = some w) (e : operand x w = some o)
    (later : Free a) (step : it.next j = ok (some x,j')) :
    bald_args_plain.link_mode.route it (.Gnu g) a j false false false =
      ok (some (.Value o),.Gnu g,j') := by
  simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,n,core.option.Try.branch,
    core.option.FromResidual.from_residual,bald_args_output_mode.OutputMode.lld,take_eq it p e later step]

theorem reads_next {I : Type} {next : I → Result (Option Str × I)} {j : I} {x : Str} {xs : List Str}
    (h : IteratorStream.Reads next j (x::xs)) :
    ∃ j', next j = ok (some x,j') ∧ IteratorStream.Reads next j' xs := by
  cases h with
  | cons step rest => exact ⟨_,step,rest⟩

theorem not_forced {a : Str} {w : Want} (p : pick operands a = some w) (e : w ≠ .forced) (f : w ≠ .loader) :
    Free a := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> simp only [operands,pick,↓reduceIte,ite_self] at p <;>
    (repeat' split at p) <;> cases p <;> first | exact e rfl | exact f rfl

theorem pick_mem {α : Type} {rows : List (String × α)} {a : Str} {x : α} (p : pick rows a = some x) :
    ∃ w, (w,x) ∈ rows ∧ a = str w := by
  induction rows with
  | nil => cases p
  | cons r rows ih =>
    simp only [pick] at p
    split at p
    · rename_i e
      cases p
      exact ⟨_,List.mem_cons_self,e⟩
    · obtain ⟨w,m,e⟩ := ih p
      exact ⟨w,List.mem_cons_of_mem _ m,e⟩

theorem free_none {a : Str} (p : pick operands a = none) : Free a := by
  have all {rows : List (String × Want)} (p : pick rows a = none) : ∀ r ∈ rows, a ≠ str r.1 := by
    induction rows with
    | nil => nofun
    | cons r rows ih =>
      simp only [pick] at p
      split at p
      · cases p
      · rename_i no
        exact List.forall_mem_cons.mpr ⟨no,ih p⟩
  have := all p
  simp only [operands,List.forall_mem_cons] at this
  exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2.1⟩

theorem took_loader {a x : Str} {w : String} {ws : List Str} {b : Bald σ} (n1 : pick scopes a = none)
    (n2 : pick sections a = none) (n4 : pick removals a = none)
    (p : pick operands a = some .loader) (text : Text x w) :
    Took a (x::ws) b ws {b with layout := {b.layout with
      args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true}}} := by
  intro I it j reads
  obtain ⟨j',step,rest⟩ := reads_next reads
  refine ⟨j',rest,?_⟩
  have made : alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w := text
  have one : a ≠ str "-u" := by
    rintro rfl; simp only [operands,pick,↓reduceIte] at p; cases p
  have two : a ≠ str "--undefined" := by
    rintro rfl; simp only [operands,pick,↓reduceIte,ite_self] at p; cases p
  have word : a = str "-dynamic-linker" ∨ a = str "--dynamic-linker" := by
    obtain ⟨w,m,rfl⟩ := pick_mem p
    simp only [operands,List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_false,and_true,List.not_mem_nil,or_false,
      false_or] at m
    rcases m with rfl | rfl <;> simp
  have is : (decide (a = str "-dynamic-linker") = true) = True ∨ (decide (a = str "-dynamic-linker") = true) = False ∧
      (decide (a = str "--dynamic-linker") = true) = True := by
    by_cases first : a = str "-dynamic-linker"
    · exact .inl (by simp [first])
    · exact .inr ⟨by simp [first],by simp [word.resolve_left first]⟩
  simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,core.str.traits.PartialEqStr.eq,
    toStr_str,bind_ok,step,core.convert.IntoFrom.into,one,two,decide_false,Bool.false_eq_true,↓reduceIte,
    Option.isSome_none,Option.map_none,Option.getD_none]
  have done : (alloc.string.String.Insts.CoreConvertFromShared0Str.from x >>= fun w =>
      ok (core.result.Result.Ok (E := bald_args_plain.Refusal) bald_args_plain.Step.Handled,b.input,b.common,j',b.stack,
        ({b.layout with args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true}} :
          bald_args_state.ElfLayoutState (σ := σ)),b.link,b.dynamic,b.macho)) = ok (.Ok .Handled,b.input,b.common,j',b.stack,
        {b.layout with args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true}},
        b.link,b.dynamic,b.macho) := by rw [made]; exact bind_ok _ _
  refine Eq.trans ?_ done
  rcases is with is | ⟨no,is⟩
  · simp only [is,↓reduceIte,bind_ok]
    rfl
  · simp only [no,is,↓reduceIte,bind_ok]
    rfl

theorem took_value {a x : Str} {w : String} {ws : List Str} {b : Bald σ} {s t : State} {k : Nat} (h : Carries s b)
    (r : Spare b (k+1)) (n1 : pick scopes a = none) (n2 : pick sections a = none) (n3 : pick modes a = none)
    (n4 : pick removals a = none) {want : Want} (p : pick operands a = some want) (text : Text x w) (e : wanted want s w = .ok t) :
    ∃ b', Took a (x::ws) b ws b' ∧ Carries t b' ∧ Spare b' k := by
  obtain ⟨input,stack,common,layout,link,dynamic,macho⟩ := b
  obtain ⟨inputs,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader⟩ := h
  obtain ⟨room,r1,r2,r3⟩ := r
  simp only at ld64 out mode output entry dirs forced gc header finish r1 r2 r3 inputs room
  have less : Room input stack k := by
    refine ⟨?_,?_,?_,fun d gnu => ?_⟩
    · have := room.inputs; omega
    · have := room.stack; omega
    · have := room.ordinal; omega
    · have := room.depth d gnu; omega
  have same : ({common with mode := .Gnu g} : bald_args_state.CommonState) = common := by rw [← mode]
  have route {I : Type} (it : core.iter.traits.iterator.Iterator I Str) {j j' : I} {o} (e : operand x want = some o)
      (later : Free a) (step : it.next j = ok (some x,j')) :=
    route_value it (g := g) n3 p e later step
  cases want with
  | output =>
    cases e
    have later := not_forced p nofun nofun
    refine ⟨⟨input,stack,{common with args := {common.args with output := x.val, output_explicit := true}},layout,link,
      dynamic,macho⟩,fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,⟨x,text,rfl⟩,entry,dirs,forced,gc,header,finish,switches,loader⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega⟩⟩
    obtain ⟨j',step,rest⟩ := reads_next reads
    refine ⟨j',rest,?_⟩
    simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2,ld64,out,gnu,mode,
      route it rfl later step,output_path inputs.argv,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch]
  | entry =>
    have later := not_forced p nofun nofun
    cases y : symbol w with
    | error m => simp only [wanted,y] at e; cases e
    | ok start =>
    simp only [wanted,y] at e
    cases e
    refine ⟨⟨input,stack,{common with args := {common.args with entry := .CommandLine w}},layout,link,
      dynamic,macho⟩,fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,⟨w,rfl,y⟩,dirs,forced,gc,header,finish,switches,loader⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega⟩⟩
    obtain ⟨j',step,rest⟩ := reads_next reads
    refine ⟨j',rest,?_⟩
    simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2,ld64,out,gnu,mode,
      route it rfl later step,core.str.Str.is_empty,bald_args_output_mode.OutputMode.lld,
      bald_args_common.EntryPoint.set_cli,bald_args_common.EntryPoint.set_explicit,core.convert.IntoFrom.into,
      show alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w from text]
  | directory =>
    cases e
    have later := not_forced p nofun nofun
    obtain ⟨v,pushed,val⟩ := push_ok input.lib_dirs x.val (by omega)
    refine ⟨⟨{input with lib_dirs := v},stack,common,layout,link,dynamic,macho⟩,fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,?_,forced,gc,header,finish,switches,loader⟩,
      ⟨⟨less.inputs,less.stack,less.ordinal,less.depth⟩,?_,by simp only; omega,by simp only; omega⟩⟩
    · obtain ⟨j',step,rest⟩ := reads_next reads
      refine ⟨j',rest,?_⟩
      simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2,ld64,out,gnu,mode,
        route it rfl later step,output_path inputs.argv,core.result.Result.map_err,pushed,
        core.result.Result.Insts.CoreOpsTry.branch,same]
    · simp only [val]
      exact List.rel_append dirs (.cons ⟨x,text,rfl⟩ .nil)
    · simp only [val,List.length_append,List.length_singleton]
      omega
  | library =>
    cases e
    have later := not_forced p nofun nofun
    obtain ⟨y,v,made,pushed,is,room⟩ := push_ok' inputs room false (.library w)
    refine ⟨⟨{input with inputs := v},stack,common,layout,link,dynamic,macho⟩,fun it j reads => ?_,?_,
      ⟨room,by simp only; omega,by simp only; omega,by simp only; omega⟩⟩
    · obtain ⟨j',step,rest⟩ := reads_next reads
      refine ⟨j',rest,?_⟩
      simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2,ld64,out,gnu,mode,
        route it rfl later step,core.convert.IntoFrom.into,bald_args_state.InputState.push,made,pushed,same,
        show alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w from text]
    · refine ⟨is,⟨ld64,out,packs⟩,⟨g,mode,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [State.add,addInput_eq] <;> assumption
  | forced =>
    cases y : symbol w with
    | error m => simp only [wanted,y] at e; cases e
    | ok n =>
    simp only [wanted,y] at e
    cases e
    obtain ⟨z,copied,same'⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 x (fun _ _ => rfl))
    obtain ⟨v,pushed,val⟩ := push_ok dynamic.args.undefined z (by omega)
    have word : a = str "-u" ∨ a = str "--undefined" := by
      obtain ⟨w,m,rfl⟩ := pick_mem p
      simp only [operands,List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_false,and_true,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> simp
    refine ⟨⟨input,stack,common,layout,link,{dynamic with args := {dynamic.args with undefined := v}},macho⟩,
      fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,?_,gc,header,finish,switches,loader⟩,
      ⟨less,by simp only; omega,?_,by simp only; omega,by simp only; omega⟩⟩
    · obtain ⟨j',step,rest⟩ := reads_next reads
      refine ⟨j',rest,?_⟩
      have made : bald_script_name.Name.Insts.CoreConvertFromShared0Str.from x = ok z := by
        unfold bald_script_name.Name.Insts.CoreConvertFromShared0Str.from
        refine (bind_ok (x : Slice Std.U8) _).trans ?_
        simp only [copied,bind_ok]
      simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,core.str.traits.PartialEqStr.eq,toStr_str,
        bind_ok,step,core.convert.IntoFrom.into,Option.isSome_none,Option.map_none,Option.getD_none]
      have is : decide (a = str "-u") = true ∨ decide (a = str "-u") = false ∧ decide (a = str "--undefined") = true := by
        by_cases first : a = str "-u"
        · exact .inl (by simp [first])
        · exact .inr ⟨by simp [first],by simp [word.resolve_left first]⟩
      have done : (bald_script_name.Name.Insts.CoreConvertFromShared0Str.from x >>= fun n =>
          alloc.vec.Vec.push dynamic.args.undefined n >>= fun v =>
          ok (core.result.Result.Ok (E := bald_args_plain.Refusal) bald_args_plain.Step.Handled,input,common,j',stack,layout,link,
            ({dynamic with args := {dynamic.args with undefined := v}} : bald_args_state.ElfDynamicState (σ := σ)),macho)) =
          ok (.Ok .Handled,input,common,j',stack,layout,link,
            {dynamic with args := {dynamic.args with undefined := v}},macho) := by
        rw [made]
        refine (bind_ok _ _).trans ?_
        rw [pushed]
        exact bind_ok _ _
      refine Eq.trans ?_ done
      rcases is with is | ⟨no,is⟩
      · simp only [is,↓reduceIte,bind_ok]
        rfl
      · simp only [no,is,Bool.false_eq_true,↓reduceIte,bind_ok]
        rfl
    · simp only [val]
      refine List.rel_append forced (.cons ?_ .nil)
      have : z.val = x.val := by rw [same']; rfl
      simpa only [Symbol,this] using symbol_bytes y text
    · simp only [val,List.length_append,List.length_singleton]
      omega
  | loader =>
    cases e
    exact ⟨_,took_loader n1 n2 n4 p text,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,
        rfl,fun _ e => by cases e; rfl⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega⟩⟩

#print axioms took_scope
#print axioms took_section
#print axioms took_removal
#print axioms took_mode
#print axioms took_loader
#print axioms took_value
#print axioms parse_switch
#print axioms set_switch
end CommandOptions
