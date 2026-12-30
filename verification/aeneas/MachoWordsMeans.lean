import ArgsMachoWords
import RustText
import MachoLinkBaldOptions

/-! What the state of Bald's option parser stands for among the options of the Lean linker. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText bald_args_state bald_args_common bald_args_macho
open bald_args_parse_macho.dylib_versions (DylibVersions Fields Operand)
variable {σ : Type} [Foreign σ]

structure State (σ : Type) [Foreign σ] where
  input : InputState
  common : CommonState (σ := σ)
  link : ElfLinkState
  dynamic : ElfDynamicState (σ := σ)
  macho : MachoArgs (σ := σ)
  versions : DylibVersions

def arch : MachoLink.Arch → TargetArch
  | .arm64 => .Arm64
  | .arm64e => .Arm64e
  | .x64 => .X86_64

/-- What `mode` asks for. -/
def requests (mode : bald_args_output_mode.OutputMode) : Bool × Bool × Bool :=
  match mode with
  | .Gnu g => match g with
    | .Executable _ => (false,false,false)
    | .Pie _ => (false,true,false)
    | .Shared => (true,false,false)
    | .Relocatable _ => (false,false,true)
  | .Lld r => (r.shared,r.pie,r.relocatable)
  | .GnuPlatform p | .LldPlatform p => (p.requests.shared,p.requests.pie,p.requests.relocatable)

def kind (shared bundle : Bool) : MachoLink.Kind := if bundle then .bundle else if shared then .library else .program

/-- What input `n` of Bald asks for. `passed` and `up` are the lists of its inputs to pass on or to load upward. -/
structure Asked (passed up : List Std.Usize) (n : Nat) (x : Input) (loading : MachoLink.Loading) (whole : Bool) : Prop where
  weak : x.weak = (loading == .weak)
  reexport : (∃ i ∈ passed, i.val = n) ↔ loading = .reexport
  upward : (∃ i ∈ up, i.val = n) ↔ loading = .upward
  whole : x.whole_archive = whole
  ordinary : x.script_applied = false ∧ x.lazy = false ∧ x.binary = false ∧ x.link_static = false

def Same (passed up : List Std.Usize) (n : Nat) (x : Input) : MachoLink.Request → Prop
  | .path p whole loading => (∃ c, x.kind = .File c ∧ match c with | .Borrowed a => Text a p | .Owned w => w = p) ∧ Asked passed up n x loading whole
  | .named w whole loading => x.kind = .Lib w ∧ Asked passed up n x loading whole
  | .framework w loading => x.kind = .Framework w ∧ Asked passed up n x loading false

/-- A version option, which is read after the last word. -/
def Later (o : Option Operand) (n : Nat) : Prop :=
  match o with
  | none => n = 0
  | some o => ∃ w, Text o.value w ∧ MachoLink.Read.readVersion w = .ok n

/-- A file has this text, as Rust reads it. -/
def Content (file text : String) : Prop := ∃ (a : Str) (v : alloc.vec.Vec Std.U8), Text a file ∧ bald_args_macho_settings.lists.contents (σ := σ) a = ok (.Ok v) ∧ v.val = bytes text

/-- A pattern from the word that gives it. -/
def Pattern_ (p : bald_symbol_pattern.bytes.BytePattern (σ := σ)) (w : String) : Prop :=
  ∃ v b, b.val = bytes v ∧ bald_symbol_pattern.bytes.BytePattern.parse b = ok (.Ok p) ∧ w = CoreLink.named v

/-- Patterns from words, and from files with a text. Their order makes no difference, and Bald keeps that of the command. -/
def Patterns (ps : Option (alloc.vec.Vec (bald_symbol_pattern.bytes.BytePattern (σ := σ)))) (ws files : List String) : Prop :=
  match ps with
  | none => ws = [] ∧ files = []
  | some ps => ¬ (ws = [] ∧ files = []) ∧ ∀ texts, List.Forall₂ (Content (σ := σ)) files texts →
      ∃ all, all.Perm (ws ++ (texts.map MachoLink.Options.patterns).flatten) ∧ List.Forall₂ Pattern_ ps.val all

/-- The platform. The older options that the Lean linker knows are those for macOS. -/
def Aimed (q : PlatformOptions) (o : MachoLink.Options) : Prop :=
  q.variant = none ∧ q.sdk_version = none ∧ match o.platform with
    | none => q.source = .Default ∧ o.exact = false
    | some p => q.source = (if o.exact then .Explicit else .Legacy) ∧ (q.version.1.val,q.version.2.1.val,q.version.2.2.val) = (p.id,p.minimum,p.sdk) ∧
        (o.exact = false → p.id = 1)

/-- Every setting that these options don't change keeps its value. -/
def unchanged (m : MachoArgs (σ := σ)) : MachoArgs (σ := σ) :=
  { m with
    framework_dirs := .new _, arch := none, dead_strip := false, bundle := false, static_executable := false, objc_load := false, objc_stubs_small := false
    undefined := .Error, syslibroot := .new _, platform := ⟨(0#u32,0#u32,0#u32),none,none,.Default⟩, fixup_chains := none
    exported_symbols := none, no_exported_symbols := false, unexported_symbols := none, reexported_symbols := none, search_dylibs_first := false, dead_strippable_dylib := false
    stack_size := none, dynamic_lookup := .new _, dead_strip_dylibs := false, reexport_inputs := .new _, upward_inputs := .new _
    bundle_loader := none, no_adhoc_codesign := none, all_load := false, no_default_search := false, client_name := none
    force_load_swift_libs := false, export_dynamic := false, no_implicit_dylibs := false, headerpad := none, headerpad_max := false
    aliases := .new _
    -- The next make no difference to what the output does, or follow from the others.
    ld64_syntax := true, output_option := none, needed_inputs := .new _, demangle := false, warnings := .new _, optimize := 0#u8, deduplicate := none
    warn_duplicate_libraries := false, no_function_starts := none, no_data_in_code := none, ast_paths := .new _
    negatable_refusals := ⟨false,false⟩ }

/-- `m` is what Bald began with. -/
structure Means (m : MachoArgs (σ := σ)) (s : State σ) (o : MachoLink.Options) : Prop where
  native : s.input.native_argv.active = false
  plain : s.input.whole_archive = false ∧ s.input.binary_format = false ∧ s.input.link_static = false ∧
    bald_args_brackets.InputGroups.lazy s.input.groups = ok false ∧ ∃ g, bald_args_brackets.InputGroups.operand_group s.input.groups = ok g
  syntax_ : s.macho.ld64_syntax = true
  rest : unchanged s.macho = unchanged m
  arch : s.macho.arch = o.arch.map arch
  platform : Aimed s.macho.platform o
  kind : kind (requests s.common.mode).1 s.macho.bundle = o.kind ∧ (requests s.common.mode).2.2 = false ∧
    (s.macho.bundle = true → (requests s.common.mode).1 = true) ∧ s.macho.static_executable = false
  output : s.common.args.output = bytes o.output
  size : s.input.inputs.val.length = o.requests.size
  requests : ∀ n x r, s.input.inputs.val[n]? = some x → o.requests[n]? = some r → Same s.macho.reexport_inputs.val s.macho.upward_inputs.val n x r
  early : (∀ i ∈ s.macho.reexport_inputs.val, i.val < o.requests.size) ∧ ∀ i ∈ s.macho.upward_inputs.val, i.val < o.requests.size
  hidden : s.macho.hidden_inputs = m.hidden_inputs
  roots : s.macho.syslibroot.val = o.roots.map bytes
  libraries : s.input.lib_dirs.val = o.libraries.map bytes
  frameworks : s.macho.framework_dirs.val = o.frameworks.map bytes
  bare : s.macho.no_default_search = o.bare
  entry : match s.common.args.entry with
    | .DriverDefault => o.entry = "_main"
    | .CommandLine w => o.entry = CoreLink.named w
    | _ => False
  wanted : List.Forall₂ (fun n w => ∃ a v, bald_script_name.Name.Insts.CoreConvertFromShared0Str.from a = ok n ∧ Text a v ∧ w = CoreLink.named v)
    s.dynamic.args.undefined.val o.wanted
  lookup : s.macho.undefined = if o.lookup then .DynamicLookup else .Error
  dynamic : s.macho.dynamic_lookup.val.map CoreLink.named = o.dynamic
  loader : s.macho.bundle_loader = o.loader.map bytes
  install : s.common.args.soname = o.install
  later : s.macho.current_version = none ∧ s.macho.compatibility_version = none
  versions : ∃ f, s.versions = .Ok f ∧ Later f.current o.current ∧ Later f.compatibility o.compatibility
  runpaths : s.common.args.rpath.val = o.runpaths
  client : s.macho.client_name = o.client
  collect : s.macho.dead_strip = o.collect
  collectLibraries : s.macho.dead_strip_dylibs = o.collectLibraries
  all : s.macho.all_load = o.all
  stripDebug : s.common.args.strip_debug = o.stripDebug
  stripLocals : s.common.args.discard_locals = o.stripLocals
  exported : Patterns s.macho.exported_symbols o.exported o.exportedFiles ∧ s.macho.no_exported_symbols = false
  unexported : Patterns s.macho.unexported_symbols o.unexported o.unexportedFiles
  reexported : Patterns s.macho.reexported_symbols [] o.reexportedFiles
  aliases : ∀ texts lists, List.Forall₂ (Content (σ := σ)) o.aliasFiles texts → texts.mapM MachoLink.Options.aliasList = .ok lists →
    (s.macho.aliases.val.map fun p => (CoreLink.named p.1,CoreLink.named p.2)).Perm (o.aliases ++ lists.flatten)
  padding : (match s.macho.headerpad with | none => 32 | some n => n.val) = o.padding
  longNames : s.macho.headerpad_max = o.longNames
  chains : s.macho.fixup_chains = o.chains
  signed : s.macho.no_adhoc_codesign = o.signed.map (!·)
  stack : (match s.macho.stack_size with | none => 0 | some n => n.val) = o.stack
  strippable : s.macho.dead_strippable_dylib = o.strippable
  offering : s.macho.export_dynamic = o.offering
  dylibsFirst : s.macho.search_dylibs_first = o.dylibsFirst
  objc : s.macho.objc_load = o.objc
  swift : s.macho.force_load_swift_libs = o.swift
  umbrellas : s.macho.no_implicit_dylibs = o.umbrellas
  smallStubs : s.macho.objc_stubs_small = o.smallStubs

end bald_args_macho_words
