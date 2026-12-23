import MachoLinkImageBytes
import MachoLinkReadTbd

/-! The command line. An option that cannot change what the output means is
accepted. Any other that this linker does not implement is an error. -/
namespace MachoLink
open CoreLink

inductive Kind where
  | program | library | bundle
  deriving DecidableEq, Repr, Inhabited

/-- MH_EXECUTE, MH_DYLIB or MH_BUNDLE. -/
def Kind.code : Kind → Nat
  | .program => 2
  | .library => 6
  | .bundle => 8

/-- A file that the command line or an object asks for. -/
inductive Request where
  | path (path : String) (whole : Bool) (loading : Loading)
  /-- `-lNAME`. -/
  | named (name : String) (whole : Bool) (loading : Loading)
  | framework (name : String) (loading : Loading)
  deriving DecidableEq, Repr, Inhabited

structure Options where
  arch : Option Arch := none
  platform : Option Platform := none
  kind : Kind := .program
  output : String := "a.out"
  requests : Array Request := #[]
  roots : List String := []
  /-- -L and -F, before `roots` apply. -/
  libraries : List String := []
  frameworks : List String := []
  /-- -Z: do not search the system's directories. -/
  bare : Bool := false
  entry : String := "_main"
  /-- -u. -/
  wanted : List String := []
  /-- `-undefined dynamic_lookup`. -/
  lookup : Bool := false
  /-- -U: names that dyld may look up anywhere. -/
  dynamic : List String := []
  loader : Option String := none
  install : Option String := none
  current : Nat := 0
  compatibility : Nat := 0
  runpaths : List String := []
  client : Option String := none
  collect : Bool := false
  collectLibraries : Bool := false
  all : Bool := false
  /-- -S and -x. -/
  stripDebug : Bool := false
  stripLocals : Bool := false
  /-- Patterns of names. Files are read later. -/
  exported : List String := []
  exportedFiles : List String := []
  unexported : List String := []
  unexportedFiles : List String := []
  /-- Names from libraries to pass on. -/
  reexported : List String := []
  reexportedFiles : List String := []
  /-- A symbol, and another name for it. -/
  aliases : List (String × String) := []
  aliasFiles : List String := []
  padding : Nat := 32
  longNames : Bool := false
  chains : Option Bool := none
  /-- An ad-hoc signature. -/
  signed : Option Bool := none
  stack : Nat := 0
  strippable : Bool := false
  /-- -export_dynamic: keep all that a program exports. -/
  offering : Bool := false
  dylibsFirst : Bool := false
  /-- -ObjC: load archive members with classes, categories or Swift. -/
  objc : Bool := false
  /-- -force_load_swift_libs: load all of Swift's libraries that objects ask for. -/
  swift : Bool := false
  /-- -no_implicit_dylibs: do not load a library only because another passes it on. -/
  umbrellas : Bool := false
  /-- -objc_stubs_small. -/
  smallStubs : Bool := false
  deriving Inhabited

namespace Options
open Read

/-- A number in hexadecimal, with or without `0x`. -/
def hexadecimal (s : String) : Result Nat := do
  let digits := (((s.dropPrefix "0x").toString).dropPrefix "0X").toString.toList
  require (!digits.isEmpty) s!"invalid number {s}"
  digits.foldlM (init := 0) fun n c =>
    if '0' ≤ c && c ≤ '9' then .ok (16*n+(c.toNat-48))
    else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then .ok (16*n+(c.toLower.toNat-87))
    else .error s!"invalid number {s}"

def readPlatform (name minimum sdk : String) : Result Platform := do
  let id ← match name.toNat?, platformNames.lookup name with
    | some n, _ | none, some n => pure n
    | _, _ => throw s!"unknown platform {name}"
  return ⟨id,← readVersion minimum,← readVersion sdk⟩

/-- How each prefix of an option for a library loads it. -/
def loadings : List (String × Loading) :=
  [("",.regular),("needed",.regular),("weak",.weak),("reexport",.reexport),("upward",.upward)]

/-- Options without an argument that make no difference to what the output
does. `-dynamic` is the default. The others are for messages,
for speed, or for smaller outputs. -/
def quiet : List String := [
  "-demangle","-dynamic","-w","-no_deduplicate","-deduplicate","-search_paths_first","-no_eh_labels",
  "-function_starts","-data_in_code_info","-no_weak_imports_warning","-no_warn_duplicate_libraries",
  "-noall_load","-ignore_auto_link_option_errors",
  "-objc_category_merging","-no_objc_category_merging","-objc_relative_method_lists","-no_objc_relative_method_lists"]

/-- The same, with one argument. Two configure LLVM, which only compiles LTO input. The
last names a Swift module for debuggers. -/
def quietPair : List String := ["-mllvm","-lto_library","-add_ast_path"]

def request (o : Options) (r : Request) : Options := { o with requests := o.requests.push r }

/-- An option for a library or framework, if it is one. -/
def libraryOption (o : Options) (arg : String) (rest : List String) : Result (Option (Options × List String)) := do
  if let some name := arg.dropPrefix? "-l" then
    if arg != "-lto_library" then return some (o.request (.named name.toString false .regular),rest)
  for (word,loading) in loadings do
    if word != "" then
      if let some name := arg.dropPrefix? s!"-{word}-l" then
        return some (o.request (.named name.toString false loading),rest)
      if arg == s!"-{word}_library" then
        let path::rest := rest | throw s!"missing argument of {arg}"
        return some (o.request (.path path false loading),rest)
    if arg == (if word == "" then "-framework" else s!"-{word}_framework") then
      let name::rest := rest | throw s!"missing argument of {arg}"
      return some (o.request (.framework name loading),rest)
  return none

/-- Take in the first arguments. -/
def step (o : Options) (arg : String) (rest : List String) : Result (Options × List String) := do
  if let some r ← o.libraryOption arg rest then return r
  let flag := fun (o : Options) => (return (o,rest) : Result (Options × List String))
  let value := fun (f : String → Result Options) => do
    let x::rest := rest | throw s!"missing argument of {arg}"
    return (← f x,rest)
  -- `-Ldir`, or `-L dir`.
  let joined := fun (length : Nat) (f : String → Options) =>
    if arg.length > length then flag (f (arg.drop length).toString) else value fun x => return f x
  if !arg.startsWith "-" then return (o.request (.path arg false .regular),rest)
  if arg.startsWith "-L" then return ← joined 2 fun x => { o with libraries := o.libraries ++ [x] }
  if arg.startsWith "-F" then return ← joined 2 fun x => { o with frameworks := o.frameworks ++ [x] }
  if quiet.contains arg || arg.startsWith "--threads=" then return (o,rest)
  if quietPair.contains arg then return ← value fun _ => return o
  -- How hard to try for a small output. Clang passes its own level.
  if let some level := arg.dropPrefix? "-O" then
    if level.toString.isNat then return (o,rest)
  match arg with
  | "-arch" => value fun x => do
    let some a := [("arm64",Arch.arm64),("x86_64",.x64),("arm64e",.arm64e)].lookup x | throw s!"unsupported architecture {x}"
    return { o with arch := some a }
  | "-platform_version" => match rest with
    | name::minimum::sdk::rest => return ({ o with platform := some (← readPlatform name minimum sdk) },rest)
    | _ => throw "missing argument of -platform_version"
  | "-macosx_version_min" | "-macos_version_min" => value fun x => do
    return { o with platform := some ⟨1,← readVersion x,← readVersion x⟩ }
  | "-syslibroot" => value fun x => return { o with roots := o.roots ++ (if x == "/" then [] else [(x.dropEndWhile '/').toString]) }
  | "-Z" => flag { o with bare := true }
  | "-o" => value fun x => return { o with output := x }
  | "-execute" => flag { o with kind := .program }
  | "-dylib" => flag { o with kind := .library }
  | "-bundle" => flag { o with kind := .bundle }
  | "-bundle_loader" => value fun x => return { o with loader := some x }
  | "-dylib_install_name" | "-install_name" => value fun x => return { o with install := some x }
  | "-dylib_current_version" | "-current_version" => value fun x => return { o with current := ← readVersion x }
  | "-dylib_compatibility_version" | "-compatibility_version" => value fun x =>
    return { o with compatibility := ← readVersion x }
  | "-client_name" => value fun x => return { o with client := some x }
  | "-rpath" => value fun x => return { o with runpaths := o.runpaths ++ [x] }
  | "-force_load" => value fun x => return o.request (.path x true .regular)
  | "-all_load" => flag { o with all := true }
  | "-e" => value fun x => return { o with entry := named x }
  | "-u" => value fun x => return { o with wanted := o.wanted ++ [named x] }
  | "-U" => value fun x => return { o with dynamic := o.dynamic ++ [named x] }
  | "-undefined" => value fun
    | "error" => return { o with lookup := false }
    | "dynamic_lookup" => return { o with lookup := true }
    | x => throw s!"unsupported option -undefined {x}"
  | "-dead_strip" => flag { o with collect := true }
  | "-dead_strip_dylibs" => flag { o with collectLibraries := true }
  | "-S" => flag { o with stripDebug := true }
  | "-x" => flag { o with stripLocals := true }
  | "-exported_symbol" => value fun x => return { o with exported := o.exported ++ [named x] }
  | "-exported_symbols_list" => value fun x => return { o with exportedFiles := o.exportedFiles ++ [x] }
  | "-unexported_symbol" => value fun x => return { o with unexported := o.unexported ++ [named x] }
  | "-unexported_symbols_list" => value fun x => return { o with unexportedFiles := o.unexportedFiles ++ [x] }
  | "-reexported_symbols_list" => value fun x => return { o with reexportedFiles := o.reexportedFiles ++ [x] }
  | "-alias" => match rest with
    | target::name::rest => return ({ o with aliases := o.aliases ++ [(named target,named name)] },rest)
    | _ => throw "missing argument of -alias"
  | "-alias_list" => value fun x => return { o with aliasFiles := o.aliasFiles ++ [x] }
  | "-headerpad" => value fun x => return { o with padding := ← hexadecimal x }
  | "-headerpad_max_install_names" => flag { o with longNames := true }
  | "-fixup_chains" => flag { o with chains := some true }
  | "-no_fixup_chains" => flag { o with chains := some false }
  | "-adhoc_codesign" => flag { o with signed := some true }
  | "-no_adhoc_codesign" => flag { o with signed := some false }
  | "-stack_size" => value fun x => return { o with stack := ← hexadecimal x }
  | "-mark_dead_strippable_dylib" => flag { o with strippable := true }
  | "-export_dynamic" => flag { o with offering := true }
  | "-ObjC" => flag { o with objc := true }
  | "-force_load_swift_libs" => flag { o with swift := true }
  | "-no_implicit_dylibs" => flag { o with umbrellas := true }
  | "-objc_stubs_small" => flag { o with smallStubs := true }
  | "-objc_stubs_fast" => flag { o with smallStubs := false }
  | "-objc_abi_version" => value fun x => do
    require (x == "2") s!"unsupported version {x} of the Objective-C ABI"
    return o
  | "-search_dylibs_first" => flag { o with dylibsFirst := true }
  | _ => throw s!"unsupported option {arg}"

/-- `fuel` is the number of arguments, of which each step takes one or more. -/
def from_ (o : Options) : Nat → List String → Result Options
  | _, [] => .ok o
  | 0, arg::_ => .error s!"unexpected argument {arg}"
  | fuel+1, arg::rest => do
    let (o,rest) ← o.step arg rest
    o.from_ fuel rest

/-- Reject options that contradict each other or the kind of the output. -/
def settle (o : Options) : Result Options := do
  let some arch := o.arch | throw "missing -arch"
  require (arch != .arm64e) s!"linking for {archName arch} is unsupported"
  require o.platform.isSome "missing -platform_version"
  require (o.exported.isEmpty && o.exportedFiles.isEmpty || o.unexported.isEmpty && o.unexportedFiles.isEmpty)
    "names can be exported or unexported, not both"
  require (o.kind == .library || o.reexportedFiles.isEmpty) "only a dylib can pass on symbols of other libraries"
  require (o.loader.isNone || o.kind == .bundle) "-bundle_loader needs -bundle"
  require (o.kind == .library || o.install.isNone && !o.strippable) "the output is not a dylib"
  require (o.kind == .program || o.stack == 0) "-stack_size needs a program"
  require (o.stack%arch.page == 0) "the stack size is not a multiple of the page size"
  return o

def parse (args : List String) : Result Options := do settle (← ({} : Options).from_ args.length args)

/-- The options of an LC_LINKER_OPTION, which can only ask for libraries. -/
def requests_ (args : List String) : Result (Array Request) := do
  let rec go : Nat → List String → Options → Result Options
    | _, [], o => .ok o
    | 0, arg::_, _ => .error s!"unexpected argument {arg}"
    | fuel+1, arg::rest, o => do
      let some (o,rest) ← o.libraryOption arg rest | throw s!"unsupported option {arg} in an object"
      go fuel rest o
  return (← go args.length args {}).requests

/-! Patterns of names -/

/-- `*`, `?` and `[a-z]`, as in a shell. -/
def glob : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _, [], cs => cs.isEmpty
  | fuel+1, '*'::ps, cs => glob fuel ps cs || (match cs with | [] => false | _::cs => glob fuel ('*'::ps) cs)
  | fuel+1, '?'::ps, _::cs => glob fuel ps cs
  | fuel+1, '['::ps, c::cs =>
    let set := ps.takeWhile (· != ']')
    if set.length == ps.length then c == '[' && glob fuel ps cs
    else
      let (out,set) := match set with | '^'::r | '!'::r => (true,r) | r => (false,r)
      within c set != out && glob fuel (ps.drop ((ps.takeWhile (· != ']')).length+1)) cs
  | fuel+1, p::ps, c::cs => p == c && glob fuel ps cs
  | _, _::_, [] => false
where
  within (c : Char) : List Char → Bool
    | a::'-'::b::r => (a ≤ c && c ≤ b) || within c r
    | a::r => a == c || within c r
    | [] => false

def literal (pattern : String) : Bool := pattern.toList.all fun c => c != '*' && c != '?' && c != '['

def matches_ (pattern name : String) : Bool :=
  if literal pattern then pattern == name
  else glob (2*(pattern.length+name.length)+2) pattern.toList name.toList

/-- One name on each line. `#` starts a comment. -/
def patterns (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    let line := ((line.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then none else some (named line)

/-- Two names on each line: a symbol and its alias. -/
def aliasList (text : String) : Result (List (String × String)) :=
  (patterns text).mapM fun line =>
    match (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty) with
    | [target,name] => .ok (target,name)
    | _ => .error s!"expected a symbol and its alias, not {line}"

/-- Whether chained fixups are the default. Older systems cannot read them. -/
def chained (arch : Arch) (p : Platform) : Bool :=
  let major := p.minimum/2^16
  match p.id with
  | 1 => major ≥ if arch == .x64 then 13 else 12
  | 2 => p.minimum ≥ 0xd0400
  | 3 => major ≥ 14
  | 4 => major ≥ 7
  | 6 => major ≥ 15
  | 7 | 8 => major ≥ 16
  | 9 => major ≥ 9
  | _ => true

/-- Whether the system can protect `__DATA_CONST` once it is filled in. -/
def protects (p : Platform) : Bool :=
  match p.id with
  | 1 => p.minimum ≥ 0xa0f00
  | 2 | 3 | 7 | 8 => p.minimum ≥ 0xd0000
  | 4 | 9 => p.minimum ≥ 0x60000
  | _ => true

end Options
end MachoLink
