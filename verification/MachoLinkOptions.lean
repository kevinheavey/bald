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
  /-- From `-platform_version`, not an older option, which names no SDK. -/
  exact : Bool := false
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

/-- What follows a prefix. -/
def after (prefix_ s : String) : Option String :=
  if prefix_.toList.isPrefixOf s.toList then some (String.ofList (s.toList.drop prefix_.toList.length)) else none

/-- The value of a hexadecimal digit. -/
def nibble (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat-48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat-87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat-55)
  else none

/-- A number in hexadecimal, with or without `0x`. It has to fit in 64 bits. -/
def hexadecimal (s : String) : Result Nat := do
  let digits := (((after "0x" s) <|> (after "0X" s)).getD s).toList
  let some n := digits.foldlM (init := 0) fun n c => (nibble c).map (16*n+·) | throw s!"invalid number {s}"
  require (!digits.isEmpty && n < 2^64) s!"invalid number {s}"
  return n

/-- The number of a platform, which may be spelled as one. -/
def platformId (spelled : String) : Result Nat :=
  match decimal spelled.toList, platformNames.lookup spelled with
  | some n, _ | none, some n => .ok n
  | none, none => .error s!"unknown platform {spelled}"

def readPlatform (platform minimum sdk : String) : Result Platform := do
  return ⟨← platformId platform,← readVersion minimum,← readVersion sdk⟩

def request (o : Options) (r : Request) : Options := { o with requests := o.requests.push r }

/-- Options for a library or framework that take its name or path as an argument. -/
def libraries_ : List (String × (String → Request)) := [
  ("-framework",(.framework · .regular)),
  ("-needed_library",(.path · false .regular)), ("-needed_framework",(.framework · .regular)),
  ("-weak_library",(.path · false .weak)), ("-weak_framework",(.framework · .weak)),
  ("-reexport_library",(.path · false .reexport)), ("-reexport_framework",(.framework · .reexport)),
  ("-upward_library",(.path · false .upward)), ("-upward_framework",(.framework · .upward))]

/-- Options that a library's name follows in the same word. -/
def joinedLibraries : List (String × Loading) :=
  [("-needed-l",.regular),("-weak-l",.weak),("-reexport-l",.reexport),("-upward-l",.upward),("-l",.regular)]

/-- An option for a library or framework, if it is one. -/
def libraryOption (o : Options) (arg : String) (rest : List String) : Result (Option (Options × List String)) :=
  match libraries_.lookup arg, rest with
  | some f, x::rest => .ok (some (o.request (f x),rest))
  | some _, [] => .error s!"missing argument of {arg}"
  | none, _ =>
    -- Three old options start with `-l` too.
    if (after "-lazy" arg).isSome || arg == "-load_hidden" then .ok none
    else .ok (joinedLibraries.findSome? fun (word,loading) => (after word arg).map fun x => (o.request (.named x false loading),rest))

/-- Options without an argument that make no difference to what the output
does. `-dynamic` is the default. The others are for messages,
for speed, or for smaller outputs. -/
def quiet : List String := [
  "-demangle","-dynamic","-w","-no_deduplicate","-deduplicate","-no_eh_labels",
  "-function_starts","-data_in_code_info","-no_warn_duplicate_libraries",
  "-objc_category_merging","-no_objc_category_merging","-objc_relative_method_lists","-no_objc_relative_method_lists"]

/-- The same, with one argument. Two configure LLVM, which only compiles LTO input. The
last names a Swift module for debuggers. -/
def quietPair : List String := ["-mllvm","-lto_library","-add_ast_path"]

/-- What each option without an argument changes. The last of a pair counts. -/
def flags : List (String × (Options → Options)) := [
  ("-Z",fun o => { o with bare := true }),
  ("-execute",fun o => { o with kind := .program }),
  ("-dylib",fun o => { o with kind := .library }),
  ("-bundle",fun o => { o with kind := .bundle }),
  ("-all_load",fun o => { o with all := true }),
  ("-noall_load",fun o => { o with all := false }),
  ("-dead_strip",fun o => { o with collect := true }),
  ("-dead_strip_dylibs",fun o => { o with collectLibraries := true }),
  ("-S",fun o => { o with stripDebug := true }),
  ("-x",fun o => { o with stripLocals := true }),
  ("-headerpad_max_install_names",fun o => { o with longNames := true }),
  ("-fixup_chains",fun o => { o with chains := some true }),
  ("-no_fixup_chains",fun o => { o with chains := some false }),
  ("-adhoc_codesign",fun o => { o with signed := some true }),
  ("-no_adhoc_codesign",fun o => { o with signed := some false }),
  ("-mark_dead_strippable_dylib",fun o => { o with strippable := true }),
  ("-export_dynamic",fun o => { o with offering := true }),
  ("-ObjC",fun o => { o with objc := true }),
  ("-force_load_swift_libs",fun o => { o with swift := true }),
  ("-no_implicit_dylibs",fun o => { o with umbrellas := true }),
  ("-objc_stubs_small",fun o => { o with smallStubs := true }),
  ("-objc_stubs_fast",fun o => { o with smallStubs := false }),
  ("-search_dylibs_first",fun o => { o with dylibsFirst := true }),
  ("-search_paths_first",fun o => { o with dylibsFirst := false })]

/-- Take a version for a platform. An option of the older kind doesn't count beside `-platform_version`. -/
def target (o : Options) (p : Platform) (exact : Bool) : Result Options := do
  if o.exact && !exact then return o
  require (o.platform.all (·.id == p.id)) "an output for two platforms is unsupported"
  return { o with platform := some p, exact }

/-- What each option with one argument changes. -/
def values : List (String × (Options → String → Result Options)) := [
  ("-arch",fun o x => do
    let some a := [("arm64",Arch.arm64),("x86_64",.x64),("arm64e",.arm64e)].lookup x | throw s!"unsupported architecture {x}"
    return { o with arch := some a }),
  ("-macosx_version_min",fun o x => do o.target ⟨1,← readVersion x,← readVersion x⟩ false),
  ("-macos_version_min",fun o x => do o.target ⟨1,← readVersion x,← readVersion x⟩ false),
  ("-syslibroot",fun o x => return { o with roots := o.roots ++ [x] }),
  ("-L",fun o x => return { o with libraries := o.libraries ++ [x] }),
  ("-F",fun o x => return { o with frameworks := o.frameworks ++ [x] }),
  ("-o",fun o x => do
    require (x != "") "empty name of the output"
    return { o with output := x }),
  ("-bundle_loader",fun o x => return { o with loader := some x }),
  ("-dylib_install_name",fun o x => return { o with install := some x }),
  ("-install_name",fun o x => return { o with install := some x }),
  ("-dylib_current_version",fun o x => return { o with current := ← readVersion x }),
  ("-current_version",fun o x => return { o with current := ← readVersion x }),
  ("-dylib_compatibility_version",fun o x => return { o with compatibility := ← readVersion x }),
  ("-compatibility_version",fun o x => return { o with compatibility := ← readVersion x }),
  ("-client_name",fun o x => return { o with client := some x }),
  ("-rpath",fun o x => return { o with runpaths := o.runpaths ++ [x] }),
  ("-force_load",fun o x => return o.request (.path x true .regular)),
  ("-e",fun o x => do
    require (x != "") "empty name of the entry point"
    return { o with entry := named x }),
  ("-u",fun o x => return { o with wanted := o.wanted ++ [named x] }),
  ("-U",fun o x => return { o with dynamic := o.dynamic ++ [named x] }),
  ("-undefined",fun o x => match x with
    | "error" => return { o with lookup := false }
    | "dynamic_lookup" => return { o with lookup := true }
    | x => throw s!"unsupported option -undefined {x}"),
  ("-exported_symbol",fun o x => return { o with exported := o.exported ++ [named x] }),
  ("-exported_symbols_list",fun o x => return { o with exportedFiles := o.exportedFiles ++ [x] }),
  ("-unexported_symbol",fun o x => return { o with unexported := o.unexported ++ [named x] }),
  ("-unexported_symbols_list",fun o x => return { o with unexportedFiles := o.unexportedFiles ++ [x] }),
  ("-reexported_symbols_list",fun o x => return { o with reexportedFiles := o.reexportedFiles ++ [x] }),
  ("-alias_list",fun o x => return { o with aliasFiles := o.aliasFiles ++ [x] }),
  ("-headerpad",fun o x => return { o with padding := ← hexadecimal x }),
  ("-stack_size",fun o x => return { o with stack := ← hexadecimal x }),
  ("-objc_abi_version",fun o x => do
    require (x == "2") s!"unsupported version {x} of the Objective-C ABI"
    return o)]

/-- An option with its value in the same word, or for a library. -/
def joined (o : Options) (arg : String) (rest : List String) : Result (Options × List String) :=
  match o.libraryOption arg rest with
  | .error e => .error e
  | .ok (some r) => .ok r
  | .ok none =>
    match after "-L" arg, after "-F" arg with
    | some x, _ => .ok ({ o with libraries := o.libraries ++ [x] },rest)
    | none, some x => .ok ({ o with frameworks := o.frameworks ++ [x] },rest)
    | none, none =>
      -- How hard to try for a small output. Clang passes its own level.
      if (after "-O" arg).any (decimal ·.toList |>.isSome) || (after "--threads=" arg).isSome then .ok (o,rest)
      else .error s!"unsupported option {arg}"

/-- Take in the first arguments. -/
def step (o : Options) (arg : String) (rest : List String) : Result (Options × List String) :=
  if arg = "" then .error "empty argument"
  else if !"-".toList.isPrefixOf arg.toList then .ok (o.request (.path arg false .regular),rest)
  else if arg ∈ quiet then .ok (o,rest)
  else match flags.lookup arg, values.lookup arg, rest with
    | some f, _, _ => .ok (f o,rest)
    | none, some f, x::rest => (f o x).map (·,rest)
    | none, some _, [] => .error s!"missing argument of {arg}"
    | none, none, _ =>
      if arg ∈ quietPair ∨ arg = "-platform_version" ∨ arg = "-alias" then
        match arg, rest with
        | "-platform_version", name::minimum::sdk::rest => do return (← o.target (← readPlatform name minimum sdk) true,rest)
        | "-platform_version", _ => .error s!"missing argument of {arg}"
        | "-alias", target::name::rest => .ok ({ o with aliases := o.aliases ++ [(named target,named name)] },rest)
        | "-alias", _ => .error s!"missing argument of {arg}"
        | _, _::rest => .ok (o,rest)
        | _, [] => .error s!"missing argument of {arg}"
      else o.joined arg rest

/-- `fuel` is the number of arguments, of which each step takes one or more. -/
def from_ (o : Options) : Nat → List String → Result Options
  | _, [] => .ok o
  | 0, arg::_ => .error s!"unexpected argument {arg}"
  | fuel+1, arg::rest => do
    let (o,rest) ← o.step arg rest
    o.from_ fuel rest

/-- What precedes a suffix. -/
def before (suffix s : String) : Option String :=
  if suffix.toList.isSuffixOf s.toList then some (String.ofList (s.toList.take (s.toList.length-suffix.toList.length))) else none

/-- The last part of a path, without final slashes. -/
def lastPart (path : String) : Option (List Char) :=
  let parts := (path.toList.splitOn '/').reverse.dropWhile fun p => p.isEmpty || p == ['.']
  parts.head?.filter (· != ['.','.'])

def sdkNames : List String := ["MacOSX","iPhoneOS","iPhoneSimulator","AppleTVOS","AppleTVSimulator","WatchOS","WatchSimulator","XROS","XRSimulator",
  "DriverKit","BridgeOS","bridgeOS"]

/-- The version in the name of an SDK such as `MacOSX15.2.sdk`. Many have none. -/
def sdkVersion (root : String) : Result (Option Nat) :=
  match (lastPart root).bind fun name => before ".sdk" (String.ofList name) with
  | none => .ok none
  | some name =>
    let name := ((before ".Internal" name).getD name).toList
    let version := name.dropWhile Char.isAlpha
    if sdkNames.contains (String.ofList (name.takeWhile Char.isAlpha)) && !version.isEmpty then (readVersion (String.ofList version)).map some
    else .ok none

/-- Reject options that contradict each other or the kind of the output. -/
def settle (o : Options) : Result Options := do
  let some arch := o.arch | throw "missing -arch"
  -- A final root of `/` takes back all of them.
  let roots := if o.roots.getLast? == some "/" then [] else o.roots
  let some platform := o.platform | throw "missing -platform_version"
  let sdk ← match o.exact, roots with
    | false, root::_ => sdkVersion root
    | _, _ => pure none
  let platform := { platform with sdk := sdk.getD platform.sdk }
  let o := { o with platform := some platform, roots := roots.map fun root => (root.dropEndWhile '/').toString }
  require (arch != .arm64e) s!"linking for {archName arch} is unsupported"
  require (o.exported.isEmpty && o.exportedFiles.isEmpty || o.unexported.isEmpty && o.unexportedFiles.isEmpty)
    "names can be exported or unexported, not both"
  require (o.kind == .library || o.reexportedFiles.isEmpty) "only a dylib can pass on symbols of other libraries"
  require (o.loader.isNone || o.kind == .bundle) "-bundle_loader needs -bundle"
  require (o.kind == .library || o.install.isNone && !o.strippable) "the output is not a dylib"
  require (o.kind == .program || o.stack == 0) "-stack_size needs a program"
  require (o.stack%arch.page == 0) "the stack size is not a multiple of the page size"
  return o

def parse (args : List String) : Result Options := do settle (← ({} : Options).from_ args.length args)

/-- The words of an LC_LINKER_OPTION. ld64 and LLD also know only these two options there. -/
def requests_ : List String → Result (List Request)
  | [] => .ok []
  | "-framework"::name::rest => (requests_ rest).map (.framework name .regular :: ·)
  | arg::rest => match after "-l" arg with
    | some name => (requests_ rest).map (.named name false .regular :: ·)
    | none => .error s!"unsupported option {arg} in an object"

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

/-- What a list of symbols may have around a name: a space, a tab, or one of the ends of lines and pages. -/
def space (c : Char) : Bool := c.toNat = 32 || (9 ≤ c.toNat && c.toNat ≤ 13)

def lines : List Char → List (List Char)
  | [] => [[]]
  | c::cs => if c = '\n' then []::lines cs else match lines cs with
    | l::ls => (c::l)::ls
    | [] => [[c]]

/-- The part of a line before `#`, without the space around it. -/
def nameOn (line : List Char) : List Char := (((line.takeWhile (· ≠ '#')).dropWhile space).reverse.dropWhile space).reverse

/-- The names in a list of symbols, one on each line. -/
def names (text : String) : List (List Char) := ((lines text.toList).map nameOn).filter (!·.isEmpty)

def patterns (text : String) : List String := (names text).map (named <| String.ofList ·)

/-- Two names on a line with space between them. -/
def pairOn (line : List Char) : Option (List Char × List Char) :=
  let target := line.takeWhile (!space ·)
  let name := (line.dropWhile (!space ·)).dropWhile space
  if name.isEmpty || name.any space then none else some (target,name)

/-- Two names on each line: a symbol and its alias. -/
def aliasList (text : String) : Result (List (String × String)) :=
  (names text).mapM fun line => match pairOn line with
    | some (target,name) => .ok (named (String.ofList target),named (String.ofList name))
    | none => .error s!"expected a symbol and its alias, not {String.ofList line}"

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
