import DynRust

/-! Check the four defaults that the ELF Args catalog leaves foreign.
For both dev overflow/debug profiles use verification/proof_mir.py
bald-N DIR/N.mir for args-pe, args-last-wins, symbol-list, pe-write-types,
llvm-lto-types. Run this file with lean --run FILE DIR after building
DynRust. Compile DIR/DriverLaunchReadyMir.lean before DriverLaunchReadyConstructors.

Trust rustc's MIR printer and normal paths, DynRust, the dictionaries
below, standard defaults (including Arc, Vec, tuples and Option), string
conversion and successful allocation. No unwinding or drop semantics.
The PE observation is indexed by the same field number read at bb200.
All other PE payloads are erased, but check every non-library default
and every move into the aggregate before doing so. -/
namespace LaunchExtract
open Relr.Dynamic.Rust

abbrev Rows := List (List String)

def rows (src ty : String) : Option Rows := do
  let [sig] := (src.splitOn "\n").filter fun l =>
    l.startsWith "fn " && l.endsWith ("::default() -> " ++ ty ++ " {") | none
  let blocks ← extract src (sig.dropEnd 2).toString
  let normal := blocks.takeWhile (· != ["unreachable"])
  guard ((blocks.drop normal.length).all (· == ["unreachable"]))
  return normal

/-- Each normal call is a nullary default into a fresh local. Check the
successor and recover the type from its callee, without inferring it from
the destination field. -/
def aggregate (src ty : String) (count : Nat) : Option (List (String × String)) := do
  let [ret,"return"] :: tail := (← rows src ty).reverse | none
  guard (tail.length == count)
  let pre := "_0 = " ++ ty ++ " { "
  guard (ret.startsWith pre && ret.endsWith " }")
  let fields := ((ret.drop pre.length).dropEnd 2).toString.splitOn ", "
  guard (fields.length == count)
  let mut acc := []
  for (row,field) in tail.reverse.zip fields do
    let i := acc.length + 1
    let [last] := row | none
    let (some cmd,.next j) ← exit? last | none
    guard (j == i)
    let reg := "_" ++ toString i
    let lhs := reg ++ " = <"
    let rhs := " as Default>::default() -> return"
    guard (cmd.startsWith lhs && cmd.endsWith rhs)
    let [name,moved] := field.splitOn ": move " | none
    guard (moved == reg)
    acc := (name,((cmd.drop lhs.length).dropEnd rhs.length).toString) :: acc
  return acc.reverse

def lower (pe write tuning symbols deferred : String) : Option String := do
  guard ((← rows pe "EmulationOptions") ==
    [["_1 = <Option<Box<str>> as Default>::default() -> [return: bb1, unwind continue]"],
     ["_2 = <Option<Box<str>> as Default>::default() -> [return: bb2, unwind: bb3]"],
     ["_0 = EmulationOptions { invalid_on_i386: move _1, invalid_on_pep: move _2 }",
      "return"]])
  guard ((← rows pe "HeaderArgs") ==
    [["_1 = (const 6_u16, const 0_u16)",
      "_2 = (const 0_u16, const 0_u16)",
      "_3 = (const 6_u16, const 0_u16)",
      "_4 = (const 6_u16, const 0_u16)",
      "_0 = HeaderArgs { stack_reserve: const 1048576_u64, stack_commit: const 4096_u64, heap_reserve: const 1048576_u64, heap_commit: const 4096_u64, os_version: move _1, gnu_explicit: const 0_u8, image_version: move _2, subsystem_version: move _3, mingw_subsystem_version: move _4, mingw_version_components: const false, file_alignment: const 512_u32, section_alignment: const 4096_u32, nx_compat: const true, high_entropy_va: const true, allow_bind: const true, allow_isolation: const true, app_container: const false, integrity_check: const false }",
      "return"]])
  guard ((← rows pe "ManifestUac") ==
    [["_2 = const \"'asInvoker'\"",
      "_1 = <&str as Into<String>>::into(move _2) -> [return: bb1, unwind continue]"],
     ["_4 = const \"'false'\"",
      "_3 = <&str as Into<String>>::into(move _4) -> [return: bb2, unwind: bb3]"],
     ["_0 = ManifestUac { enabled: const true, level: move _1, ui_access: move _3 }",
      "return"]])
  guard ((← rows pe "FunctionPadding") ==
    [["_0 = FunctionPadding::Disabled",
      "return"]])
  guard ((← rows pe "Selection") ==
    [["_0 = Selection::Enabled",
      "return"]])
  guard ((← rows pe "entry::Request") ==
    [["_0 = entry::Request::Enabled",
      "return"]])
  guard ((← rows write "StdcallExports") ==
    [["_0 = StdcallExports { kill_at: const false, add_alias: const false, fixup: const true, fixup_warnings: const true, msvc: const false, mingw: const false, warn_duplicates: const false }",
      "return"]])
  guard ((← rows write "ExtendedCharacteristics") ==
    [["_1 = <u32 as Default>::default() -> [return: bb1, unwind continue]"],
     ["_0 = ExtendedCharacteristics(move _1)",
      "return"]])
  guard ((← rows symbols "SymbolList") ==
    [["_1 = <Arc<str> as Default>::default() -> [return: bb1, unwind continue]"],
     ["_2 = <Arc<Vec<u8>> as Default>::default() -> [return: bb2, unwind: bb5]"],
     ["_3 = <Arc<Vec<(u32, u32)>> as Default>::default() -> [return: bb3, unwind: bb4]"],
     ["_0 = SymbolList { file: move _1, text: move _2, names: move _3 }",
      "return"]])
  guard ((← rows deferred "Deferred") ==
    [["_1 = <Vec<(Owner, anyhow::Error)> as Default>::default() -> [return: bb1, unwind continue]"],
     ["_0 = Deferred(move _1)",
      "return"]])
  let lto ← aggregate tuning "Tuning" 12
  guard (lto.map Prod.snd == ["Option<usize>", "Option<u8>", "Option<usize>", "Option<String>",
    "Vec<String>", "bool", "bool", "Option<PathBuf>", "Option<SaveTemps>", "bool",
    "Option<Box<ThinLto>>", "Option<Box<Profiles>>"])
  let fields ← aggregate pe "PeArgs" 130
  let allowed := ["Option<u64>", "Tuning", "Option<u16>", "HeaderArgs", "bool", "Option<bool>",
    "Selection", "Vec<(String, PathBuf)>", "Option<NonZero<u16>>", "Vec<BString>", "ManifestUac",
    "Vec<String>", "Option<&str>", "u8", "Option<Subsystem>", "ExtendedCharacteristics", "u32",
    "EmulationOptions", "Vec<PathBuf>", "FunctionPadding", "Option<PathBuf>", "(Option<bool>, Option<bool>)",
    "Vec<NamedCallGraphEdge>", "StdcallExports", "Option<String>", "Option<u32>"]
  -- The parser sets the cache flag later for --cache=0. At construction
  -- it is false and the two optional profile settings are absent.
  let profile := ("msvc_profile", "Option<Result<Options, &str>>")
  guard (fields[15]? == some ("msvc_cache_disabled", "bool"))
  guard (fields[16]? == some profile && fields[17]? == some ("msvc_pgd", "Option<PathBuf>"))
  -- The neighboring library flag also defaults to false.
  guard (fields[104]? == some ("no_default_libraries", "bool"))
  guard (fields.all fun f => f == profile || allowed.contains f.2)
  let names := fields.map Prod.fst
  guard (names.count "lld_link" == 1)
  let idx := names.idxOf "lld_link"
  -- The emitted lookup selects the moved bool by field index. No
  -- arbitrary MIR text can reach Lean's parser.
  let bits := fields.map fun f => if f.2 == "bool" then "some false" else "none"
  return String.intercalate "\n" [
    "namespace DriverLaunchReady.Mir",
    "def file : String := \"\"",
    "def text : List UInt8 := []",
    "def names : List (UInt32 × UInt32) := []",
    "def enabled : Bool := true",
    "def deferred : List Unit := []",
    "def slot : Nat := " ++ toString idx,
    "def pe : List (Option Bool) := [" ++ String.intercalate "," bits ++ "]",
    "end DriverLaunchReady.Mir", ""]

def check (dir : System.FilePath) : IO Unit := do
  let read := fun n => IO.FS.readFile (dir / (n ++ ".mir"))
  let files ← ["args-pe","pe-write-types","llvm-lto-types","symbol-list","args-last-wins"].mapM read
  let run := fun (xs : List String) => lower xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!
  let some src := run files | throw (IO.userError "unsupported default")
  let edits : List (Nat × String × String) := [
    (0,"msvc_cache_disabled: move _16","msvc_cache_disabled: move _15"),
    (0,"_16 = <bool as Default>","_16 = <u8 as Default>"),
    (0,"no_default_libraries: move _105","native_msvc: move _105"),
    (0,"_17 = <Option<Result<Options, &str>> as Default>", "_17 = <Option<bool> as Default>"),
    (0,"msvc_pgd: move _18","msvc_pgd: move _17"),
    (0,"lld_link: move _106","lld_link: move _105"),
    (0,"_106 = <bool as Default>","_106 = <u8 as Default>"),
    (0,"_106 = <bool as Default>::default() -> [return: bb106","_106 = <bool as Default>::default() -> [return: bb107"),
    (0,"_0 = entry::Request::Enabled","_0 = entry::Request::Omitted"),
    (1,"ExtendedCharacteristics(move _1)","ExtendedCharacteristics(const 1_u32)"),
    (2,"backend: move _5","backend: move _6"),
    (3,"names: move _3","names: move _2"),
    (4,"_0 = Deferred(move _1)","_0 = Deferred(move _2)"),
    (4,"<Vec<(Owner, anyhow::Error)> as Default>::default()","filled()")]
  let mut witnessed := false
  for (i,a,b) in edits do
    let changed := files.modify i (·.replace a b)
    if let some generated := run changed then
      if generated == src then throw (IO.userError s!"accepted {a}")
      -- A well-formed replacement can still fail the kernel proof.
      if i != 0 || b != "_106 = <u8 as Default>" then throw (IO.userError s!"unexpected lowering {b}")
      witnessed := true
      IO.FS.createDirAll (dir / "changed")
      IO.FS.writeFile (dir / "changed" / "DriverLaunchReadyMir.lean") generated
  unless witnessed do throw (IO.userError "missing changed bool control")
  IO.FS.writeFile (dir / "DriverLaunchReadyMir.lean") src
  IO.println "Four defaults, 130 PE fields, thirteen MIR rejections and one changed bool for Lean"

end LaunchExtract

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected MIR directory")
  LaunchExtract.check dir
