import DriverPcHandoff

/-! Additional MIR slice for fields erased by DriverPcDispatch. Run this
file with Lean --run and the mode directory containing the five MIR
files. The other two verifiers check scheduling, sink delivery and the
priority trie. Here we check the side vector captures and their write
sites, including the branch that can change the text-group accumulator.

Only skip and ordinary Place are admitted by Feeds. Specialize to names
shorter than both the debug prefix and the text group threshold. Thus
the text-group bit stays zero on *either* name comparison edge. The
priority bit remains false on either uses_default_init_priority edge
when the actual GNU priority trie misses. -/
namespace DriverPcDispatched.Side

structure Limits where
  debugLength : Nat
  groupLength : Nat
  ordinary : Nat
  special : Nat
  link : Nat
  deriving DecidableEq, Repr, BEq

def production : Limits := ⟨8,9,5,5,128⟩

/-- Sufficient path conditions for assign bb3 -> bb23 -> bb26, with
zero group operand. The name is both the input and output spelling
on these rows, checked separately against the raw string table. -/
def Limits.quiet (p : Limits) (name : List Nat) (flags : Nat) : Bool :=
  decide (name.length < p.debugLength) && decide (name.length < p.groupLength) &&
  !(decide (p.ordinary < p.special)) &&
  DriverPcHandoff.Mir.priority DriverPcHandoff.gnu [name] &&
  (flags &&& p.link == 0)

private def numberAfter (s before : String) : Option Nat := do
  let [_,rest] := s.splitOn before | none
  (rest.takeWhile Char.isDigit).toString.toNat?

private def body (s name : String) : Option String := do
  let [_,rest] := s.splitOn ("\nfn " ++ name ++ "(") | none
  let some b := (rest.splitOn "\n}").head? | none
  return String.intercalate " " (b.splitOn "\n" |>.map String.trimAscii |>.map (·.toString))

private def has (s : String) (parts : List String) : Bool := parts.all (s.contains ·)

/-- Textual normal MIR decoder. Check both the field producers and
the operands read by the sink. The verifier below also pins surrounding
code to detect additional stores, aliases or changes to other edges. -/
def decode (serial names defaults classify elf : String) (checked : Bool) : Option Limits := do
  let bin ← body serial "bin_impl"
  let row ← body serial "bin_impl::{closure#6}"
  let sink ← body serial "bin_impl::{closure#9}"
  let group ← body defaults "text_group"
  let assignment ← body classify "assignment_layout"
  let suffix ← body names "decompressed_debug_suffix"
  let debug ← body names "decompressed_debug_name"
  guard (has bin [
    "_31 = Vec::<InputSectionId>::new()", "_34 = Vec::<InputSectionId>::new()",
    "_35 = Vec::<InputSectionId>::new()", "_49 = assignment_layout(copy _20)",
    "switchInt(move _49) -> [0: bb33, otherwise: bb32]", "bb33: { _46 = const 0_u8;",
    "_77 = &mut _31;", "_81 = &mut _46; _82 = &mut _34; _83 = &mut _35;",
    "merge_inputs: move _77", "gnu_text_groups: move _81, priority_inputs: move _82, link_order_inputs: move _83",
    "_179 = move _31;", "_182 = move _34;", "_183 = move _35;", "_186 = copy _46;",
    "merge_inputs: move _179", "priority_inputs: move _182, link_order_inputs: move _183",
    "gnu_text_groups: move _186, prescanned: move _187", "_187 = Option::<bald_layout_bin_merge_dedup::PreDedup<'_>>::None"])
  guard (has assignment ["::is_some_and::<", ">(copy _1, const ZeroSized:"])
  guard (has suffix ["_6 = const decompressed_debug_suffix::PREFIX;", "::starts_with(copy _3, move _6)",
    "switchInt(move _5) -> [0: bb3, otherwise: bb2]", "bb3: { _4 = const false; goto -> bb4;",
    ">::then::<", ">(move _4, move _10)"])
  guard (has debug ["_6 = decompressed_debug_suffix(copy _2, copy _3, copy _4)",
    "as Try>::branch(move _6)", "switchInt(move _7) -> [0: bb4, 1: bb5,",
    "from_residual(const Option::<!>::None)"])
  let some prefixBody := (names.splitOn "const PREFIX: &[u8] = {")[1]? | none
  let some literal := (prefixBody.splitOn "const b\"")[1]? | none
  let some prefixBytes := (literal.splitOn "\"").head? | none
  guard (prefixBytes == ".zdebug_")
  guard (has group ["_4 = PtrMetadata(copy _1); _5 = Ge(copy _4, const ",
    "switchInt(move _5) -> [0: bb1, otherwise: bb2];", "bb1: { _0 = const 5_u8; goto -> bb10;",
    "bb10: { return;"])
  let threshold ← numberAfter group "_5 = Ge(copy _4, const "
  let ordinary ← numberAfter group "bb1: { _0 = const "
  let special ← numberAfter row "_277 = Lt(copy _276, const "
  guard (has row ["_104 = ObjectFile::<'_>::section_name(copy _4, copy _69)",
    "_106 = decompressed_debug_name(copy _" ++ (if checked then "405" else "403") ++ ", copy _4, copy _68, copy _104)",
    "_105 = Option::<&[u8]>::unwrap_or(move _106, copy _104)",
    "_268 = const 0_u8;", "_276 = text_group(copy _105)",
    "switchInt(move _277) -> [0: bb" ++ (if checked then "206, otherwise: bb204" else "205, otherwise: bb204"),
    "_268 = Shl(const 1_u8, copy _276);"])
  guard (has row (if checked then [
    "_293 = const false;", "_298 = copy _233; goto -> bb223;", "_304 = copy _298;",
    "_303 = is_init_priority_output(move _304, move _305)", "_293 = move _303;",
    "_359 = copy _233;", "_366 = copy _293; _367 = copy _268; _368 = copy ((*_69).2: u64);",
    "name: move _359,", "priority: move _366, text_group: move _367, flags: move _368"]
  else [
    "_292 = const false;", "_297 = copy _233; goto -> bb222;", "_303 = copy _297;",
    "_302 = is_init_priority_output(move _303, move _304)", "_292 = move _302;",
    "_357 = copy _233;", "_364 = copy _292; _365 = copy _268; _366 = copy ((*_69).2: u64);",
    "name: move _357,", "priority: move _364, text_group: move _365, flags: move _366"]))
  guard (has sink [
    "switchInt(move _11) -> [0: bb8, 1: bb7, 2: bb6, 3: bb5, 4: bb4, 5: bb3, otherwise: bb2]",
    "bb7: { _14 = copy ((_4 as Merge).0:", "_184 = no_retag copy ((*_1).2:", "::push(copy _184, move _23)",
    "bb3: { _41 = move ((_4 as Place).0:", "_47 = copy (_41.8: u64);",
    "_52 = copy (_41.7: u8); _178 = no_retag copy ((*_1).6: &mut u8); _179 = no_retag copy ((*_1).6: &mut u8);",
    "(*_178) = BitOr(copy (*_179), move _52); _53 = copy (_41.6: bool);",
    "switchInt(move _53) -> [0: bb23, otherwise: bb21];", "_186 = no_retag copy ((*_1).7:",
    "::push(copy _186, move _55)", "bb23: { _59 = BitAnd(copy _47, const bald_elf_types::SHF_LINK_ORDER);",
    "_58 = Ne(move _59, const 0_u64); switchInt(move _58) -> [0: bb26, otherwise: bb24]",
    "_187 = no_retag copy ((*_1).8:", "::push(copy _187, move _61)"])
  let bit ← numberAfter elf "pub const SHF_LINK_ORDER: u64 = 1 << "
  return ⟨prefixBytes.utf8ByteSize,threshold,ordinary,special,1 <<< bit⟩

theorem shortText : production.quiet [46,116,101,120,116] 6 = true := by decide
theorem rejectLink : production.quiet [46,100,97,116,97] 131 = false := by decide
#print axioms shortText
#print axioms rejectLink
end DriverPcDispatched.Side

open DriverPcDispatched.Side in
def main (args : List String) : IO Unit := do
  let [dir,flag] := args | throw (IO.userError "expected MIR directory and true or false")
  let mode := flag == "true"
  unless mode || flag == "false" do throw (IO.userError "unknown overflow mode")
  let read := fun (pkg yes no : String) => do
    let file := dir ++ "/" ++ pkg ++ ".mir"
    let digest ← IO.Process.output { cmd := "sha256sum", args := #[file] }
    unless digest.exitCode == 0 && digest.stdout.startsWith (if mode then yes else no) do
      throw (IO.userError s!"MIR drift in {file}")
    IO.FS.readFile file
  let serial ← read "layout-bin-serial"
    "e36cbcfa3fedeb6648bfc8a6d143819bce028e6032749a967c5dc0e17a2a1b9a"
    "6bd644e76667e5d7e0893653b8f4801bcef3fbdbd31449404b7cdd9ffe53a2d8"
  let names ← read "layout-bin-names"
    "cf77535c733b37f09619453e10e055db7abd273dd0b113d8d86fab162237547c"
    "84386da22187e43b7ce0b75bd33578636f8c74a73eaaabf39181678b7907dd77"
  let defaults ← read "layout-default-names"
    "857b36e672d75d210b7c73a7687d3d15b212169413b6c99623f94f8f1ba7957f"
    "6dcb792346c3e2cb88e08c2be3414b8f0459cf2d68d8649fbbfddc6b16dd0fd0"
  let classify ← read "layout-bin-classify"
    "374c999403bcb40838c49031137ba5e601202640847e210d432cb19027421310"
    "f059388fcc960ec5fd7fbf3cfe159cac94f2fb6d61a9c0304235fc88ba96cf6a"
  let elf ← IO.FS.readFile "crates/bald-elf-types/src/lib.rs"
  let correct := fun s => decode s names defaults classify elf mode == some production
  unless correct serial do throw (IO.userError "unexpected side path")
  for (old,new) in [("BitOr(copy (*_179)", "BitAnd(copy (*_179)"),
      ("link_order_inputs: move _183","link_order_inputs: move _182"),
      ("_277 = Lt(copy _276, const 5_u8)", "_277 = Lt(copy _276, const 6_u8)"),
      ("merge_inputs: move _179","merge_inputs: move _180"),
      ("[0: bb26, otherwise: bb24]", "[0: bb24, otherwise: bb26]")] do
    if correct (serial.replace old new) then throw (IO.userError s!"missed {old}")
  IO.println s!"overflow {flag}: side projection matched, five mutations rejected"
