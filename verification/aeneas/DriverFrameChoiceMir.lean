import DriverFrameChoiceLoop

/-! A narrow MIR lowering, like driver_pc_dispatch.py. Read fresh MIR from
proof_mir.py, one profile per invocation. The trusted part is rustc's text
format, the projection to these blocks and the usual slice, Option, Try,
iterator and call contracts. No parsing or IO runs during kernel checking.

Use lean --run DriverFrameChoiceMir.lean SERIAL CLASSIFY INPUT_TYPES SECTION_CLASS PLACEMENT
with the five .mir files in that order. -/
namespace DriverFrameChoice.Mir

inductive Path where
  | serial | packed
  deriving DecidableEq, Repr

/-- Operands of switchInt after the object method returns. -/
structure Fork where
  zero : Nat
  other : Nat
  deriving DecidableEq, Repr

def branch : Path → Fork
  | .serial => ⟨167,163⟩
  | .packed => ⟨63,62⟩

def operand : Path → String
  | .serial => "_226"
  | .packed => "_78"

def run (p : Path) (edges : Fork) (b : Bool) : Option Choice :=
  match p, (if b then edges.other else edges.zero) with
  | .serial, 163 | .packed, 62 => some .unwind
  | .serial, 167 | .packed, 63 => some .place
  | _, _ => none

/-- Parse the actual destinations independently of the constructor check. -/
def parseSwitch (p : Path) (s : String) : Option Fork := do
  let [before,rest] := s.splitOn " -> [0: bb" | none
  guard (before == "switchInt(move " ++ operand p ++ ")")
  let [a,b] := rest.splitOn ", otherwise: bb" | none
  let [b,""] := b.splitOn "];" | none
  return ⟨← a.toNat?, ← b.toNat?⟩

def classifyAt (p : Path) (edges : Fork) (g : Guards) (raw : Bytes) : Option Choice :=
  if !g.named || g.omitted then some .skip
  else if g.merge then some .merge
  else if g.property then some .property
  else if g.attributes then some .attributes
  else run p edges (frame (inName g raw))

theorem lowered (p : Path) (g : Guards) (raw : Bytes) :
    classifyAt p (branch p) g raw = some (classify g raw) := by
  have eq (b : Bool) : run p (branch p) b = some (if b then .unwind else .place) := by
    cases p <;> cases b <;> rfl
  simp only [classifyAt, classify, eq, apply_ite some]

/-- Bind the call, local, two successors and the successful emission.
Match full blocks at the frame fork, including all operands. -/
private def block (body : String) (n : Nat) : Option String := do
  let [_,tail] := body.splitOn ("\n    bb" ++ toString n ++ ": {\n") | none
  let lines := (tail.splitOn "\n    }").headD ""
  return String.intercalate " " ((lines.splitOn "\n").map (·.trimAscii.toString))

private def bodyOf (text key : String) : Option String := do
  let [body] := (text.splitOn "\n}").filter (·.contains key) | none
  return body

private def matchesRows (body : String) (rows : List (Nat × String)) :=
  rows.all fun (i,s) => block body i == some s

private def extractFork (p : Path) (text : String) : Option Fork := do
  let body ← bodyOf text (match p with
    | .serial => "fn bin_impl::{closure#6}("
    | .packed => "::decide(_1: Walk<")
  match p with
  | .serial =>
    -- Overflow checks allocate two extra temporaries and cleanup blocks.
    let checked := body.contains "_394 = no_retag copy ((*_4).13: &[bald_elf_abi::Shdr]);"
    let cleanup := if checked then "270" else "268"
    let hdr := if checked then "_394" else "_392"
    let cls := if checked then "_396" else "_394"
    let store := if checked then "_405" else "_403"
    let mode := if checked then "_424" else "_422"
    guard (matchesRows body [
      (43,cls ++ " = no_retag copy ((*_4).29: &[bald_section_class::SectionClass]); _77 = copy (*" ++ cls ++
        ")[_68]; _76 = bald_section_class::SectionClass::named(move _77) -> [return: bb44, unwind: bb" ++ cleanup ++ "];"),
      (45,(if checked then "_397" else "_395") ++ " = no_retag copy ((*_1).9: &bool); _81 = copy (*" ++
        (if checked then "_397" else "_395") ++ "); switchInt(move _81) -> [0: bb37, otherwise: bb46];"),
      (69,store ++ " = no_retag copy ((*_1).8: &bald_input_storage::LinkStorage); " ++
        "_106 = decompressed_debug_name(copy " ++ store ++ ", copy _4, copy _68, copy _104) -> [return: bb70, unwind: bb" ++ cleanup ++ "];"),
      (160,mode ++ " = no_retag copy ((*_1).9: &bool); _225 = copy (*" ++ mode ++
        "); switchInt(move _225) -> [0: bb161, otherwise: bb167];"),
      (44,"switchInt(move _76) -> [0: bb45, otherwise: bb47];"),
      (68,"_104 = ObjectFile::<'_>::section_name(copy _4, copy _69) -> [return: bb69, unwind: bb" ++ cleanup ++ "];"),
      (70,"_105 = Option::<&[u8]>::unwrap_or(move _106, copy _104) -> [return: bb71, unwind: bb" ++ cleanup ++ "];"),
      (161,"_226 = ObjectFile::<'_>::is_eh_frame(copy _4, copy _105) -> [return: bb162, unwind: bb" ++ cleanup ++ "];"),
      (163,"_230 = Item::<'_, '_>::EhFrame(copy _68); _229 = (move _230,); " ++
        "_228 = <dyn FnMut(Item<'_, '_>) -> Result<(), anyhow::Error> as FnMut<(Item<'_, '_>,)>>::call_mut(copy _3, move _229) -> [return: bb164, unwind: bb" ++ cleanup ++ "];"),
      (165,"_231 = discriminant(_227); switchInt(move _231) -> [0: bb37, 1: bb166, otherwise: bb17];")])
    guard (body.contains (hdr ++ " = no_retag copy ((*_4).13: &[bald_elf_abi::Shdr]);\n        _69 = &(*" ++ hdr ++ ")[_68];"))
  | .packed =>
    guard (matchesRows body [
      (15,"_26 = copy ((_32 as Some).0: &[u8]); _34 = OrphanNaming::discarded(copy _10, copy _2, copy _26) -> [return: bb17, unwind continue];"),
      (60,"_78 = ObjectFile::<'_>::is_eh_frame(copy _2, copy _26) -> [return: bb61, unwind continue];"),
      (62,"_58 = Decision::<'_>::EhFrame; goto -> bb88;"),
      (88,"_0 = Result::<Decision<'_>, anyhow::Error>::Ok(move _58); goto -> bb89;")])
    guard (body.contains "_28 = classified_name(copy _8, copy _2, copy _3, copy _9, copy _5, move _29, copy _7)")
  let edges ← parseSwitch p (← block body (if p == .serial then 162 else 61))
  return edges

def caller (p : Path) (text : String) : Option Fork :=
  (extractFork p text).filter (· == branch p)

theorem accepted {p : Path} {text : String} {edges : Fork} (ok : caller p text = some edges) :
    edges = branch p := by
  exact eq_of_beq (Option.filter_eq_some_iff.mp ok).2

private def has (text key : String) (need : List String) : Bool :=
  (bodyOf text key).any fun body => need.all (body.contains ·)

private def sinks (s c : String) : Bool :=
  has s "fn bin_impl::{closure#9}(" [
    "switchInt(move _11) -> [0: bb8, 1: bb7, 2: bb6, 3: bb5, 4: bb4, 5: bb3, otherwise: bb2];",
    "bb4: {\n        _36 = copy ((_4 as EhFrame).0: usize);",
    "_37 = Placement { out_sec: const bald_layout_placement::EH_FRAME_SEC, offset: const 0_u64 };",
    "bb20: {\n        (*_3)[_36] = move _37;", "(*_185) = const true;",
    "_15 = Placement::merge(move _16)", "(*_3)[_14] = move _15;",
    "write_row(copy _3, copy _42, move _166, copy _159)"] &&
  (has c "fn prepass_file(" [
    "_157 = copy (*_258)[_52];", "_156 = bald_section_class::SectionClass::named(move _157)",
    "switchInt(move _156) -> [0: bb25, otherwise: bb92];",
    "Walk::<'_, '_>::decide::<COMMON>(move _187, copy _2, copy _52,",
    "switchInt(move _195) -> [0: bb25, 1: bb123, 2: bb122, 3: bb121, 4: bb120, 5: bb119, otherwise: bb27];",
    "bb120: {\n        _184 = bald_layout_bin_active_set::PreSec::EhFrame;\n        goto -> bb134;",
    "_217 = copy _184;", "ActiveBuffer::<'_>::push(move _215, copy _216, copy _52, move _217)"] &&
  has c "fn pack_file(" [
    "switchInt(move _83) -> [0: bb49, 1: bb48, 2: bb47, 3: bb46, 4: bb45, otherwise: bb5];",
    "bb46: {\n        _112 = bald_layout_bin_chunks::SecClass::EhFrame;",
    "_111 = PackedClass::new(move _112) -> [return: bb61,", "(*_31)[_57] = move _111;",
    "((*_32).9: bool) = const true;"] ||
   has c "fn prepass_file(" [
    "_148 = copy (*_249)[_52];", "_147 = bald_section_class::SectionClass::named(move _148)",
    "switchInt(move _147) -> [0: bb25, otherwise: bb83];",
    "Walk::<'_, '_>::decide::<COMMON>(move _178, copy _2, copy _52,",
    "switchInt(move _186) -> [0: bb25, 1: bb114, 2: bb113, 3: bb112, 4: bb111, 5: bb110, otherwise: bb27];",
    "bb111: {\n        _175 = bald_layout_bin_active_set::PreSec::EhFrame;\n        goto -> bb125;",
    "_208 = copy _175;", "ActiveBuffer::<'_>::push(move _206, copy _207, copy _52, move _208)"] &&
  has c "fn pack_file(" [
    "switchInt(move _82) -> [0: bb48, 1: bb47, 2: bb46, 3: bb45, 4: bb44, otherwise: bb5];",
    "bb45: {\n        _111 = bald_layout_bin_chunks::SecClass::EhFrame;",
    "_110 = PackedClass::new(move _111) -> [return: bb60,", "(*_31)[_57] = move _110;",
    "((*_32).9: bool) = const true;"]) &&
  has c "fn classify_file_impl(" [
    "_42 = copy (*_140)[_39];", "_41 = bald_section_class::SectionClass::named(move _42)",
    "switchInt(move _41) -> [0: bb14, otherwise: bb21];",
    "Walk::<'_, '_>::decide::<COMMON>(copy _31, copy _3, copy _39,",
    "switchInt(move _69) -> [0: bb14, 1: bb38, 2: bb37, 3: bb37, 4: bb36, 5: bb35, otherwise: bb16];",
    "bb36: {\n        _93 = bald_layout_bin_chunks::SecClass::EhFrame;",
    "_92 = PackedClass::new(move _93) -> [return: bb53,", "(*_12)[_39] = move _92;",
    "((*_13).9: bool) = const true;"]

private def predicates (obj cls : String) : Bool :=
  has obj "::is_eh_frame(_1: &ObjectFile" [
    "_3 = LinkStorage::lld_input_validation(copy _4)", "_0 = is_eh_frame(copy _2, move _3)"] &&
  has cls "const is_eh_frame::promoted[0]: " ["_1 = const b\".eh_frame\";", "_0 = &_1;"] &&
  has cls "fn is_eh_frame(" [
    "_4 = &_1;", "_5 = const is_eh_frame::promoted[0];",
    "_3 = <&[u8] as PartialEq<&[u8; 9]>>::eq(move _4, move _5)",
    "switchInt(move _3) -> [0: bb3, otherwise: bb2];", "bb2: {\n        _0 = const true;",
    "switchInt(copy _2) -> [0: bb4, otherwise: bb5];", "bb4: {\n        _7 = const b\".eh_frame.\";",
    "_6 = move _7 as &[u8]", "_0 = core::slice::<impl [u8]>::starts_with(copy _1, move _6)"] &&
  has cls "::of(_1: &Shdr)" [
    "switchInt(copy ((*_1).1: u32)) -> [0: bb10,", "bb10: {\n        _19 = const true;",
    "switchInt(move _19) -> [0: bb13, otherwise: bb12];", "bb12: {\n        _18 = const true;",
    "_23 = copy _18;", "switchInt(move _23) -> [0: bb20, otherwise: bb21];",
    "bb20: {\n        _2 = BitOr(copy _2, const SectionClass::NAMED);"] &&
  has cls "::named(_1: SectionClass)" [
    "_2 = BitAnd(move _3, const SectionClass::NAMED);", "_0 = Ne(move _2, const 0_u8);"]

private def encoding (t : String) : Bool :=
  has t "::DROPPED: PlacementTarget =" ["_0 = PlacementTarget(const 0_u32);"] &&
  has t "::EH_FRAME: PlacementTarget =" ["_0 = PlacementTarget(const 1_u32);"] &&
  has t "::MERGE: PlacementTarget =" ["_0 = PlacementTarget(const 2_u32);"] &&
  has t "const EH_FRAME_SEC: PlacementTarget =" ["_0 = const PlacementTarget::EH_FRAME;"] &&
  has t "::from(_1: OutputSectionId) -> PlacementTarget" [
    "_3 = OutputSectionId::get(copy _1)", "_2 = Not(move _3);", "_0 = PlacementTarget(move _2);"] &&
  t.contains "_2 = move _3 as u64 (IntToInt);\n        _0 = Placement { out_sec: const MERGE_SEC, offset: move _2 };"

def check (s c obj cls t : String) : IO Unit := do
  let require := fun (label : String) (test : Bool) => do
    unless test do throw (IO.userError ("review frame MIR: " ++ label))
  require "serial" (caller .serial s).isSome
  require "parallel" (caller .packed c).isSome
  require "sinks" (sinks s c)
  require "names" (predicates obj cls)
  require "targets" (encoding t)
  require "serial switch" (caller .serial (s.replace "0: bb167, otherwise: bb163" "0: bb163, otherwise: bb167")).isNone
  require "parallel switch" (caller .packed (c.replace "0: bb63, otherwise: bb62" "0: bb62, otherwise: bb63")).isNone
  require "operand" (caller .serial (s.replace "is_eh_frame(copy _4, copy _105)" "is_eh_frame(copy _4, copy _104)")).isNone
  require "serial index" (!sinks (s.replace "(*_3)[_36]" "(*_3)[_14]") c)
  require "packed index" (!sinks s (c.replace "(*_12)[_39]" "(*_12)[_38]"))
  require "prepass" (!sinks s (c.replace "PreSec::EhFrame" "PreSec::Property"))
  require "dotted spelling" (!predicates obj (cls.replace ".eh_frame." ".eh_frameX"))
  require "target" (!encoding (t.replace "PlacementTarget(const 1_u32)" "PlacementTarget(const 0_u32)"))
  IO.println "Frame branches and stores matched, eight mutations rejected"

#print axioms lowered
#print axioms accepted
end DriverFrameChoice.Mir

def main (args : List String) : IO Unit := do
  let [s,c,o,n,t] ← args.mapM (fun (path : String) => IO.FS.readFile path) | throw (IO.userError "expected five MIR files")
  DriverFrameChoice.Mir.check s c o n t
