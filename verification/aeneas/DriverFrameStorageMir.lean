/-! Run on layout-bin-serial MIR from proof_mir.py in addition to
DriverFrameChoiceMir's classifier and Placement encoding checks.
Audit the successful sink projection. This check trusts rustc's MIR
printer, the association of locals with the inputs, the allocation
calls, PackedClass.get and the bit-preserving bytemuck cast. -/
namespace DriverFrameStorage.Mir

private def body (text name : String) : Option String := do
  let [_,tail] := text.splitOn ("\nfn " ++ name ++ "(") | none
  (tail.splitOn "\n}").head?

private def lines (s : String) (needle : String) : List String :=
  (s.splitOn "\n").filterMap fun l =>
    if l.contains needle then some l.trimAscii.toString else none

private def has (s : String) (xs : List String) := xs.all (fun x => s.contains x)

private def serial (s : String) : Option Bool := do
  let init ← body s "bin_impl::{closure#10}::{closure#0}"
  let assign ← body s "bin_impl::{closure#9}"
  let put ← body s "write_row"
  return has init [
    "_3 = PtrMetadata(copy _13);\n        _8 = Placement { out_sec: const bald_layout_placement::DROPPED, offset: const 0_u64 };\n        _0 = LinkArena::<'_, '_>::slice::<Placement>(copy _2, move _3, move _8)"] &&
    has assign [
      "_11 = discriminant(_4);\n        switchInt(move _11) -> [0: bb8, 1: bb7, 2: bb6, 3: bb5, 4: bb4, 5: bb3, otherwise: bb2];",
      "bb7: {\n        _14 = copy ((_4 as Merge).0: usize);",
      "_17 = Vec::<InputSectionId>::len(move _18) -> [return: bb10,",
      "bb10: {\n        _16 = MergeMapId::from_usize_unchecked(move _17) -> [return: bb11,",
      "bb11: {\n        _15 = Placement::merge(move _16) -> [return: bb12,",
      "_21 = Lt(copy _14, copy _20);", "bb13: {\n        (*_3)[_14] = move _15;",
      "bb4: {\n        _36 = copy ((_4 as EhFrame).0: usize);\n        _37 = Placement { out_sec: const bald_layout_placement::EH_FRAME_SEC, offset: const 0_u64 };",
      "_40 = Lt(copy _36, copy _39);", "bb20: {\n        (*_3)[_36] = move _37;",
      "bb3: {\n        _41 = move ((_4 as Place).0: Place<'_, '_>);\n        _42 = copy (_41.0: usize);",
      "_159 = copy ((_152 as Ok).0: u64);\n        _166 = copy _73;\n        _165 = write_row(copy _3, copy _42, move _166, copy _159)"] &&
    lines assign "(*_3)[" == ["(*_3)[_14] = move _15;","(*_3)[_36] = move _37;"] &&
    (lines assign "write_row(").length == 1 &&
    has put [
      "_6 = <OutputSectionId as std::convert::Into<PlacementTarget>>::into(copy _3) -> [return: bb1,",
      "bb1: {\n        _5 = Placement { out_sec: move _6, offset: copy _4 };\n        _7 = &raw const (fake) (*_1);\n        _8 = PtrMetadata(move _7);\n        _9 = Lt(copy _2, copy _8);",
      "bb2: {\n        (*_1)[_2] = move _5;\n        return;"] &&
    lines put "(*_1)[" == ["(*_1)[_2] = move _5;"]

private def packed (s : String) : Option Bool := do
  let place ← body s "place_class"
  let cast ← body s "packed"
  let normal ← body s "placed"
  return has place [
    "_7 = copy (*_1);\n        _6 = PackedClass::get(move _7) -> [return: bb1,",
    "_8 = discriminant(_6);\n        switchInt(move _8) -> [0: bb6, 1: bb5, 2: bb4, 3: bb6, 4: bb6, 5: bb3, otherwise: bb2];",
    "bb3: {\n        _13 = copy ((_6 as Normal).0: bald_layout_bin_chunks::ChunkId);\n        _14 = copy ((_6 as Normal).1: u64);\n        _15 = ChunkId::index(copy _13) -> [return: bb8,",
    "bb4: {\n        _5 = Placement { out_sec: const bald_layout_placement::EH_FRAME_SEC, offset: const 0_u64 };\n        goto -> bb9;",
    "bb5: {\n        _9 = copy ((_6 as Merge).0: bald_layout_bin_chunks::FileMergeId);\n        _11 = &_3;\n        _12 = (copy _9,);\n        _10 = <impl Fn(FileMergeId) -> MergeMapId as Fn<(FileMergeId,)>>::call(move _11, move _12) -> [return: bb7,",
    "bb6: {\n        _5 = Placement { out_sec: const bald_layout_placement::DROPPED, offset: const 0_u64 };\n        goto -> bb9;",
    "bb7: {\n        _5 = Placement::merge(move _10) -> [return: bb14,",
    "bb8: {\n        _5 = placed(copy _2, move _15, copy _14) -> [return: bb15,",
    "bb14: {\n        goto -> bb9;", "bb15: {\n        goto -> bb9;",
    "bb9: {\n        _4 = packed(move _5) -> [return: bb10,", "bb10: {\n        (*_1) = move _4;"] &&
    lines place "(*_1) =" == ["(*_1) = move _4;"] &&
    cast.contains "_0 = bytemuck::cast::<Placement, PackedClass>(copy _1)" &&
    has normal [
      "_4 = copy ((*_1)[_2].0: bald_layout_merge_types::OutputSectionId);\n        _5 = copy ((*_1)[_2].1: u64);",
      "_8 = <OutputSectionId as std::convert::Into<PlacementTarget>>::into(copy _4)",
      "_0 = Placement { out_sec: move _8, offset: move _9 };"] &&
    (has normal ["_10 = AddWithOverflow(copy _5, copy _3);","_9 = move (_10.0: u64);"] ||
      normal.contains "_9 = Add(copy _5, copy _3);")

def check (s : String) : IO Unit := do
  for (test,mutations) in [(serial,["(*_3)[_14] = move _15;", "copy _42, move _166",
      "(*_1)[_2] = move _5;", "offset: copy _4", "move _3, move _8)"]),
      (packed,["(*_1) = move _4;", "1: bb5, 2: bb4", "copy _5, copy _3",
        "placed(copy _2, move _15, copy _14)", "packed(move _5)"])] do
    unless test s == some true do throw (IO.userError ("review sink " ++ toString mutations))
    for m in mutations do
      if test (s.replace m "mutated") == some true then throw (IO.userError ("accepted mutation " ++ m))
  IO.println "Serial and packed sinks matched, ten mutations rejected"

end DriverFrameStorage.Mir

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected layout-bin-serial MIR")
  DriverFrameStorage.Mir.check (← IO.FS.readFile path)
