import DriverRelaCursorRows

/-! Check rustc 1.100 production MIR. From the root, with the two
DriverRelaCursor oleans on LEAN_PATH, repeat for checks=true and false.

    for p in bald-output-dyn-relocs bald-output-dyn-records bald-address-domains bald-elf-types; do
      CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$checks CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$checks \
        cargo rustc --locked --lib -p "$p" -- --emit=mir="$LEAN_PATH/$p.mir"
    done
    lean -DwarningAsError=true --run verification/aeneas/DriverRelaCursorMir.lean "$LEAN_PATH" "$checks"

This is a recognizer for one compiler's basic blocks. Check complete blocks
on the active path, including successor labels. Rust field ordinals, the
X86_64 discriminant (0), the meanings of library calls and the correspondence
of the recognized instructions to the projection are trusted. No claim about
reaching the active branch, the choice of resolvers, or failure recovery. -/

namespace DriverRelaCursor.Mir
abbrev Lines := List String

private def lines (s : String) : Lines :=
  (s.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/-- Const methods also have a CTFE listing. Only take runtime bodies. -/
private def body (src sig : String) : Option Lines := do
  let chunks := (src.replace "// MIR FOR CTFE\nfn " "// ctfe ").splitOn "\nfn "
  let [chunk] := chunks.tail.filter (fun c => ((c.splitOn "\n").headD "").contains sig)
    | none
  let b :: _ :: _ := chunk.splitOn "\n}" | none
  return lines b

private def block (b : Lines) (i : Nat) : Option Lines := do
  let label := "bb" ++ toString i ++ ": {"
  guard (b.count label == 1)
  let rest := (b.dropWhile (· != label)).tail
  guard (rest.contains "}")
  return rest.takeWhile (· != "}")

private def path (b : Lines) (ids : List Nat) (expected : String) : Bool :=
  (ids.mapM (block b)).map List.flatten == some (lines expected)

private def arch (src : String) : Option Unit := do
  let bits ← body src "::is_32bit(_1: Arch)"
  guard (path bits [0,1,3,5,6,8] "
    _3 = discriminant(_1);
    switchInt(move _3) -> [3: bb2, 4: bb2, 5: bb2, 6: bb2, 9: bb2, 13: bb2, otherwise: bb1];
    _2 = const false;
    goto -> bb3;
    switchInt(move _2) -> [0: bb5, otherwise: bb4];
    _4 = discriminant(_1);
    switchInt(move _4) -> [15: bb7, 17: bb7, 18: bb7, 19: bb7, 22: bb7, otherwise: bb6];
    _0 = const false;
    goto -> bb8;
    return;")
  let uses ← body src "::uses_rela(_1: Arch)"
  guard (path uses [0,1,3] "
    _3 = discriminant(_1);
    switchInt(move _3) -> [3: bb2, 6: bb2, 15: bb2, otherwise: bb1];
    _2 = const false;
    goto -> bb3;
    _0 = Not(move _2);
    return;")
  let fmt ← body src "::reloc_format(_1: Arch)"
  guard (path fmt [0,1,2,4,5,9] "
    _3 = Arch::is_32bit(copy _1) -> [return: bb1, unwind continue];
    _4 = Arch::uses_rela(copy _1) -> [return: bb2, unwind continue];
    _2 = (move _3, move _4);
    switchInt(copy (_2.0: bool)) -> [0: bb4, otherwise: bb3];
    switchInt(copy (_2.1: bool)) -> [0: bb6, otherwise: bb5];
    _0 = RelocFormat::Rela64;
    goto -> bb9;
    return;")
  let stride ← body src "::reloc_entry_size(_1: Arch)"
  guard (path stride [0,1] "
    _2 = Arch::reloc_format(copy _1) -> [return: bb1, unwind continue];
    _3 = discriminant(_2);
    _0 = move _3 as u64 (IntToInt);
    return;")
  guard (src.contains "\nconst RelocFormat::Rela64::{constant#0}: u8 = const 24_u8;\n")

private def fileOffset (src : String) (checked : Bool) : Option Unit := do
  let get ← body src "::get(_1: FileOffset)"
  guard (path get [0] "_0 = copy (_1.0: u64);
    return;")
  let add ← body src "::add(_1: FileOffset, _2: u64)"
  let sum := if checked then "
    _5 = AddWithOverflow(copy _4, copy _2);
    assert(!move (_5.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _4, copy _2) -> [success: bb1, unwind continue];
    _3 = move (_5.0: u64);"
    else "_3 = Add(move _4, copy _2);"
  guard (path add (if checked then [0,1] else [0]) ("_4 = copy (_1.0: u64);\n" ++ sum ++ "
    _0 = FileOffset(move _3);
    return;"))

-- Removing the overflow tuples shifts later temporaries and successors.
-- Renumber the expected text only, leaving all actual uses intact.
private def shift (s tag : String) (lo hi delta : Nat) : String :=
  (List.range' lo (hi+1-lo)).foldl
    (fun t n => t.replace (tag ++ toString n) (tag ++ toString (n-delta))) s

private def writer (src : String) (checked : Bool) : Option Unit := do
  let plan ← body src "write_iplt::{closure#0}("
  guard (path plan [0] "_0 = copy ((*_2).0: u64);
    return;")
  let b ← body src "write_iplt(_1: &mut ImageMut<'_>, _2: bald_output_dyn_records::context::RelocationLayout<'_, '_>, _3: RelocationInfo<'_>)"
  let shiftIds := if checked then 0 else 2
  guard (path b [0,2] (shift (shift "
    _5 = discriminant((_3.6: std::option::Option<bald_layout_merge_types::OutputSectionId>));
    switchInt(move _5) -> [1: bb2, 0: bb1, otherwise: bb28];
    _4 = copy (((_3.6: std::option::Option<bald_layout_merge_types::OutputSectionId>) as Some).0: bald_layout_merge_types::OutputSectionId);
    _48 = no_retag copy (_2.9: &[u64]);
    _6 = core::slice::<impl [u64]>::is_empty(copy _48) -> [return: bb3, unwind continue];"
    "_" 48 48 shiftIds) "bb" 28 28 shiftIds))
  guard (path b [11,12,13] (shift "
    _49 = no_retag copy (_2.4: &[bald_layout_merge_types::OutputSection]);
    _12 = <[OutputSection] as Index<OutputSectionId>>::index(copy _49, copy _4) -> [return: bb12, unwind continue];
    _13 = OutputSection::is_nobits(copy _12) -> [return: bb13, unwind continue];
    switchInt(move _13) -> [0: bb15, otherwise: bb14];" "_" 49 49 shiftIds))
  guard (path b [15,16,17] "
    _15 = copy (_2.2: bald_elf_types::Arch);
    _14 = Arch::reloc_entry_size(move _15) -> [return: bb16, unwind continue];
    _17 = copy (_7.1: bald_layout_merge_types::OutputSectionId);
    _16 = igot(copy _2, move _17) -> [return: bb17, unwind continue];
    _21 = copy ((*_12).9: bald_address_domains::FileOffset);
    _25 = copy (_3.8: usize);
    _24 = move _25 as u64 (IntToInt);
    _27 = copy (_3.1: std::option::Option<&bald_tlsdesc_types::Layout>);
    _26 = Option::<&bald_tlsdesc_types::Layout>::map_or::<u64, {closure@crates/bald-output-dyn-relocs/src/lib.rs:42:72: 42:78}>(move _27, const 0_u64, const ZeroSized: {closure@crates/bald-output-dyn-relocs/src/lib.rs:42:72: 42:78}) -> [return: bb18, unwind continue];")
  let math := if checked then r#"
    _28 = AddWithOverflow(copy _24, copy _26);
    assert(!move (_28.1: bool), "attempt to compute `{} + {}`, which would overflow", move _24, move _26) -> [success: bb19, unwind continue];
    _23 = move (_28.0: u64);
    _29 = MulWithOverflow(copy _23, copy _14);
    assert(!move (_29.1: bool), "attempt to compute `{} * {}`, which would overflow", move _23, copy _14) -> [success: bb20, unwind continue];
    _22 = move (_29.0: u64);"#
    else "
    _23 = Add(move _24, move _26);
    _22 = Mul(move _23, copy _14);"
  let tail := "
    _20 = <FileOffset as Add<u64>>::add(move _21, move _22) -> [return: bb21, unwind continue];
    _19 = FileOffset::get(move _20) -> [return: bb22, unwind continue];
    _18 = move _19 as usize (IntToInt);
    _50 = no_retag copy (_2.9: &[u64]);
    _32 = core::slice::<impl [u64]>::iter(copy _50) -> [return: bb23, unwind continue];
    _31 = <std::slice::Iter<'_, u64> as Iterator>::enumerate(move _32) -> [return: bb24, unwind continue];
    _30 = <std::iter::Enumerate<std::slice::Iter<'_, u64>> as IntoIterator>::into_iter(move _31) -> [return: bb25, unwind continue];
    _33 = move _30;
    goto -> bb26;
    _35 = &mut _33;
    _34 = <std::iter::Enumerate<std::slice::Iter<'_, u64>> as Iterator>::next(copy _35) -> [return: bb27, unwind continue];
    _36 = discriminant(_34);
    switchInt(move _36) -> [0: bb30, 1: bb29, otherwise: bb28];
    _37 = copy (((_34 as Some).0: (usize, &u64)).0: usize);
    _51 = no_retag copy (((_34 as Some).0: (usize, &u64)).1: &u64);
    _38 = copy (*_51);
    _41 = &_2;
    _42 = &mut _18;
    _45 = copy (_2.2: bald_elf_types::Arch);
    _44 = r_irelative(move _45) -> [return: bb31, unwind continue];
    _43 = Igot::record(copy _16, copy _37, move _44, copy _38) -> [return: bb32, unwind continue];
    _40 = bald_output_dyn_records::context::RelocationLayout::<'_, '_>::put(move _41, copy _1, copy _42, move _43) -> [return: bb33, unwind continue];
    _39 = <Result<(), anyhow::Error> as Try>::branch(move _40) -> [return: bb34, unwind continue];
    _46 = discriminant(_39);
    switchInt(move _46) -> [0: bb26, 1: bb35, otherwise: bb28];
    _0 = Result::<(), anyhow::Error>::Ok(const ());
    goto -> bb36;
    return;"
  let d := shiftIds
  let ids := List.range' 18 (10-d) ++ [29,31,32,33,34,30,36].map (· - d)
  guard (path b ids (math ++ shift (shift tail "_" 30 51 d) "bb" 21 36 d))

private def put (src : String) (checked : Bool) : Option Unit := do
  let b ← body src "::put(_1: &context::RelocationLayout<'_, '_>, _2: &mut ImageMut<'_>, _3: &mut usize, _4: Rela)"
  guard (path b [0,1] "
    _6 = copy ((*_1).2: bald_elf_types::Arch);
    _5 = Arch::is_32bit(move _6) -> [return: bb1, unwind continue];
    switchInt(move _5) -> [0: bb3, otherwise: bb2];")
  let limit := if checked then r#"
    _13 = AddWithOverflow(copy _12, const 24_usize);
    assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 24_usize) -> [success: bb4, unwind continue];
    _11 = move (_13.0: usize);"#
    else "_11 = Add(move _12, const 24_usize);"
  let copy := "
    _9 = std::ops::Range::<usize> { start: move _10, end: move _11 };
    _8 = <ImageMut<'_> as IndexMut<std::ops::Range<usize>>>::index_mut(copy _2, move _9) -> [return: bb5, unwind continue];
    _15 = &_4;
    _14 = bytes_of::<Rela>(copy _15) -> [return: bb6, unwind continue];
    _7 = bytemuck::core::slice::<impl [u8]>::copy_from_slice(copy _8, copy _14) -> [return: bb7, unwind continue];"
  let update := if checked then r#"
    _16 = AddWithOverflow(copy (*_3), const 24_usize);
    assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", copy (*_3), const 24_usize) -> [success: bb8, unwind continue];
    (*_3) = move (_16.0: usize);"#
    else "
    (*_3) = Add(copy (*_3), const 24_usize);"
  let d := if checked then 0 else 1
  guard (path b (List.range' 3 (6-2*d) ++ [14-2*d]) ("_10 = copy (*_3);
    _12 = copy (*_3);\n" ++ limit ++ shift (shift copy "_" 14 15 d) "bb" 5 7 d ++ update ++ "
    _0 = Result::<(), anyhow::Error>::Ok(const ());
    goto -> bb" ++ toString (14-2*d) ++ ";
    return;"))

structure Source where
  archSrc : String
  offsetSrc : String
  writerSrc : String
  putSrc : String

/-- Select the arithmetic from the writer, requiring consistent arithmetic
in both callees. No arithmetic-mode parameter from the caller. -/
def decode (s : Source) : Option Mode := do
  arch s.archSrc
  let checked ← if (writer s.writerSrc true).isSome then some true
    else (writer s.writerSrc false).map (fun _ => false)
  fileOffset s.offsetSrc checked
  put s.putSrc checked
  return if checked then .checked else .wrapping

open DriverIpltRela Relr Relr.Dynamic

def execute (s : Source) (l : Layout) (size : Nat) (rs : List Nat) :=
  (decode s).bind fun m => run m l size rs

/-- The input check concerns the MIR alone. The same accepted projection
works for all table populations and all resolver lists that fit. -/
theorem decoded (s : Source) (accepted : (decode s).isSome)
    (l : Layout) (size : Nat) (rs : List Nat)
    (room : extent l rs.length ≤ size) (host : size < 2^64) :
    ∃ ops : List Writer.Copy, execute s l size rs = some (ops,extent l rs.length) ∧
      Writer.stores ops = writes l rs ∧
      ∀ (i r : Nat), rs[i]? = some r →
        ops[i]? = some (Writer.Copy.mk (l.start+24*i) (l.start+24*(i+1))
          (serialize 8 false (Emit.Mir.fields (.iplt l.igot i r)))) := by
  obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp accepted
  rw [execute,h]
  exact offsets m l size rs room host

#print axioms decoded

private def verify (name : String) (check : String → Option Unit) (src : String)
    (changes : List (String × String)) : IO Unit := do
  unless (check src).isSome do throw (IO.userError (name ++ ": unexpected MIR"))
  for (before,after) in changes do
    let mutant := src.replace before after
    unless mutant != src && (check mutant).isNone do
      throw (IO.userError (name ++ ": missed change to " ++ before))
  IO.println s!"{name} passed with {changes.length} negative controls"

def checkFiles (dir : System.FilePath) (checked : Bool) : IO Unit := do
  let read := fun pkg => IO.FS.readFile (dir / ("bald-" ++ pkg ++ ".mir"))
  let src : Source := ⟨← read "elf-types", ← read "address-domains",
    ← read "output-dyn-relocs", ← read "output-dyn-records"⟩
  let some m := decode src | throw (IO.userError "unrecognized cursor MIR")
  let inferred := match m with | .checked => true | .wrapping => false
  unless inferred == checked do throw (IO.userError "wrong overflow mode")
  verify "architecture" arch src.archSrc
    [("const 24_u8;", "const 16_u8;"), ("_0 = RelocFormat::Rela64;", "_0 = RelocFormat::Rel64;")]
  verify "FileOffset" (fileOffset · checked) src.offsetSrc
    [("copy _2);", "const 0_u64);")]
  verify "write_iplt" (writer · checked) src.writerSrc
    [("(_3.8: usize)", "(_3.7: usize)"), ("move _27, const 0_u64", "move _27, const 1_u64"),
     ("((*_2).0: u64)", "((*_2).1: u64)"), ("move _21, move _22", "move _21, move _24"),
     ("copy _14);", "copy _24);"), ("&mut _18;", "&mut _19;")]
  verify "RelocationLayout::put" (put · checked) src.putSrc
    [("const 24_usize", "const 16_usize"), ("copy (*_3), const 24_usize", "copy (*_3), const 8_usize"),
     ("start: move _10", "start: move _12")]

end DriverRelaCursor.Mir

def main (args : List String) : IO Unit := do
  let [dir,mode] := args | throw (IO.userError "expected MIR directory and true/false")
  unless mode == "true" || mode == "false" do throw (IO.userError "expected true/false")
  DriverRelaCursor.Mir.checkFiles dir (mode == "true")
