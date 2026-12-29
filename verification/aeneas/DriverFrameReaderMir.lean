import DriverFrameReaderLookup

/-! Checked projection of ObjectFile::section_name, name_with, the length
decoder and c_str. Match complete basic blocks and extract the Shdr field
on the cache path. The ABI (64-byte Shdr with leading u32 fields),
rustc text format, valid slice operations and nul_len are trusted.
Run the controls with input-types, input-name and layout-bin-names MIR. -/
namespace DriverFrameReader.ReaderMir

private def body (text key : String) : Option String := do
  let [fnBody] := (text.splitOn "\n}").filter (fun s =>
    s.contains key && !s.contains "// MIR FOR CTFE") | none
  return fnBody

private def block (s : String) (n : Nat) : Option String := do
  let [_,rest] := s.splitOn ("\n    bb" ++ toString n ++ ": {\n") | none
  let lines := (rest.splitOn "\n    }").headD ""
  return String.intercalate " " ((lines.splitOn "\n").map (·.trimAscii.toString))

private def matchesBlocks (s : String) (rows : List (Nat × String)) : Bool :=
  rows.all fun (i,row) => block s i == some row

private def methods (reader cached cold length packed : String) : Bool :=
  matchesBlocks reader [
    (0,"_5 = &raw const (*_2); _4 = move _5 as usize (PointerExposeProvenance); _23 = no_retag copy ((*_1).13: &[bald_elf_abi::Shdr]); _7 = bytemuck::core::slice::<impl [Shdr]>::as_ptr(copy _23) -> [return: bb1, unwind continue];"),
    (1,"_6 = move _7 as usize (PointerExposeProvenance); _3 = bytemuck::core::num::<impl usize>::wrapping_sub(move _4, move _6) -> [return: bb2, unwind continue];"),
    (2,"_9 = std::mem::size_of::<Shdr>() -> [return: bb3, unwind continue];"),
    (3,"_10 = Eq(copy _9, const 0_usize); assert(!move _10, \"attempt to divide `{}` by zero\", copy _3) -> [success: bb4, unwind continue];"),
    (4,"_8 = Div(copy _3, move _9); _12 = std::mem::size_of::<Shdr>() -> [return: bb5, unwind continue];"),
    (5,"_11 = bytemuck::core::num::<impl usize>::is_multiple_of(copy _3, move _12) -> [return: bb6, unwind continue];"),
    (6,"switchInt(move _11) -> [0: bb11, otherwise: bb7];"),
    (7,"_24 = no_retag copy ((*_1).28: &[SectionNameLength]); _14 = PtrMetadata(copy _24); _13 = Lt(copy _8, move _14); switchInt(move _13) -> [0: bb11, otherwise: bb8];"),
    (9,"_26 = no_retag copy ((*_1).28: &[SectionNameLength]); _17 = copy (*_26)[_8]; _15 = ObjectFile::<'_>::name_with(copy _1, move _16, move _17) -> [return: bb10, unwind continue];"),
    (10,"_0 = copy _15; goto -> bb13;"),
    (11,"_27 = no_retag copy ((*_1).14: &[u8]); _22 = copy ((*_2).0: u32); _21 = c_str(copy _27, move _22) -> [return: bb12, unwind continue];"),
    (12,"_0 = copy _21; goto -> bb13;"),
    (13,"return;")] &&
  matchesBlocks cached [
    (0,"_4 = copy _2 as usize (IntToInt); _5 = SectionNameLength::get(copy _3) -> [return: bb1, unwind continue];"),
    (1,"_6 = discriminant(_5); switchInt(move _6) -> [1: bb2, 0: bb7, otherwise: bb10];"),
    (2,"_7 = copy ((_5 as Some).0: usize); _8 = bytemuck::core::num::<impl usize>::checked_add(copy _4, copy _7) -> [return: bb3, unwind continue];"),
    (3,"_9 = discriminant(_8); switchInt(move _9) -> [1: bb4, 0: bb7, otherwise: bb10];"),
    (4,"_10 = copy ((_8 as Some).0: usize); _16 = no_retag copy ((*_1).14: &[u8]); _12 = PtrMetadata(copy _16); _11 = Le(copy _10, move _12); switchInt(move _11) -> [0: bb7, otherwise: bb5];"),
    (5,"_17 = no_retag copy ((*_1).14: &[u8]); _14 = std::ops::Range::<usize> { start: copy _4, end: copy _10 }; _13 = <[u8] as Index<std::ops::Range<usize>>>::index(copy _17, move _14) -> [return: bb6, unwind continue];"),
    (6,"_0 = copy _13; goto -> bb9;"),
    (7,"_18 = no_retag copy ((*_1).14: &[u8]); _15 = c_str(copy _18, copy _2) -> [return: bb8, unwind continue];"),
    (8,"_0 = copy _15; goto -> bb9;"),
    (9,"return;"),
    (10,"unreachable;")] &&
  matchesBlocks cold [
    (0,"_3 = copy _2 as usize (IntToInt); _5 = PtrMetadata(copy _1); _4 = Ge(copy _3, move _5); switchInt(move _4) -> [0: bb2, otherwise: bb1];"),
    (1,"_6 = const b\"\"; _0 = move _6 as &[u8] (PointerCoercion(Unsize, Implicit)); goto -> bb6;"),
    (2,"_8 = std::ops::RangeFrom::<usize> { start: copy _3 }; _7 = <[u8] as Index<std::ops::RangeFrom<usize>>>::index(copy _1, move _8) -> [return: bb3, unwind continue];"),
    (3,"_11 = nul_len(copy _7) -> [return: bb4, unwind continue];"),
    (4,"_10 = RangeTo::<usize> { end: move _11 }; _9 = <[u8] as Index<RangeTo<usize>>>::index(copy _7, move _10) -> [return: bb5, unwind continue];"),
    (5,"_0 = copy _9; goto -> bb6;"),
    (6,"return;")] &&
  matchesBlocks packed [
    (0,"_8 = copy (_6.0: OrphanNaming); _9 = copy (_6.1: std::option::Option<&bald_script_sections::Sections>); _48 = no_retag copy ((*_2).13: &[bald_elf_abi::Shdr]); _11 = &raw const (fake) (*_48); _12 = PtrMetadata(move _11); _13 = Lt(copy _3, copy _12); assert(move _13, \"index out of bounds: the length is {} but the index is {}\", move _12, copy _3) -> [success: bb1, unwind continue];"),
    (1,"_49 = no_retag copy ((*_2).13: &[bald_elf_abi::Shdr]); _10 = &(*_49)[_3]; _14 = ObjectFile::<'_>::section_name(copy _2, copy _10) -> [return: bb2, unwind continue];"),
    (2,"_16 = decompressed_debug_name(copy _1, copy _2, copy _3, copy _14) -> [return: bb3, unwind continue];"),
    (3,"_15 = Option::<&[u8]>::unwrap_or(move _16, copy _14) -> [return: bb4, unwind continue];"),
    (25,"_47 = Option::<&[u8]>::Some(copy _15); _0 = Result::<Option<&[u8]>, anyhow::Error>::Ok(move _47); goto -> bb26;"),
    (26,"return;")] &&
  (matchesBlocks length [
    (0,"_3 = copy (_1.0: u32); _2 = Eq(move _3, const 0_u32); switchInt(move _2) -> [0: bb2, otherwise: bb1];"),
    (1,"_0 = Option::<usize>::None; goto -> bb4;"),
    (2,"_6 = copy (_1.0: u32); _7 = SubWithOverflow(copy _6, const 1_u32); assert(!move (_7.1: bool), \"attempt to compute `{} - {}`, which would overflow\", move _6, const 1_u32) -> [success: bb3, unwind continue];"),
    (3,"_5 = move (_7.0: u32); _4 = move _5 as usize (IntToInt); _0 = Option::<usize>::Some(move _4); goto -> bb4;"),
    (4,"return;")] ||
   matchesBlocks length [
    (0,"_3 = copy (_1.0: u32); _2 = Eq(move _3, const 0_u32); switchInt(move _2) -> [0: bb2, otherwise: bb1];"),
    (1,"_0 = Option::<usize>::None; goto -> bb3;"),
    (2,"_6 = copy (_1.0: u32); _5 = Sub(move _6, const 1_u32); _4 = move _5 as usize (IntToInt); _0 = Option::<usize>::Some(move _4); goto -> bb3;"),
    (3,"return;")])

def extract (obj strings names : String) : Option Nat := do
  let reader ← body obj "::section_name(_1: &ObjectFile"
  let cached ← body obj "::name_with(_1: &ObjectFile"
  let cold ← body strings "fn c_str("
  let length ← body obj "::get(_1: SectionNameLength"
  let packed ← body names "fn classified_name("
  guard (methods reader cached cold length packed)
  let [before,rest] := (← block reader 8).splitOn "((*_2)." | none
  guard (before == "_16 = copy ")
  let [field,tail] := rest.splitOn ": u32);" | none
  guard (tail == " _25 = no_retag copy ((*_1).28: &[SectionNameLength]); _18 = &raw const (fake) (*_25); _19 = PtrMetadata(move _18); _20 = Lt(copy _8, copy _19); assert(move _20, \"index out of bounds: the length is {} but the index is {}\", move _19, copy _8) -> [success: bb9, unwind continue];")
  field.toNat?

def checked (obj strings names : String) : Option Nat :=
  (extract obj strings names).filter (· == 0)

theorem field_zero {obj strings names field} (ok : checked obj strings names = some field) :
    field = 0 := eq_of_beq (Option.filter_eq_some_iff.mp ok).2

#print axioms field_zero
end DriverFrameReader.ReaderMir
