import RunForward
import MachoRelocRead

/-! An arm64 object for the examples of this entry: `_main` calls `_f`, which another file has, and `__data` has a pointer to the second of two strings,
the distance from `_main` to it, and the distance from it to the last byte of the first string.
It also names a selector's stub, `_objc_msgSend$go`, which the linker makes.
Bald has cut the strings apart. -/
open Aeneas Aeneas.Std Result ControlFlow RunForward
open bald_macho_reloc hiding Site
open MachoLink (Section Symbol ObjectFile Fixup)
open MachoLink.Read (Row)
open MachoLink.Bald (Held Parts CutFrom Around PieceOf Pairs Renamed)
open MachoLink.Reloc (Record)
namespace MachoRelocExample
open MachoTargets (Object Sect Entry)
open MachoRelocRead
open MachoRelocPairs (row)

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨slice l h⟩

/-! ### Bald's object -/

/-- bl _f; ret; "a"; "b"; four bytes between sections; `__data`, whose last field tells address 9 -/
def contents : List Std.U8 := [0#u8,0#u8,0#u8,0x94#u8,0xc0#u8,3#u8,0x5f#u8,0xd6#u8,97#u8,0#u8,98#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def call : bald_macho_types.RelocationInfo := ⟨0#i32,0x2d000001#u32⟩
def pointer : bald_macho_types.RelocationInfo := ⟨0#i32,0x0e000002#u32⟩
/-- SUBTRACTOR and UNSIGNED, twice. The last names the section of strings, by its first piece. -/
def lessMain : bald_macho_types.RelocationInfo := ⟨8#i32,0x1e000000#u32⟩
def toString_ : bald_macho_types.RelocationInfo := ⟨8#i32,0x0e000002#u32⟩
def lessString : bald_macho_types.RelocationInfo := ⟨16#i32,0x1e000002#u32⟩
def toStrings : bald_macho_types.RelocationInfo := ⟨16#i32,0x06000002#u32⟩
def text : Sect := ⟨toStr "__TEXT",toStr "__text",0#u64,8#u64,0#u32,2#u32,0#u64,0x80000400#u32,0#u32,vec [call],none⟩
def string1 : Sect := ⟨toStr "__TEXT",toStr "__cstring",8#u64,2#u64,8#u32,0#u32,0#u64,2#u32,1#u32,vec [],none⟩
def string2 : Sect := ⟨toStr "__TEXT",toStr "__cstring",10#u64,2#u64,10#u32,0#u32,0#u64,2#u32,1#u32,vec [],none⟩
def data : Sect := ⟨toStr "__DATA",toStr "__data",16#u64,24#u64,16#u32,3#u32,0#u64,0#u32,2#u32,vec [pointer,lessMain,toString_,lessString,toStrings],none⟩
def main_ : Entry := ⟨1#u32,0xf#u8,1#u8,0#u16,0#u64⟩
def f_ : Entry := ⟨7#u32,1#u8,0#u8,0#u16,0#u64⟩
def b_ : Entry := ⟨10#u32,0xe#u8,2#u8,0#u16,10#u64⟩
def go_ : Entry := ⟨14#u32,1#u8,0#u8,0#u16,0#u64⟩
def object : Object := {
  copy_hashes := none, «name» := "a.o", data := slice contents (by simp [contents]; scalar_tac), cputype := 0x100000c#i32, cpusubtype := 0#i32, flags := 0x2000#u32, layout_order := 0#u32, platform := 1#u8
  minimum_os := 0#u32, has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, outranked := false, sections := vec [text,string1,string2,data]
  symbols := vec [main_,f_,b_,go_], references := (), has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice []
  linker_options := vec [], optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec [0#u32,0#u32,2#u32,0#u32], strtab_off := 0#usize, strtab_len := 0#usize }

/-! ### The same in plain types, before and after the cut -/

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def textData := bytes [0,0,0,0x94,0xc0,3,0x5f,0xd6]
def textRead : Section := ⟨"__TEXT","__text",0x80000400,4,0,8,textData,#[],0,0⟩
def stringsRead : Section := ⟨"__TEXT","__cstring",2,1,8,4,bytes [97,0,98,0],#[],0,0⟩
def dataRead : Section := ⟨"__DATA","__data",0,8,16,24,bytes [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0],#[],0,0⟩
def rows : List Row := [⟨"_main",0xf,1,0,0,none⟩,⟨"_f",1,0,0,0,none⟩,⟨"l_b",0xe,2,0,10,none⟩,⟨"_objc_msgSend$go",1,0,0,0,none⟩]
def callRead : Record := ⟨0,1,true,2,true,2⟩
def pointerRead : Record := ⟨0,2,false,3,true,0⟩
/-- Pointers and what is taken from two of them. -/
def dataRecords : List Record := [pointerRead,⟨8,0,false,3,true,1⟩,⟨8,2,false,3,true,0⟩,⟨16,2,false,3,true,1⟩,⟨16,2,false,3,false,0⟩]
def held : Held := ⟨.arm64,true,[textRead,stringsRead,dataRead],[[callRead],[],dataRecords],rows⟩
def parts : Parts := {
  held := ⟨.arm64,true,[textRead,{ stringsRead with size := 2, data := bytes [97,0] },{ stringsRead with address := 10, size := 2, data := bytes [98,0] },dataRead],
    [[callRead],[],[],dataRecords],rows⟩
  pieces := [[(0,8,0)],[(0,2,1),(2,4,2)],[(0,24,3)]]
  home := [0,0,2,0] }
def allowed : Nat → Nat → Prop := fun k c => k = 1 ∧ c = 2

def points : Fixup := ⟨0,⟨0,8,false,none⟩,.symbol 2,0⟩
def toSecond : Fixup := ⟨8,⟨0,8,false,some (.symbol 0)⟩,.symbol 2,0⟩
def toFirst : Fixup := ⟨16,⟨0,8,false,some (.symbol 2)⟩,.section_ 1,0⟩

/-- What the Lean linker reads. -/
def file : ObjectFile := {
  path := "a.o", arch := .arm64, platforms := [], atoms := true, options := [], dataInCode := #[]
  sections := #[{ textRead with fixups := #[⟨0,⟨2,4,true,none⟩,.symbol 1,0⟩] },stringsRead,{ dataRead with fixups := #[points,toSecond,toFirst] }]
  symbols := #[⟨"_main",.inside 0,0,true,false,0⟩,⟨"_f",.undefined,0,true,false,0⟩,⟨"l_b",.inside 1,10,false,false,0⟩,⟨"_objc_msgSend$go",.undefined,0,true,false,0⟩] }

theorem well : file.WellFormed := by decide

theorem read_ : held.Means file where
  arch := rfl
  atoms := rfl
  count := rfl
  records := rfl
  sections := by
    intro n s p hs hp
    have same {s : Section} {l} : MachoLink.Bald.SameSection s { s with fixups := l } := ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
    match n with
    | 0 => cases hs; cases hp; exact same
    | 1 => cases hs; cases hp; exact same
    | 2 => cases hs; cases hp; exact same
    | _+3 => cases hs
  fixups := by
    intro n rs p hs hp _
    match n with
    | 0 => cases hs; cases hp; rfl
    | 1 => cases hs; cases hp; rfl
    | 2 => cases hs; cases hp; rfl
    | _+3 => cases hs
  symbols := by
    intro k r hr _
    match k with
    | 0 => cases hr; exact ⟨0,_,rfl,rfl,rfl⟩
    | 1 => cases hr; exact ⟨1,_,rfl,rfl,rfl⟩
    | 2 => cases hr; exact ⟨2,_,rfl,rfl,rfl⟩
    | 3 => cases hr; exact ⟨3,_,rfl,rfl,rfl⟩
    | _+4 => cases hr
  total := rfl

/-- It has no unwind records, so the file of the link is the one that was read. -/
theorem means : held.Reads file := ⟨file,read_,.refl _⟩

theorem cut : CutFrom held allowed parts where
  arch := rfl
  atoms := rfl
  rows := rfl
  count := rfl
  numbers := rfl
  records := rfl
  follow := by
    intro k s ps hs hp
    match k with
    | 0 => cases hs; cases hp; simp [MachoLink.Bald.Follow,textRead]
    | 1 => cases hs; cases hp; simp [MachoLink.Bald.Follow,stringsRead]
    | 2 => cases hs; cases hp; simp [MachoLink.Bald.Follow,dataRead]
    | _+3 => cases hs
  cuts := by
    intro k ps hp q mem some_
    match k with
    | 0 => cases hp; cases List.mem_singleton.mp mem; exact absurd rfl some_
    | 1 =>
      cases hp
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd rfl some_
      · cases List.mem_singleton.mp mem; exact ⟨rfl,rfl⟩
    | 2 => cases hp; cases List.mem_singleton.mp mem; exact absurd rfl some_
    | _+3 => cases hp
  parts := by
    intro k s ps hs hp q mem
    match k with
    | 0 => cases hs; cases hp; cases List.mem_singleton.mp mem; exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.dvd_refl _,fun h => absurd rfl h⟩
    | 1 =>
      cases hs; cases hp
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.dvd_refl _,fun h => absurd rfl h⟩
      · cases List.mem_singleton.mp mem; exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.dvd_refl _,fun h => absurd rfl h⟩
    | 2 => cases hs; cases hp; cases List.mem_singleton.mp mem; exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.dvd_refl _,fun h => absurd rfl h⟩
    | _+3 => cases hs
  moved := by
    have keeps {s : Section} {r : Record} (h : r.external = true) : Renamed held parts.pieces s r r :=
      ⟨rfl,fun _ => rfl,fun named => by simp [MachoLink.Bald.names,h] at named⟩
    intro k s rs ps hs hr hp
    match k with
    | 0 => cases hs; cases hr; cases hp; exact ⟨_,.cons (keeps rfl) .nil,fun q mem => by cases List.mem_singleton.mp mem; rfl⟩
    | 1 =>
      cases hs; cases hr; cases hp
      refine ⟨_,.nil,fun q mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · cases List.mem_singleton.mp mem; rfl
    | 2 =>
      cases hs; cases hr; cases hp
      refine ⟨_,.cons (keeps rfl) (.cons (keeps rfl) (.cons (keeps rfl) (.cons (keeps rfl) (.cons ⟨rfl,fun _ => rfl,fun _ _ ps t hp hs => ?_⟩ .nil)))),
        fun q mem => by cases List.mem_singleton.mp mem; rfl⟩
      cases hp; cases hs
      refine ⟨by decide,⟨0,2,.head _⟩,.inr fun v tells _ _ => ?_⟩
      cases tells with
      | pointer _ _ field =>
        cases (show CoreLink.field _ 16 8 = .ok 9 from rfl).symm.trans field
        exact ⟨0,2,.head _,by decide,.inl (by decide)⟩
      | distance x64 => cases x64
    | _+3 => cases hs
  clear := by
    intro k rs hr before r after is named
    have mem : r ∈ rs := by rw [is]; simp
    match k with
    | 0 => cases hr; cases List.mem_singleton.mp mem; cases named
    | 1 => cases hr; cases mem
    | 2 =>
      cases hr
      match before with
      | [] | [_] | [_,_] | [_,_,_] => cases is; cases named
      | [_,_,_,_] => cases is; exact fun _ _ _ _ => .inl ⟨rfl,rfl,fun q mem => by cases mem; decide⟩
      | _ :: _ :: _ :: _ :: _ :: rest => cases rest <;> cases is
    | _+3 => cases hr
  home := by
    refine ⟨rfl,fun i r n hr _ kind _ hn ps s hp hs => ?_⟩
    match i with
    | 0 => cases hr; cases hn; cases hp; cases hs; exact ⟨0,8,by simp,by decide,.inl (by decide)⟩
    | 1 => cases hr; cases kind
    | 2 => cases hr; cases hn; cases hp; cases hs; exact ⟨2,4,by simp,by decide,.inl (by decide)⟩
    | 3 => cases hr; cases kind
    | _+4 => cases hr
  empty k s _ hs _ zero := by
    match k with
    | 0 | 1 | 2 => cases hs; cases zero
    | _+3 => cases hs

/-! ### They are the same object -/

theorem sections_ : object.sections.val = [text,string1,string2,data] := Slice.from_val _ _
theorem symbols_ : object.symbols.val = [main_,f_,b_,go_] := Slice.from_val _ _

theorem stored {s : Sect} (kind : s.flags = 2#u32) : bald_macho_input.MachoSection.is_zerofill s = ok false := by
  unfold bald_macho_input.MachoSection.is_zerofill bald_macho_types.is_zerofill_type bald_macho_types.SECTION_TYPE
  rw [kind,show (2#u32 : Std.U32) &&& 255#u32 = 2#u32 from by decide,lift,bind_ok]
  rfl
theorem string_bytes : bald_macho_input.MachoObject.section_bytes object string1 = ok (slice [97#u8,0#u8]) ∧
    bald_macho_input.MachoObject.section_bytes object string2 = ok (slice [98#u8,0#u8]) := by
  constructor <;>
  · set_option maxRecDepth 100000 in
    forward [slice,vec,object,string1,string2,contents,stored]

theorem reads : Reads object parts.held := by
  constructor
  · decide
  · intro i y at_
    rw [symbols_] at at_
    match i with
    | 0 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    | 1 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    | 2 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    | 3 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    | _+4 => cases at_
  · rw [symbols_]; rfl
  · decide
  · intro q p at_
    rw [sections_] at at_
    match q with
    | 0 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl⟩
    | 1 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl⟩
    | 2 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl⟩
    | 3 => cases at_; exact ⟨_,rfl,rfl,rfl,rfl⟩
    | _+4 => cases at_
  · rw [sections_]; rfl
  · intro q p s at_ hs kind
    rw [sections_] at at_
    have small (l : List Std.U8) (h) : (Slice.from l h).val = l := Slice.from_val l h
    match q with
    | 0 => cases at_; exact absurd kind (by decide)
    | 1 => cases at_; cases hs; exact ⟨_,string_bytes.1,by rw [slice,small]; rfl,by rw [slice,small]; rfl⟩
    | 2 => cases at_; cases hs; exact ⟨_,string_bytes.2,by rw [slice,small]; rfl,by rw [slice,small]; rfl⟩
    | 3 => cases at_; exact absurd kind (by decide)
    | _+4 => cases at_
  · intro q p at_
    rw [sections_] at at_
    have small (l : List bald_macho_types.RelocationInfo) (h) : (vec l h).val = l := Slice.from_val l h
    match q with
    | 0 => cases at_; rw [text,small]; rfl
    | 1 => cases at_; rw [string1,small]; rfl
    | 2 => cases at_; rw [string2,small]; rfl
    | 3 => cases at_; rw [data,small]; rfl
    | _+4 => cases at_

theorem cuts : Cuts object held parts allowed := by
  refine ⟨reads,cut,?_,fun q p at_ => ?_⟩
  · rw [show object.sym_sect.val = [0#u32,0#u32,2#u32,0#u32] from Slice.from_val _ _]; rfl
  · rw [sections_] at at_
    match q with
    | 0 => cases at_; exact ⟨_,_,_,rfl,.head _⟩
    | 1 => cases at_; exact ⟨_,_,_,rfl,.head _⟩
    | 2 => cases at_; exact ⟨_,_,_,rfl,.tail _ (.head _)⟩
    | 3 => cases at_; exact ⟨_,_,_,rfl,.head _⟩
    | _+4 => cases at_

/-! ### A link of it -/

def outs : List bald_macho_core.OutSec := [
  ⟨"__TEXT","__text",0x80000400#u32,2#u32,⟨8#u64,0#u64⟩,0x100004000#u64,0x4000#u32,false,0#u32,0#u32,vec []⟩,
  ⟨"__TEXT","__cstring",2#u32,0#u32,⟨4#u64,0#u64⟩,0x100004008#u64,0x4008#u32,false,0#u32,0#u32,vec []⟩,
  ⟨"__DATA","__data",0#u32,3#u32,⟨24#u64,0#u64⟩,0x100008000#u64,0x8000#u32,false,0#u32,0#u32,vec []⟩]
/-- The second string comes first. -/
def places : List (Option bald_macho_core.Placement) := [some ⟨0#u32,0#u64⟩,some ⟨1#u32,2#u64⟩,some ⟨1#u32,0#u64⟩,some ⟨2#u32,0#u64⟩]
def empty {α : Type} : bald_macho_name_map.NameMap α := ⟨vec [],vec []⟩
/-- How far each section moved, and where the names are. The tables don't say where a library's name is. -/
def known_ : bald_macho_known_addresses.KnownAddresses :=
  ⟨vec [18446744073709551615#u64,0x100004000#u64,18446744073709551615#u64],⟨slice [0#usize,4#usize],vec [0x100004000#u64,0x100004002#u64,0x100003ffe#u64,0x100007ff0#u64]⟩⟩
/-- All calls go through a thunk. Names 1 and 2 are `_main` and `_f`, which a library has. Name 0 is that of any local symbol. -/
def context : RelocContext := {
  out_secs := slice outs (by simp [outs]; scalar_tac), placements := ⟨slice [0#usize,4#usize],vec places (by simp [places]; scalar_tac)⟩, objects := slice [object], object_names := ⟨vec [0#usize,4#usize],vec [1#u32,2#u32,0#u32,3#u32]⟩
  globals := ⟨vec [0#u32,1#u32],vec [(1#u32,.Section 0#u32 0#u32 0#u64)]⟩
  imports := { stub := ⟨vec [0#u32,0#u32,1#u32],vec [(2#u32,0x10000c000#u64)]⟩, thumb_tails := empty, interwork := ⟨[]⟩, weak_stub := empty, objc_stub := ⟨vec [0#u32,0#u32,0#u32,1#u32],vec [(3#u32,0x10000e000#u64)]⟩, got := empty, names := ⟨vec [4#u64],1#usize⟩, tlv := empty
               local_got := empty, local_got_symbol := ⟨[]⟩, tlv_symbol := ⟨[]⟩ }
  demangle := false, overflows := false, sections := ⟨slice [object],vec [()],vec [()],vec [],vec [()]⟩, thunks := (fun _ => true,fun _ _ _ => .Ok 0x10000d000#u64)
  islands := (), known := some known_, thread_local := false }

def atom (sect start size : Nat) (names : Array Nat) (fixups : Array Fixup) : MachoLink.Atom := ⟨sect,start,size,names,fixups⟩
def calls : Fixup := ⟨0,⟨2,4,true,none⟩,.symbol 1,0⟩
def cutPiece (s : Section) (a : MachoLink.Atom) : MachoLink.Piece := { (default : MachoLink.Piece) with
  file := some 0, section_ := a.section_, segment := s.segment, «name» := s.name, flags := s.flags, align := s.align, address := s.address+a.start, size := a.size
  data := s.data.extract a.start (a.start+a.size), fixups := a.fixups, symbols := a.symbols }
def atoms : Array (Array MachoLink.Atom) := #[#[atom 0 0 8 #[] #[calls]],#[atom 1 0 2 #[] #[],atom 1 2 2 #[] #[]],#[atom 2 0 24 #[] #[points,toSecond,toFirst]]]

/-- The file that the Lean linker adds: the stub that calls `_objc_msgSend` with the selector `go`. What is in it doesn't matter here. -/
def stubSection : Section := ⟨"__TEXT","__objc_stubs",0x80000408,32,0,32,bytes (List.replicate 32 0),#[],0,0⟩
def made : ObjectFile := { path := "selector stubs", arch := .arm64, platforms := [], atoms := true, options := [], dataInCode := #[]
                           sections := #[stubSection], symbols := #[⟨"_objc_msgSend$go",.inside 0,0,true,false,0⟩] }
def stubAtoms : Array (Array MachoLink.Atom) := #[#[atom 0 0 32 #[] #[]]]

/-- Names don't matter to where the atoms are. -/
theorem divided : MachoLink.Read.divide { file with atoms := false } 0 file.sections[0]! #[] = .ok atoms[0]! ∧
    MachoLink.Read.divide { file with atoms := false } 1 file.sections[1]! #[] = .ok atoms[1]! ∧
    MachoLink.Read.divide { file with atoms := false } 2 file.sections[2]! #[] = .ok atoms[2]! := by
  refine ⟨?_,?_,?_⟩ <;> with_unfolding_all rfl

deriving instance Inhabited for MachoLink.Meaning.Seen

def link : MachoLink.Meaning.Link := { (default : MachoLink.Meaning.Link) with
  job := { (default : MachoLink.Job) with arch := .arm64, resolved := {
    table := { globals := #[⟨"_main",some ⟨0,0,{}⟩,false,false⟩,⟨"_objc_msgSend$go",some ⟨1,0,{}⟩,false,false⟩]
               index := (({} : Std.HashMap String Nat).insert "_main" 0).insert "_objc_msgSend$go" 1 }
    files := #[file,made], made := some 1, offered := ({} : Std.HashMap String MachoLink.Offered).insert "_f" ⟨⟨.library 0,false,false⟩,0⟩ } }
  pieces := { (default : MachoLink.Pieces) with
    all := #[cutPiece textRead (atoms[0]!)[0]!,cutPiece stringsRead (atoms[1]!)[0]!,cutPiece stringsRead (atoms[1]!)[1]!,cutPiece dataRead (atoms[2]!)[0]!,{ cutPiece stubSection (stubAtoms[0]!)[0]! with file := some 1 }]
    first := #[#[some 0,some 1,some 3],#[some 4]], atoms := #[atoms,stubAtoms], commons := {} } }
def image : MachoLink.Meaning.Image := {
  place := #[some 0x100004000,some 0x10000400a,some 0x100004008,some 0x100008000,some 0x10000e000]
  choices := #[#[{ stub := some 0x10000c000, renamed := true }],#[],#[],#[{ renamed := true },{ renamed := true },{ renamed := true }],#[]] }
def goes (a : Nat) : Option Nat := if a < 8 then some (0x100004000+a) else if a < 10 then some (0x10000400a+(a-8)) else if a < 12 then some (0x100004008+(a-10))
  else if 16 ≤ a ∧ a < 40 then some (0x100008000+(a-16)) else none
def world : MachoRelocWorld.World := {
  l := link, seen := default, im := image, text := fun n => if n = 0#u32 then "l_b" else if n = 1#u32 then "_main" else if n = 2#u32 then "_f" else if n = 3#u32 then "_objc_msgSend$go" else ""
  sel := { object := fun f => if f = 0 then some 0 else none, row := fun _ k => if k < 4 then some k else none, dropped := fun _ => False
           names := fun n => if n = "_main" then some (.place 0 0) else if n = "_f" then some (.import_ (.library 0)) else if n = "_objc_msgSend$go" then some (.selector "_objc_msgSend$go") else none }
  given := { part := fun _ => goes, common := fun _ => none, slot := fun _ => none, thread := fun _ => none, stub := fun n => if n = "_f" then some 0x10000c000 else none, library := fun _ => some 0 } }

theorem fits : world.given.Fits world.sel world.l world.im := by
  refine ⟨fun i f o b at_ _ file_ own => ?_,fun n i b _ is => ?_,fun _ _ _ _ _ _ _ _ _ _ no => no⟩
  · match i with
    | 0 => cases at_; rfl
    | 1 => cases at_; rfl
    | 2 => cases at_; rfl
    | 3 => cases at_; rfl
    | 4 => cases at_; cases file_; cases own
    | _+5 => cases at_
  · simp [world,link] at is

theorem placed : ∀ q : bald_macho_ids.InputSectionId, q.val < 4 → bald_macho_core.MachoPlacements.get context.placements ⟨0#u32,q⟩ = ok places[q.val]! := by
  intro q lt
  have one_ : q = 0#u32 ∨ q = 1#u32 ∨ q = 2#u32 ∨ q = 3#u32 := by
    rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 by omega) with h | h | h | h <;> simp [UScalar.eq_equiv,h]
  rcases one_ with rfl | rfl | rfl | rfl <;>
  · set_option maxRecDepth 100000 in
    forward [context,places,slice,vec]

/-- Where Bald put the pieces. -/
theorem went {q : bald_macho_ids.InputSectionId} {start : Nat} (lt : q.val < 4) (h : MachoTargets.Went (MachoRelocLookups.targets context) 0#u32 q start) :
    start = [0x100004000,0x10000400a,0x100004008,0x100008000][q.val]! := by
  obtain ⟨p,out,got,at_,rfl,_⟩ := h
  have got := Result.ok_injective ((placed q lt).symm.trans got)
  have : (MachoRelocLookups.targets context).out_secs.val = outs := Slice.from_val _ _
  rw [this] at at_
  rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 by omega) with h | h | h | h <;> rw [h] at got ⊢ <;> cases got <;> cases at_ <;> rfl

theorem parted : Parted context world 0#u32 object := by
  intro q p address v start at_ low high part here
  rw [sections_] at at_
  have lt : q.val < 4 := (List.getElem?_eq_some_iff.mp at_).1
  have := went lt here
  rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 by omega) with h | h | h | h <;> rw [h] at at_ this <;> cases at_
  all_goals change goes address = some v at part; unfold goes at part
  · replace low : 0 ≤ address := low
    replace high : address < 8 := high
    replace this : start = 0x100004000 := this
    show v = start+(address-0)
    rw [ite_eq_left (by omega)] at part
    cases part; omega
  · replace low : 8 ≤ address := low
    replace high : address < 10 := high
    replace this : start = 0x10000400a := this
    show v = start+(address-8)
    rw [ite_eq_right (by omega),ite_eq_left (by omega)] at part
    cases part; omega
  · replace low : 10 ≤ address := low
    replace high : address < 12 := high
    replace this : start = 0x100004008 := this
    show v = start+(address-10)
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)] at part
    cases part; omega
  · replace low : 16 ≤ address := low
    replace high : address < 40 := high
    replace this : start = 0x100008000 := this
    show v = start+(address-16)
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)] at part
    cases part; omega

/-! The numbers that the claim has for the three sections' atoms. Bald cut the strings where the claim does. -/
theorem numbers0 : MachoLink.Bald.Numbered world.l.pieces world.l.job.resolved 0 0 file.sections[0]! atoms[0]! 0 :=
  ⟨rfl,rfl,rfl,⟨_,_,divided.1⟩,fun i a h => by
    match i with
    | 0 => cases h; rfl
    | _+1 => cases h⟩
theorem numbers1 : MachoLink.Bald.Numbered world.l.pieces world.l.job.resolved 0 1 file.sections[1]! atoms[1]! 1 :=
  ⟨rfl,rfl,rfl,⟨_,_,divided.2.1⟩,fun i a h => by
    match i with
    | 0 => cases h; rfl
    | 1 => cases h; rfl
    | _+2 => cases h⟩
theorem numbers2 : MachoLink.Bald.Numbered world.l.pieces world.l.job.resolved 0 2 file.sections[2]! atoms[2]! 3 :=
  ⟨rfl,rfl,rfl,⟨_,_,divided.2.2⟩,fun i a h => by
    match i with
    | 0 => cases h; rfl
    | _+1 => cases h⟩

theorem spots : MachoRelocSpots.Spots context world 0#u32 0 object := by
  refine spots_is cuts means rfl fits parted fun q p at_ _ => ?_
  rw [sections_] at at_
  have strings_ (i : Nat) (a : MachoLink.Atom) (h : (atoms[1]!)[i]? = some a) : world.l.pieces.all[1+i]!.file = some 0 ∧
      world.l.pieces.all[1+i]!.address = 8+a.start ∧ 0 < a.size := by
    match i with
    | 0 => cases h; exact ⟨rfl,rfl,by decide⟩
    | 1 => cases h; exact ⟨rfl,rfl,by decide⟩
    | _+2 => cases h
  have where_ (c : Nat) (_ : c ≠ 0) (may : allowed 1 c) : c = 4 ∨ ∃ a ∈ atoms[1]!, a.start = c :=
    .inr ⟨(atoms[1]!)[1]!,(show (atoms[1]!)[1]! ∈ atoms[1]! by simp [atoms]),may.2.symm⟩
  match q with
  | 0 => cases at_; exact ⟨_,_,_,rfl,numbers0,fun i a h => (by
      match i with
      | 0 => cases h; exact ⟨rfl,rfl,by decide⟩
      | _+1 => cases h),fun c _ no => by cases no.1⟩
  | 1 => cases at_; exact ⟨_,_,_,rfl,numbers1,strings_,where_⟩
  | 2 => cases at_; exact ⟨_,_,_,rfl,numbers1,strings_,where_⟩
  | 3 => cases at_; exact ⟨_,_,_,rfl,numbers2,fun i a h => (by
      match i with
      | 0 => cases h; exact ⟨rfl,rfl,by decide⟩
      | _+1 => cases h),fun c _ no => by cases no.1⟩
  | _+4 => cases at_

/-- What the search for strings asks about an object. -/
theorem searched : MachoRelocApart.Cut object ∧ (∃ j, held.number 2 = some j ∧ MachoRelocServes.Row (numbers held) 2#u32 j) ∧
    MachoLink.Reloc.fold .arm64 (numbers held) 24 .nothing (data.relocs.val.map row) = .ok [points,toSecond,toFirst] := by
  refine ⟨cut_is cuts means (by rw [sections_]; simp; scalar_tac) (by rw [sections_]; decide),⟨2,rfl,row_once rfl⟩,?_⟩
  exact fold_read (h := parts.held) reads (q := 3) (p := data) (by rw [sections_]; rfl) ⟨_,rfl,rfl⟩ (by
    rw [show data.relocs.val = [pointer,lessMain,toString_,lessString,toStrings] from Slice.from_val _ _]
    intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl)

/-! ### What the names mean -/

theorem chosen_main : link.job.resolved.chosen "_main" = some ⟨0,0,{}⟩ := by
  simp [MachoLink.Resolved.chosen,CoreLink.Table.find?,link,Std.HashMap.getElem_insert]
theorem chosen_f : link.job.resolved.chosen "_f" = none := by
  simp [MachoLink.Resolved.chosen,CoreLink.Table.find?,link]
theorem chosen_go : link.job.resolved.chosen "_objc_msgSend$go" = some ⟨1,0,{}⟩ := by
  simp [MachoLink.Resolved.chosen,CoreLink.Table.find?,link]
theorem named_go : link.job.resolved.named "_objc_msgSend$go" = .global "_objc_msgSend$go" := by
  have : link.job.resolved.aliased "_objc_msgSend$go" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_go]; rfl
  change MachoLink.Referent.global (match link.job.resolved.aliased "_objc_msgSend$go" with | some t => _ | none => "_objc_msgSend$go") = _
  rw [this]
theorem home_go : link.job.resolved.home (.global "_objc_msgSend$go") = .inside 1 0 0 := by
  simp only [MachoLink.Resolved.home,chosen_go]; rfl
theorem named_main : link.job.resolved.named "_main" = .global "_main" := by
  have : link.job.resolved.aliased "_main" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_main]; rfl
  change MachoLink.Referent.global (match link.job.resolved.aliased "_main" with | some t => _ | none => "_main") = _
  rw [this]
theorem named_f : link.job.resolved.named "_f" = .global "_f" := by
  have : link.job.resolved.aliased "_f" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_f]; rfl
  change MachoLink.Referent.global (match link.job.resolved.aliased "_f" with | some t => _ | none => "_f") = _
  rw [this]
theorem home_main : link.job.resolved.home (.global "_main") = .inside 0 0 0 := by
  simp only [MachoLink.Resolved.home,chosen_main]; rfl
theorem home_f : link.job.resolved.home (.global "_f") = .outside ⟨.library 0,false,false⟩ := by
  simp [MachoLink.Resolved.home,chosen_f,MachoLink.headerNames]
  simp [link]

/-- The table has the two definitions that others can use, and it is honest. -/
theorem chosen : world.l.Chosen where
  strong f k s own strong := by
    match f with
    | 0 =>
      match k with
      | 0 => cases own; exact ⟨_,chosen_main,rfl,rfl⟩
      | 1 => cases own; cases strong
      | 2 => cases own; cases strong
      | 3 => cases own; cases strong
      | _+4 => cases own
    | 1 =>
      match k with
      | 0 => cases own; exact ⟨_,chosen_go,rfl,rfl⟩
      | _+1 => cases own
    | _+2 => cases own
  honest g mem := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,rfl,rfl,rfl,rfl⟩
    · cases List.mem_singleton.mp mem; exact ⟨_,rfl,rfl,rfl,rfl⟩
  follows g mem := by
    intro target alias_
    have a : link.job.resolved.aliased "_main" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_main]; rfl
    have b : link.job.resolved.aliased "_objc_msgSend$go" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_go]; rfl
    rcases List.mem_cons.mp mem with rfl | mem
    · cases (a.symm.trans alias_)
    · cases List.mem_singleton.mp mem; cases (b.symm.trans alias_)

theorem called : bald_macho_names.ObjectNames.get context.object_names ⟨0#u32,2#u32⟩ = ok 0#u32 := by
  set_option maxRecDepth 100000 in
  forward [context,slice,vec]

/-- The string's symbol is what the pointer asks for. -/
theorem named : ∃ j s, held.number 2 = some j ∧ MachoRelocReady.Named context world 0#u32 0 object 2#u32 j b_ 0#u32 file s := by
  refine named_read (parts := parts) cuts means chosen (by rw [show context.objects.val = [object] from Slice.from_val _ _]; rfl) rfl rfl
    (by rw [symbols_]; rfl) (by decide) called fun j s number at_ => ?_
  cases number
  cases at_
  refine ⟨rfl,by decide,fun _ => by decide,fun _ => by decide,fun _ => by decide,fun k p hk hp _ _ => ?_,fun weak => absurd weak (by unfold MachoTargets.weak; decide),fun no => no⟩
  rw [show object.sym_sect.val = [0#u32,0#u32,2#u32,0#u32] from Slice.from_val _ _] at hk
  cases hk
  rw [sections_] at hp
  cases hp
  decide

/-- Both strings are whole, and some piece has the end of the strings. -/
theorem whole : MachoRelocRuns.Run object string1 stringsRead ∧ MachoRelocRuns.Run object string2 stringsRead ∧ ∃ q, MachoRelocStrings.Holds object string2 12 q := by
  have cutting : MachoLink.Read.divide file 1 stringsRead #[] = .ok atoms[1]! := by with_unfolding_all rfl
  have run {q : Nat} {p : Sect} (at_ : object.sections.val[q]? = some p) (kind : p.flags.val % 256 = 2) (from_ : p.input_section.val = 1) : MachoRelocRuns.Run object p stringsRead :=
    run_is cuts means well at_ kind (by rw [from_]; rfl) (by rw [from_]; exact cutting) (fun c _ may => by
      rw [from_] at may
      exact .inr ⟨(atoms[1]!)[1]!,(show (atoms[1]!)[1]! ∈ atoms[1]! by simp [atoms]),may.2.symm⟩) (by decide)
  have second : object.sections.val[2]? = some string2 := by rw [sections_]; rfl
  exact ⟨run (q := 1) (by rw [sections_]; rfl) (by decide) rfl,run second (by decide) rfl,(holds_iff cuts means second rfl 12).mpr (by decide)⟩

#print axioms whole
#print axioms searched
#print axioms spots
#print axioms named

end MachoRelocExample
