import MachoLinkUtil

/-! An object with a pointer to a symbol of each kind. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
namespace MachoPointerCases

def slice {α : Type} (xs : List α) : Slice α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def vec {α : Type} (xs : List α) : alloc.vec.Vec α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def text (s : String) : Slice Std.U8 := slice (s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩)
def number (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

/-- All names. The number of a name is its place, and symbol `i` has name `i`, but the last has the name of the second. -/
def names : List (Slice Std.U8) := ["_other","_weak","_local","_number","_weak"].map text

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := List (Slice Std.U8)

instance : Calls Unit where
  function0 _ f := ok (.Ok (),f)
  function1 _ _ := ok ()
  function2 _ _ _ := ok ()
  function3 _ := ok ()
  function4 _ _ := ok false
  function5 _ a := ok (if a.object.val = 0 then some ⟨0#u32,0x10#u64⟩ else none)
  function6 _ y := ok (names.getD y.n_strx.val (text ""))
  function7 o _ := ok o.data
  function8 _ i := ok (number (if i.symbol.val = 4 then 1 else i.symbol.val))
  function9 t n := ok (t.getD n.val (text ""))
  function10 _ _ := ok true
  function11 _ _ _ _ := ok (.Err ())
  function12 _ _ _ := ok ()
  function13 _ _ _ _ _ := ok ()
  function14 _ _ _ _ _ := ok ()

/-- A field of 8 bytes at `at_` for symbol `i`. -/
def field (at_ : Std.I32) (i : Nat) : bald_macho_types.RelocationInfo := ⟨at_,number (0x0e000000+i)⟩

/-- The symbols are undefined, weak, private, a number, and one that is weak but private. The last pointer is to a section. -/
def object : bald_macho_input.MachoObject :=
  { copy_hashes := none, «name» := .ofList [], cputype := 0x100000c#i32, cpusubtype := 0#i32
    data := slice ([5#u8]++List.replicate 63 0#u8)
    flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := true, lto_generated := false
    lto_mtime := 0#u32, lto_weak_losers := none, outranked := false
    sections := vec [⟨toStr "__DATA",toStr "__data",0x100#u64,0x40#u64,0#u32,3#u32,0#u64,0#u32,0#u32,
      vec [field 0#i32 0,field 8#i32 1,field 16#i32 2,field 24#i32 3,field 32#i32 4,⟨40#i32,0x06000001#u32⟩],none⟩]
    symbols := vec [⟨0#u32,1#u8,0#u8,0#u16,0#u64⟩,⟨1#u32,0xf#u8,1#u8,0x80#u16,0x100#u64⟩,⟨2#u32,0xe#u8,1#u8,0#u16,0x108#u64⟩,
      ⟨3#u32,3#u8,0#u8,0#u16,7#u64⟩,⟨4#u32,0xe#u8,1#u8,0x80#u16,0x110#u64⟩]
    has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice []
    linker_options := vec [], optimization_hints := vec []
    data_in_code := (0#u32,0#u32), sym_sect := vec (List.replicate 5 0#u32), strtab_off := 0#usize, strtab_len := 0#usize
    references := () }

def input : PointerInputs where
  names := names
  weak_imports := ⟨vec [1#u64],1#usize⟩
  out_sections := slice [⟨.ofList [],.ofList [],0#u32,3#u32,⟨0x100#u64,0#u64⟩,0x8000#u64,0x8000#u32,false,0#u32,0#u32,vec [(⟨0#u32,0#u32⟩,0x10#u64)]⟩]
  placements := ⟨⟨slice [],vec []⟩⟩
  objects := slice [object]
  globals := ⟨vec [0#u32,1#u32,0#u32,2#u32],vec [(1#u32,.Section 0#u32 0#u32 0x100#u64),(3#u32,.Absolute 7#u64)]⟩
  object_names := ⟨vec [],vec []⟩
  imports := ⟨vec [1#u32],vec [(0#u32,1#i64)]⟩
  text_segment_index := 0#u8
  data_segments := slice [⟨.ofList [],0x4000#u64,0x4000#u64,0x4000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩,
    ⟨.ofList [],0x8000#u64,0x4000#u64,0x8000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩]
  image_base := 0#u64
  text_vmsize := 0x4000#u64
  weak_defs := ⟨vec [2#u64],1#usize⟩
  no_pie := false

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

/-- What dyld does for the pointers. -/
def rows : Option DataPointers := (observed (collect_pointers .alone input)).bind fun
  | .Ok d => some d
  | .Err _ => none

/-- A private symbol is that of its object, whatever others have the name. -/
def PointerShared : Option Nat := rows.map (·.weak_binds.val.length)
/-- A name that this object doesn't define can be that of a library. -/
def PointerImport : Option Nat := rows.map (·.direct_binds.val.length)
/-- Each address moves with the image once. -/
def PointerOnce : Option Nat := rows.map (·.rebases.val.length)
/-- A field is where its relocation says. -/
def PointerPlace : Option (List (Nat × Nat)) := rows.map (·.rebases.val.map fun r => (r.seg.val,r.seg_off.val))
/-- And in the segment that layout put it in. -/
def PointerSpot : Option (List (Nat × Nat)) := PointerPlace
/-- Thread-local descriptors have no addresses to move, but other sections do. -/
def PointerMoves : Option Nat := PointerOnce
/-- A name that may be missing stays so. -/
def PointerOptional : Option (List Bool) := rows.map (·.direct_binds.val.map (·.bind.weak))
/-- What a library's address is added to is in the field of the object. -/
def PointerField : Option (List Int) := rows.map (·.direct_binds.val.map (·.bind.addend.val))
def PointerAddend : Option (List Int) := PointerField
end MachoPointerCases
