import MachoInitOffsets

/-! Two objects with initializers. The first has two in one table, and the linker drops one of the two tables of the second. -/
open Aeneas Aeneas.Std Result bald_macho_init_offsets
namespace MachoStartCases

def slice {α : Type} (xs : List α) : Slice α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def vec {α : Type} (xs : List α) : alloc.vec.Vec α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def number (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit

/-- Symbol `i` is at `0x1000*(i+1)`. -/
instance : Calls Unit where
  function0 i := i.default
  function1 _ r _ := r
  function2 _ := ok ()
  function3 _ a := ok (some ⟨0#u32,⟨BitVec.ofNat 64 (0x10+0x10*a.object.val)⟩⟩)
  function4 := ok ⟨vec [],none⟩
  function5 o _ := ok o.data
  function6 _ a := ok (some (a.object.val = 0 || a.section.val = 1))
  function7 _ i := ok i.symbol
  function8 _ _ r := ok (.Ok ⟨BitVec.ofNat 64 (0x100000000+0x1000*(r.r_info.val%256+1))⟩)
  function9 s := ok s
  function10 _ _ _ _ := ok (.Ok ())
  function11 os _ _ := ok os
  function12 _ _ _ := ok ()
  function13 _ _ _ _ _ := ok (.Ok ())

/-- A pointer at `at_` to symbol `i`. -/
def field (at_ : Std.I32) (i : Nat) : bald_macho_types.RelocationInfo := ⟨at_,number (0x0e000000+i)⟩

def part (type : Std.U32) (relocs : List bald_macho_types.RelocationInfo) : bald_macho_input.MachoSection :=
  ⟨toStr "",toStr "",0#u64,16#u64,0#u32,3#u32,0#u64,type,0#u32,vec relocs,none⟩

def object (data : List Std.U8) (sections : List bald_macho_input.MachoSection) : bald_macho_input.MachoObject :=
  { copy_hashes := none, «name» := .ofList [], cputype := 0x100000c#i32, cpusubtype := 0#i32
    data := slice data
    flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := false, lto_generated := false
    lto_mtime := 0#u32, lto_weak_losers := none, outranked := false
    sections := vec sections
    symbols := vec [⟨0#u32,0xe#u8,1#u8,0#u16,0#u64⟩,⟨1#u32,0xe#u8,1#u8,0#u16,4#u64⟩,⟨2#u32,0xe#u8,1#u8,0#u16,8#u64⟩,⟨3#u32,0xe#u8,1#u8,0#u16,8#u64⟩]
    has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice []
    linker_options := vec [], optimization_hints := vec []
    data_in_code := (0#u32,0#u32), sym_sect := vec (List.replicate 4 0#u32), strtab_off := 0#usize, strtab_len := 0#usize
    references := () }

def zeros : List Std.U8 := List.replicate 16 0#u8

def objects : Slice bald_macho_input.MachoObject :=
  slice [object zeros [part 0#u32 [],part 9#u32 [field 8#i32 0,field 0#i32 1]],object zeros [part 9#u32 [field 0#i32 2],part 9#u32 [field 0#i32 3]]]

def live : bald_macho_live_state.LiveSections := ⟨⟨slice [],vec []⟩,none,none⟩

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

def planned (os : Slice bald_macho_input.MachoObject) : Option Plan := (observed (convert () .alone os (some live) .Arm64)).bind fun
  | (.Ok p,_) => some p
  | _ => none

/-- The symbols of the functions, by table. -/
def taken (os : Slice bald_macho_input.MachoObject) : Option (List (List Nat)) :=
  (planned os).map (·.sections.val.map (·.relocations.val.map (·.r_info.val%256)))

/-- What `write` leaves in 0x40 bytes: the number at each place. -/
def written : Option (List Nat) := do
  let p ← planned objects
  let table {V : Type} : bald_macho_name_map.NameMap V := ⟨vec [],vec []⟩
  let context : bald_macho_reloc_target.RelocTargetContext :=
    ⟨slice [⟨.ofList [],.ofList [],0x16#u32,2#u32,⟨0x20#u64,0#u64⟩,0x100004000#u64,0#u32,false,0#u32,0#u32,vec []⟩],⟨⟨slice [],vec []⟩⟩,objects,⟨vec [],vec []⟩,table,false⟩
  match ← observed (Plan.write p (slice (List.replicate 0x40 0#u8)) context
    ⟨table,table,⟨[]⟩,table,table,table,⟨vec [],0#usize⟩,table,table,⟨[]⟩,⟨[]⟩⟩ 0x100000800#u64) with
  | (.Ok (),out) => some ((List.range 16).map fun i => (List.range 4).foldl (fun n k => n+(out.val[4*i+k]?.elim 0 (·.val))*256^k) 0)
  | _ => none

/-- An object whose table has a gap, and one with an addend. -/
def gap : Slice bald_macho_input.MachoObject := slice [object (List.replicate 24 0#u8) [part 9#u32 [field 0#i32 0,field 16#i32 1]]]
def addend : Slice bald_macho_input.MachoObject := slice [object (List.replicate 8 0#u8++[1#u8]++List.replicate 7 0#u8) [part 9#u32 [field 0#i32 0,field 8#i32 1]]]

/-- Functions run in the order of their places. -/
def StartSort : Option (List (List Nat)) := taken objects
/-- What the linker drops doesn't run. -/
def StartLive : Option (List (List Nat)) := taken objects
/-- Every place of a table has a function. -/
def StartGap : Bool := (taken gap).isNone
/-- Offsets have no addends. -/
def StartAddend : Bool := (taken addend).isNone
/-- Each function has its own place. -/
def StartPlace : Option (List Nat) := written
/-- Offsets count from the header. -/
def StartBase : Option (List Nat) := written
end MachoStartCases
