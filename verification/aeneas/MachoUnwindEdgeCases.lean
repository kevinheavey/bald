import MachoUnwindGraph

/-! What the functions of a small object need by its compact records. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_graph
namespace MachoUnwindEdgeCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := .from l h

abbrev Info := bald_macho_types.RelocationInfo

abbrev types : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit

attribute [local instance] types

/-- Section type 1 stands for compact records, and 2 for something else that has relocations. -/
def part (type : Std.U32) (size : Std.U64) (relocs : alloc.vec.Vec Info) : bald_macho_input.MachoSection :=
  ⟨(), (), 0#u64, size, 0#u32, 0#u32, 0#u64, type, 0#u32, relocs, none⟩

/-- Function 0 has an exception table and a personality function of this file, function 1 a personality function that has a name for other files, and
function 5 only an exception table. A relocation gives an address and the number of a section, which starts at one, or 2^27 and the row of a symbol. -/
def records : alloc.vec.Vec Info :=
  vec [⟨0#i32, 1#u32⟩, ⟨16#i32, 0x8000002#u32⟩, ⟨24#i32, 3#u32⟩, ⟨32#i32, 0x8000000#u32⟩, ⟨48#i32, 0x8000001#u32⟩, ⟨56#i32, 3#u32⟩, ⟨64#i32, 6#u32⟩, ⟨88#i32, 3#u32⟩]

def symbol (type : Std.U8) : bald_macho_types.Nlist64 := ⟨0#u32, type, 0#u8, 0#u16, 0#u64⟩

def object : bald_macho_input.MachoObject where
  copy_hashes := none
  «name» := ""
  data := slice []
  cputype := 16777228#i32
  cpusubtype := 0#i32
  flags := 0#u32
  layout_order := 0#u32
  platform := 0#u8
  minimum_os := 0#u32
  has_weak_definitions := false
  lto_generated := false
  lto_mtime := 0#u32
  lto_weak_losers := none
  sections := vec [part 0#u32 4#u64 (vec []), part 0#u32 4#u64 (vec []), part 0#u32 4#u64 (vec []), part 0#u32 4#u64 (vec []), part 1#u32 96#u64 records, part 0#u32 4#u64 (vec []), part 2#u32 32#u64 (vec [⟨0#i32, 4#u32⟩, ⟨24#i32, 3#u32⟩])]
  symbols := vec [symbol 15#u8, symbol 15#u8, symbol 14#u8]
  references := ()
  has_indirect_symbols := false
  sym_name_lens := slice []
  sym_name_starts := slice []
  sym_name_hashes := slice []
  linker_options := vec []
  optimization_hints := vec []
  data_in_code := (0#u32, 0#u32)
  sym_sect := vec [1#u32, 3#u32, 3#u32]
  strtab_off := 0#usize
  strtab_len := 0#usize

/-- Relocations of 32-bit ARM don't occur, and the others come in order. -/
instance calls : Calls Unit where
  function0 _ _ _ := fail .panic
  function1 _ _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic
  function5 _ := ok object
  function6 s kind := ok (match kind with | .CompactUnwind => decide (s.flags = 1#u32) | _ => decide (s.flags = 2#u32))
  function7 _ _ := fail .panic
  function8 _ _ := fail .panic
  function9 _ _ := ok ⟨[]⟩
  function10 relocs := if relocs.val.Pairwise (fun a b => (IScalar.hcast .U64 a.r_address : Std.U64).val ≤ (IScalar.hcast .U64 b.r_address : Std.U64).val) then ok (.Borrowed relocs) else fail .panic

/-- No function needs anything yet. -/
def rows : Slice (alloc.vec.Vec bald_macho_ids.AtomId) := slice [vec [], vec [], vec [], vec [], vec [], vec [], vec []]

/-- The sections that each function needs. -/
def needs := (get (add_compact_unwind_edges () 0#u32 rows)).map fun rows => rows.val.map fun row => row.val.map fun a => (UScalar.val a.section : Nat)

/-- Each record starts at its function. -/
def EdgeStart := needs
/-- The exception table comes last. -/
def EdgeTable := needs
/-- The personality function comes before it. -/
def EdgePersonality := needs
/-- The function needs the table, not the other way round. -/
def EdgeFrom := needs
/-- The same for the personality function. -/
def EdgeOwner := needs
/-- Personality functions with a name for other files are left to others. -/
def EdgeShown := needs
/-- Sections without tables are skipped, and no others. -/
def EdgeSkip := needs
/-- Only sections with compact records count. -/
def EdgeKind := needs
/-- A record ends where the next one starts. -/
def EdgeEnd := needs
/-- A field has the relocation at its own address. -/
def EdgeField := needs
/-- Symbols lead to sections if they are defined there. -/
def EdgeDefined := needs

end MachoUnwindEdgeCases

