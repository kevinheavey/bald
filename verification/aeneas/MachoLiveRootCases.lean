import MachoLiveRoots

/-! What a small object keeps although nothing refers to it. -/
open Aeneas Aeneas.Std Result bald_macho_live_roots
namespace MachoLiveRootCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := .from l h

instance types : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit

/-- No section is one that Bald cuts or keeps by its name. -/
instance calls : Calls Unit where
  function0 := fail .panic
  function1 _ := ok false
  function2 _ := ok false

def tells (l : List Nat) : core.ops.function.Fn Unit Std.Usize Bool := ⟨⟨⟨fun _ k => ok (l.contains k.val)⟩, fun _ k => ok (l.contains k.val, ())⟩, fun _ k => ok (l.contains k.val)⟩

def symbol (type desc value : Nat) : bald_macho_types.Nlist64 := ⟨0#u32, ⟨BitVec.ofNat 8 type⟩, 0#u8, ⟨BitVec.ofNat 16 desc⟩, ⟨BitVec.ofNat 64 value⟩⟩
def part (flags : Nat) : bald_macho_input.MachoSection (σ := Unit) := ⟨(), (), 0#u64, 64#u64, 0#u32, 0#u32, 0#u64, ⟨BitVec.ofNat 32 flags⟩, 0#u32, vec [], none⟩

/-- Section 1 has initializers, 2 has terminators, and 5 replaces functions. The symbols are
0. a local one in section 0, pinned,
1. a weak one in 1 that others may see, but another file's replaces it,
2. a weak one in 3, pinned, that is replaced too,
3. a local one in 3,
4. hidden storage that the linker makes,
5. storage that others see,
6. a label in 1, and
7. one in 4 that others see. -/
def object (flags : Std.U32) : bald_macho_input.MachoObject (σ := Unit) where
  copy_hashes := none
  «name» := ""
  data := slice []
  cputype := 16777228#i32
  cpusubtype := 0#i32
  flags := flags
  layout_order := 0#u32
  platform := 0#u8
  minimum_os := 0#u32
  has_weak_definitions := false
  lto_generated := false
  lto_mtime := 0#u32
  lto_weak_losers := none
  outranked := false
  sections := vec [part 0, part 9, part 10, part 0, part 0, part 13]
  symbols := vec [symbol 14 0x20 0, symbol 15 0x80 0, symbol 15 0xa0 0, symbol 14 0 0, symbol 0x11 0 8, symbol 1 0 8, symbol 14 0 0, symbol 15 0 0]
  references := ()
  has_indirect_symbols := false
  sym_name_lens := slice []
  sym_name_starts := slice []
  sym_name_hashes := slice []
  linker_options := vec []
  optimization_hints := vec []
  data_in_code := (0#u32, 0#u32)
  sym_sect := vec [0#u32, 1#u32, 3#u32, 3#u32, 0#u32, 0#u32, 1#u32, 4#u32]
  strtab_off := 0#usize
  strtab_len := 0#usize

/-- Names 1 and 2 mean two weak definitions of object 5. -/
def names : Names Unit Unit where
  definitions := ⟨vec [none, some (⟨5#u32, 7#u32⟩, true), some (⟨5#u32, 8#u32⟩, true), none, none, none, none, none]⟩
  object_names := ⟨vec [0#usize, 8#usize], vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32]⟩
  auto_hidden := false
  asked := ()
  label := ()

def found (flags : Std.U32) := (get (object_roots (tells [1, 5, 7]) (tells [6]) (object flags) 0#usize names)).map fun f =>
  (f.atoms.val.map fun a => ((UScalar.val a.object, UScalar.val a.section) : Nat × Nat), f.names.val.map (UScalar.val ·), f.private_common)

/-- The object promises that its sections may be cut at their symbols. -/
def cut := found 0x2000#u32
/-- Rows 0 and 2 are pinned. -/
def LivePins := cut
/-- Rows 1, 5 and 7 are for others. -/
def LiveShown := cut
/-- Another definition replaces the only name in section 1. -/
def LiveReplaced := cut
/-- Section 3 has a name that is no label. -/
def LiveLabel := cut
/-- So the pinned name there counts. -/
def LiveSecond := cut
/-- Nothing refers to section 2. -/
def LiveTypes := cut
/-- Rows 1 and 2 are the definitions that lose. -/
def LiveChosen := cut
/-- Something may look up the storage. -/
def LiveTaken := cut
/-- It promises nothing, so all these sections stay. -/
def LiveWhole := found 0#u32

end MachoLiveRootCases
