import MachoLiveDefinitions

/-! What an object offers to the walk's table of names, and which atom a position leads to, in a small example. -/
open Aeneas Aeneas.Std Result bald_macho_live_definitions
namespace MachoLiveNameCases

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

instance calls : Calls Unit where
  function0 _ _ := ok false

def symbol (type desc : Nat) : bald_macho_types.Nlist64 := ⟨0#u32, ⟨BitVec.ofNat 8 type⟩, 1#u8, ⟨BitVec.ofNat 16 desc⟩, 0#u64⟩
def atom : bald_macho_input.MachoSection (σ := Unit) := ⟨(), (), 0#u64, 64#u64, 0#u32, 0#u32, 0#u64, 0#u32, 0#u32, vec [], none⟩

/-- The symbols are a local one in atom 0, an external one in atom 1, one that the object doesn't define, and a weak one in atom 1. -/
def object : bald_macho_input.MachoObject (σ := Unit) where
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
  outranked := false
  sections := vec [atom, atom]
  symbols := vec [symbol 14 0, symbol 15 0, symbol 1 0, symbol 15 128]
  references := ()
  has_indirect_symbols := false
  sym_name_lens := slice []
  sym_name_starts := slice []
  sym_name_hashes := slice []
  linker_options := vec []
  optimization_hints := vec []
  data_in_code := (0#u32, 0#u32)
  sym_sect := vec [0#u32, 1#u32, 0#u32, 1#u32]
  strtab_off := 0#usize
  strtab_len := 0#usize

/-- Rows 0 to 3 of object 0 have the names 10 to 13. -/
def names : bald_macho_names.ObjectNames := ⟨vec [0#usize, 4#usize], vec [10#u32, 11#u32, 12#u32, 13#u32]⟩

/-- A table that writes down what it hears. -/
def written : Least (List (Nat × Nat × Nat × Nat)) where
  lower t n x a := ok (t ++ [(n.val, x.val, UScalar.val a.object, UScalar.val a.section)])

def offered := get (offer written object 0#usize names [])
/-- The weak one comes after all strong ones. -/
def LiveLater := offered
/-- Only what the object defines for others. -/
def LiveDefines := offered

/-- Whether a later strong or weak definition replaces none, a strong one or a weak one. -/
def LiveBetter := [none, some (⟨0#u32, 0#u32⟩, false), some (⟨0#u32, 0#u32⟩, true)].flatMap fun known => [get (better known false), get (better known true)]

/-- The atom of the weak one. -/
def LivePlace := (get (bald_macho_live_definitions.target (slice [object]) ⟨BitVec.ofNat 64 (2^63 + 3)⟩)).map
  (·.map fun a => ((UScalar.val a.1.object, UScalar.val a.1.section), a.2))

end MachoLiveNameCases
