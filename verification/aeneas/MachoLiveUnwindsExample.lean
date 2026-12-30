import RunForward
import MachoLiveUnwinds
import MachoLinkUnwindLink

/-! The graph of a small object with compact records, for which the assumptions of `unwinds` hold. All of it stays. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_live RunForward MachoLiveStep MachoLiveRun MachoLiveStage MachoLiveUnwinds
open MachoLink.Bald (Parts Edged Walked)
open MachoLink (UnwindLink.parts)
namespace MachoLiveUnwindsExample

local macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩

abbrev types : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
attribute [local instance] types
/-- The section for debuggers has the records. -/
abbrev calls : Calls Unit where
  function0 _ _ := ok none
  function1 s kind := ok (match kind with | .CompactUnwind => s.flags = 0x2000000#u32 | _ => false)
  function2 _ _ _ _ := ok none
  function3 _ _ _ _ := ok none
  function4 _ _ _ := ok none
attribute [local instance] calls

def symbol (type : Std.U8) (section_ : Std.U8) (value : Std.U64) : bald_macho_types.Nlist64 := ⟨0#u32, type, section_, 0#u16, value⟩
def atom (flags : Std.U32) (size : Std.U64) (relocs : alloc.vec.Vec bald_macho_types.RelocationInfo) : bald_macho_input.MachoSection (σ := Unit) :=
  ⟨(), (), 0#u64, size, 0#u32, 2#u32, 0#u64, flags, 0#u32, relocs, none⟩
/-- As in `MachoLink.UnwindLink`: pointers to a section, or to a symbol. -/
def records : alloc.vec.Vec bald_macho_types.RelocationInfo :=
  vec [⟨0#i32, 0x6000001#u32⟩, ⟨16#i32, 0xE000001#u32⟩, ⟨24#i32, 0x6000003#u32⟩, ⟨32#i32, 0xE000001#u32⟩, ⟨48#i32, 0xE000000#u32⟩]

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
  sections := vec [atom 0#u32 4#u64 (vec []), atom 0#u32 4#u64 (vec []), atom 0#u32 4#u64 (vec []), atom 0x2000000#u32 64#u64 records]
  symbols := vec [symbol 15#u8 1#u8 0#u64, symbol 14#u8 2#u8 4#u64]
  references := ()
  has_indirect_symbols := false
  sym_name_lens := slice []
  sym_name_starts := slice []
  sym_name_hashes := slice []
  linker_options := vec []
  optimization_hints := vec []
  data_in_code := (0#u32, 0#u32)
  sym_sect := vec [0#u32, 1#u32]
  strtab_off := 0#usize
  strtab_len := 0#usize

def main : Ref := ⟨0#u32, 0#u32⟩
def own : Ref := ⟨0#u32, 1#u32⟩
def table : Ref := ⟨0#u32, 2#u32⟩
/-- `_main` leads to its personality function and its exception table. -/
def graph_ : graph.Graph (σ := Unit) where
  objects := slice [object]
  lookups := slice [()]
  names := ⟨vec [0#usize, 2#usize], vec [0#u32, 1#u32]⟩
  definitions := ⟨vec [some (main, false), none]⟩
  edges := { «local» := ⟨slice [0#usize, 4#usize], vec [vec [own, table], vec [], vec [], vec []]⟩, named := ⟨vec []⟩ }

def ids (s : String) : Name := if s = "_main" then 0#u32 else 1#u32
def setting : Setting Unit := ⟨graph_, fun k => if k.val = 0 then some main else none, fun _ i => i⟩

def parts (o : Nat) : Option Parts := MachoLink.UnwindLink.walk.parts o

theorem shows_ : Shows object UnwindLink.parts where
  arch := by decide
  arm _ := by decide
  sections := rfl
  records n rs h := by
    rcases MachoLink.UnwindLink.four h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
  rows k y h := by
    rcases MachoLink.TwoFiles.two h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl, rfl⟩
  home := rfl
  frames n s t hs ht _ no := by
    rcases MachoLink.UnwindLink.four ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    case inr.inr.inr => exact absurd rfl no
    all_goals cases hs; exact ⟨rfl, rfl⟩

theorem knows : Knows setting parts ids where
  objects o q h := by
    obtain ⟨rfl, rfl⟩ := MachoLink.UnwindLink.only h
    exact ⟨object, rfl, shows_⟩
  names o k q y h at' := by
    obtain ⟨_, rfl⟩ := MachoLink.UnwindLink.only h
    rcases MachoLink.TwoFiles.two at' with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [show k = 0#u32 from UScalar.eq_of_val_eq e]; rfl
    · rw [show k = 1#u32 from UScalar.eq_of_val_eq e]; rfl

theorem row_ : ∃ row, bald_ragged_table.RaggedTable.row graph_.edges.local (UScalar.cast .Usize (0#u32 : Std.U32)) = ok row ∧ row.val[0]? = some (vec [own, table]) := by
  refine ⟨slice [vec [own, table], vec [], vec [], vec []], ?_, by rw [show (slice _).val = _ from Slice.from_val _ _]; rfl⟩
  set_option maxRecDepth 100000 in
  forward [graph_, vec, slice]

/-- **The walk's edges are those that the claim asks for, and it uses the name of the other personality function.** -/
theorem records_walked : let w := walked setting parts ids (fun _ => True) (fun _ => True)
    w.Unwinds (edge setting) ∧ edge setting 0 0 1 ∧ edge setting 0 0 2 := by
  obtain ⟨row, run, first⟩ := row_
  have mem : (vec [own, table]).val = [own, table] := Slice.from_val _ _
  have one : edge setting 0 0 1 := ⟨main, own, row, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, run, first, by rw [mem]; simp⟩
  have two : edge setting 0 0 2 := ⟨main, table, row, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, run, first, by rw [mem]; simp⟩
  refine ⟨unwinds knows (fun _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) ?_ ?_ ?_ ?_, one, two⟩
  · intro o q n s rs hq table j room f mf at_ m lead r mr place t lead'
    obtain ⟨rfl, rfl, rfl | rfl⟩ := MachoLink.UnwindLink.edged o q n s rs hq table j room f mf at_ m lead r mr place t lead'
    · exact one
    · exact two
  · intro o q n s rs x hq table hx
    obtain ⟨rfl, rfl⟩ := MachoLink.UnwindLink.only hq
    obtain ⟨rfl, _, _⟩ := MachoLink.UnwindLink.compact table
    cases hx
    exact ⟨_, rfl, rfl, rfl⟩
  · intro o q r y hq hy
    obtain ⟨_, rfl⟩ := MachoLink.UnwindLink.only hq
    rcases MachoLink.TwoFiles.two hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · intro o q n s rs hq table
    obtain ⟨rfl, rfl⟩ := MachoLink.UnwindLink.only hq
    obtain ⟨rfl, _, _⟩ := MachoLink.UnwindLink.compact table
    exact ⟨⟨0#u32, 3#u32⟩, ⟨rfl, rfl⟩, trivial⟩

#print axioms records_walked
end MachoLiveUnwindsExample
