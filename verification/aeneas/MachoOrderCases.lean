import MachoOrderFile

/-! Two files, of which the second goes first. They have three sections and one. The order file names the last section of the first file. -/
open Aeneas Aeneas.Std Result
open bald_macho_order_file
namespace MachoOrderCases

def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)
def vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

def part : bald_macho_input.MachoSection := ⟨toStr "__TEXT",toStr "__text",0#u64,8#u64,0#u32,2#u32,0#u64,0#u32,0#u32,vec [],none⟩
def object (layout : Std.U32) (sections : alloc.vec.Vec bald_macho_input.MachoSection) : bald_macho_input.MachoObject := {
  copy_hashes := none, «name» := "a.o", data := few [], cputype := 0#i32, cpusubtype := 0#i32, flags := 0#u32, layout_order := layout, platform := 0#u8, minimum_os := 0#u32
  has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, sections, symbols := vec [], references := (), has_indirect_symbols := false
  sym_name_lens := few [], sym_name_starts := few [], sym_name_hashes := few [], linker_options := vec [], optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec []
  strtab_off := 0#usize, strtab_len := 0#usize }
def objects : Slice bald_macho_input.MachoObject := few [object 2#u32 (vec [part,part,part]),object 1#u32 (vec [part])]

/-- Only the third section of a file has a rank. -/
def rank : core.ops.function.FnMut Unit Std.Usize (Option Std.Usize) :=
  ⟨⟨fun _ s => ok (if s = 2#usize then some 7#usize else none)⟩,fun _ s => ok (if s = 2#usize then some 7#usize else none,())⟩
def ranks : core.ops.function.Fn Unit bald_macho_input.MachoObject Unit := ⟨⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩,fun _ _ => ok ()⟩

def shown (l : List bald_macho_ids.AtomId) : List (Nat × Nat) := l.map fun a => (a.object.val,a.section.val)

/-- The atoms without an order file and with one. -/
def lists : Option (List (Nat × Nat) × List (Nat × Nat)) :=
  match (do
    let f ← files objects
    match f with
    | none => ok none
    | some f =>
      let a ← every objects (alloc.vec.Vec.deref f)
      let b ← ranked rank ranks objects (alloc.vec.Vec.deref f) ()
      ok (some (shown a.val,shown b.atoms.val)) : Result (Option (List (Nat × Nat) × List (Nat × Nat)))).match with
  | .ok r => r
  | _ => none

def OrderEvery := lists
def OrderFiles := lists
def OrderSplit := lists
def OrderRest := lists

end MachoOrderCases
