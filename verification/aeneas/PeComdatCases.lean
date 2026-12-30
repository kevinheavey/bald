import PeComdatSelect

/-! An object with chains of associated sections. -/
open Aeneas Aeneas.Std Result bald_pe_comdat_select
namespace PeComdatCases

instance : Foreign Unit := by constructor <;> exact Unit
/-- Sections 5 and 6 aren't for the image, but 6 is DWARF that is kept. -/
instance calls : Calls Unit := by
  constructor
  case function4 => exact fun _ (i : Std.Usize) => ok (i.val = 5 ∨ i.val = 6)
  case function5 => exact fun _ (i : Std.Usize) => ok (i.val = 6)
  case function2 => intros; exact ok ()
  all_goals first
    | (intro machine; exact (ok (machine = 42561#u16) : Result Bool))
    | (intros; exact fail .panic)

def number (n : Nat) : bald_pe_write_types.InputSectionId := ⟨BitVec.ofNat 32 n⟩
def few {α : Type} (l : List α) (small : l.length ≤ 9 := by decide) : Slice α := .from l (by scalar_tac)

def object : bald_coff.CoffObject (σ := Unit) :=
  { «name» := "a.obj", origin := (), data := few [], header := ⟨34404#u16,8#u32,0#u32,0#u32,0#u32,0#u16,0#u16⟩, sections := .Borrowed (few []),
    selected_comdats := ⟨few []⟩, hotpatch_padding := 0#u32, lto_generated := false, lto_summary := none, symbols := (), ahead := (), symbol_records := few []
    symbol_format := .Regular, defined_external_count := 0#usize, string_table_off := 0#usize, long_section_names := (), notes := (), directive_kinds := ()
    name_ids := ⟨none⟩, markers := ⟨none⟩, non_gnu := ⟨none⟩ }

/-- Section 1 goes with 3 and that one with 0, which stays. Section 4 goes with 2, a copy that lost, and 7 with 5. -/
def roles : Slice (Option bald_pe_comdat.Comdat) :=
  few [none,some (.Associative (number 3)),some .Discarded,some (.Associative (number 0)),some (.Associative (number 2)),none,none,some (.Associative (number 5))]
def kept : Slice Bool := few [true,false,false,false,true,true,true,true]

def shown (roles : Slice (Option bald_pe_comdat.Comdat)) (kept : Slice Bool) : Option (Option (List Bool)) :=
  match (resolve_comdat_associations object roles kept).match with
  | .ok (.Ok _,s) => some (some s.val)
  | .ok (.Err _,_) => some none
  | _ => none

def ComdatFollows := shown roles kept
def ComdatChain := shown roles kept
def ComdatLast := shown roles kept
def ComdatDropped := shown roles kept
/-- Two sections that go with each other. -/
def ComdatMark := shown (few [some (.Associative (number 1)),some (.Associative (number 0))]) (few [true,true])
end PeComdatCases
