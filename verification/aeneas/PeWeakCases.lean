import PeWeak

/-! The weak defaults of one name, one after another, and which one it keeps under each way to choose. -/
open Aeneas Aeneas.Std Result bald_pe_weak
namespace PeWeakCases

instance : Foreign Unit := by constructor <;> first | exact Unit | exact fun _ => Unit

def bytes (l : List Std.U8) (small : l.length ≤ 9 := by decide) : Slice Std.U8 := .from l (by scalar_tac)

/-- Symbol 0 is the number 0, symbol 1 is a function, and other files see both. -/
def symbol (i : Std.Usize) : bald_coff_types.Symbol :=
  { name_raw := Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8], «at» := 0#u32, value := 0#u32
    section_number := if i.val = 0 then bald_coff_types.IMAGE_SYM_ABSOLUTE else 1#i32, sym_type := 0#u16, storage_class := 2#u8, aux_count := 0#u8 }

/-- No name is an ARM64EC one, and a file defines `s` as something else than 0. -/
instance : Calls Unit := ⟨fun _ i => ok (symbol i),fun _ => ok none,fun _ s _ => ok s,fun _ => ok ⟨[bytes [115#u8]]⟩⟩

def object : bald_coff.CoffObject (σ := Unit) :=
  { «name» := "", origin := (), data := bytes [], header := ⟨0#u16,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16⟩, sections := (), selected_comdats := alloc.vec.Vec.new _
    hotpatch_padding := 0#u32, lto_generated := false, lto_summary := none, symbols := (), ahead := (), symbol_records := bytes [], symbol_format := .Regular
    defined_external_count := 0#usize, string_table_off := 0#usize, long_section_names := (), notes := (), directive_kinds := (), name_ids := (), markers := (), non_gnu := () }

/-- The fallback of the name after these came, each a fallback with its symbol and the way to search. -/
def keeps (last msvc prefer : Bool) (l : List (Std.U8 × Std.U32 × Std.U32)) : Option (List Nat) :=
  let start : Selection (σ := Unit) :=
    { names := ⟨[]⟩, «local» := alloc.vec.Vec.new _, ordered := alloc.vec.Vec.new _, zero := ⟨[]⟩, anti := ⟨[]⟩, nonzero := none, last, msvc, gnu_ld := false
      auto_imports_loaded := false, imports := (), strong := () }
  let all := l.foldlM (fun s x => Selection.insert false s (.from [object] (by scalar_tac)) ⟨bytes [110#u8],.from [x.1] (by simp; scalar_tac),0#usize,x.2.1,x.2.2⟩ prefer) start
  match all.match with
  | .ok s => some (s.names.entries.flatMap fun e => e.2.val.map (·.val))
  | _ => none

/-- `lld-link` takes the last one. -/
def DefaultLast := keeps true false false [(97#u8,1#u32,1#u32),(98#u8,1#u32,1#u32)]
/-- LINK only takes an alias (3) in the place of an anti-dependency (4). -/
def DefaultSearch := keeps false true false [(97#u8,1#u32,4#u32),(98#u8,1#u32,1#u32),(99#u8,1#u32,3#u32)]
/-- MinGW's `ld.lld` prefers anything to the number 0, but not one 0 to another. -/
def DefaultZero := keeps false false true [(97#u8,0#u32,1#u32),(98#u8,0#u32,1#u32)]
/-- A 0 stays if a file defines its name as something else. -/
def DefaultStrong := keeps false false true [(115#u8,0#u32,1#u32),(98#u8,1#u32,1#u32)]
/-- An anti-dependency gives way to any other. -/
def DefaultFirst := keeps true false false [(97#u8,1#u32,4#u32),(98#u8,1#u32,1#u32)]
end PeWeakCases
