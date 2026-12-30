import PeComdat

/-! `led` for an object with a function in `.text$f`, its unwind data in `.xdata$f`, for which no symbol follows, and constants in `.rdata$g`, which a
static symbol names. -/
open Aeneas Aeneas.Std Result bald_pe_comdat
namespace PeLedCases

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := .from l h

/-- The sections of an object are their names here, and its symbols are a list. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := List bald_coff_types.Symbol
  type3 := List (Slice Std.U8)
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Std.U32

def header : bald_coff_types.SectionHeader := ⟨.repeat _ 0#u8, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u16, 0#u16, 0#u32⟩

def entry {α : Type} (l : List α) (i : Std.Usize) : Result α :=
  match l[i.val]? with
  | some x => ok x
  | none => fail .panic

/-- The name of symbol `i` is the byte `i`. -/
instance calls : Calls Unit where
  function0 _ i := ok (slice [⟨BitVec.ofNat 8 i.val⟩])
  function1 o i := entry (α := Slice Std.U8) o.sections i
  function2 _ := ok (slice [header, header, header])
  function3 s i := entry (α := bald_coff_types.Symbol) s i
  function4 s := ok ⟨⟨0#usize, 5#usize⟩, s⟩
  function5 s i := entry (α := bald_coff_types.Symbol) s i
  function6 s i := do let y ← entry (α := bald_coff_types.Symbol) s i; ok (y, s)
  function7 _ := ok false
  function8 _ _ := ok ()
  function9 _ _ _ := ok false
  function10 _ _ _ := ok ()

/-- A symbol in a section, counted from one. One with an auxiliary record is the definition of the section. -/
def symbol (place : Std.I32) (class_ aux : Std.U8) (value : Std.U32) : bald_coff_types.Symbol :=
  ⟨.make 8#usize [1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8], 0#u32, value, place, 0#u16, class_, aux⟩

def xdata : Slice Std.U8 := slice [46#u8, 120#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 102#u8]

def object : bald_coff.CoffObject (σ := Unit) where
  «name» := "a.obj"
  origin := ()
  data := slice []
  header := ⟨0#u16, 0#u32, 0#u32, 0#u32, 0#u32, 0#u16, 0#u16⟩
  sections := [slice [46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8, 102#u8], xdata, slice [46#u8, 114#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 103#u8]]
  selected_comdats := ⟨slice []⟩
  hotpatch_padding := 0#u32
  lto_generated := false
  lto_summary := none
  symbols := [symbol 1#i32 3#u8 1#u8 0#u32, symbol 2#i32 3#u8 1#u8 0#u32, symbol 3#i32 3#u8 1#u8 0#u32, symbol 1#i32 2#u8 0#u8 0#u32, symbol 3#i32 3#u8 0#u8 0#u32]
  ahead := ()
  symbol_records := slice []
  symbol_format := .Regular
  defined_external_count := 1#usize
  string_table_off := 0#usize
  long_section_names := ()
  notes := ()
  directive_kinds := ()
  name_ids := ()
  markers := ()
  non_gnu := ()

/-- The definition of a section, counted from zero, whose leader doesn't follow it. Any copy will do. -/
def definition (n : Std.U32) : bald_coff_index.comdats.ComdatDefinition := ⟨n, .make 4#usize [0#u8, 0#u8, 0#u8, 0#u8], 0#u32, 2#u8, .Elsewhere⟩

def note : core.ops.function.FnMut Unit (Std.Usize × Std.Usize) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut _ _ := ok ((), ())

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

/-- Whether the section goes with the function that its suffix names: `.text$f`, then `.xdata$f`, then `.rdata$g`. -/
def follows := (get do
  let (r0, table, _) ← led note object (definition 0#u32) none ()
  let (r1, table, _) ← led note object (definition 1#u32) table ()
  let (r2, _, _) ← led note object (definition 2#u32) table ()
  ok [r0, r1, r2]).map fun rs => (rs.zip (object.sections : List (Slice Std.U8))).map fun (r, n) => match r with
    | .Ok c => (get (follows_suffix object n (some c))).getD false
    | .Err _ => false
def PeLedKey := follows
def PeLedTable := follows

end PeLedCases
