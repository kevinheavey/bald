import OutputContentTables

/-! Observations of the numbers that Bald stores in the words of the GOT. -/
open Aeneas Aeneas.Std Result bald_output_content_tables bald_output_content_tables.bald_got_key
namespace GotStoresCases

instance : Foreign Unit := by constructor <;> exact Unit
instance : Calls Unit := ⟨fun _ _ => fail .panic,fun _ _ _ _ => ok none,fun _ _ _ _ => ok none,fun _ _ _ _ => ok (.Ok none),fun _ => fail .panic,fun _ => fail .panic⟩

/-- Any value. -/
syntax "fill" : tactic
macro_rules | `(tactic| fill) => `(tactic| repeat' (first | exact () | exact none | exact false | exact [] | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact Slice.from [] (by simp) | exact alloc.vec.Vec.new _ | constructor!))

/-- A name with this definition. -/
def called (definition : bald_resolve_types.Definition) : bald_resolve_types.Global (σ := Unit) := {(by fill : bald_resolve_types.Global (σ := Unit)) with «def» := definition}

/-- Name 0 is the variable or function at 0x3010, and nothing defines name 1, which is optional. -/
def names : bald_resolve_types.Resolution (σ := Unit) := {(by fill : bald_resolve_types.Resolution (σ := Unit)) with
  globals := .from [called .LinkerDefined,called .WeakUndef] (by scalar_tac)
  values := .from [0x3010#u64,0#u64] (by scalar_tac)}

/-- Entries of a table with one sum: the address of name 0 and 8 more, and the same for the distance from the thread pointer. -/
def later : GotEntry := .AddrAt 7#u32 ⟨0#u32,0#u32⟩

/-- A file whose thread-local block goes from 0x3000 to 0x3040, where the thread pointer is. Name 0 has these flags. -/
def slots (flags : Std.U8) (filled : Option got.Filled) (shared : Bool) : got.Slots (σ := Unit) where
  table := {(by fill : bald_got_types.GotTable (σ := Unit)) with addends := some ⟨⟨[]⟩,⟨[(later,.Global 0#u32,8#i64)]⟩⟩}
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  resolution := names
  flags := .from [flags,0#u8] (by scalar_tac)
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  tags := none
  filled := filled
  module := ⟨shared,shared,0x3000#u64,0x3040#u64,0#u64⟩

/-- The numbers for the two words, or -1 for a word that stays as it is. -/
def shown (s : got.Slots (σ := Unit)) (entry : GotEntry) : Option (List Int) := match (s.stored entry).match with
  | .ok (.Ok r) => some (r.val.map fun x => x.elim (-1) fun x => x.val)
  | _ => none

def GotStoreSum : Option (List Int) := shown (slots 0#u8 none false) later
def GotStoreNamed : Option (List Int) := shown (slots 0#u8 (some ⟨.Sparse ⟨[0#u32]⟩,false⟩) false) (.Addr (.Global 0#u32))
def GotStoreMoves : Option (List Int) := shown (slots 4#u8 (some ⟨.Sparse ⟨[]⟩,true⟩) false) (.Addr (.Global 0#u32))
def GotStoreFound : Option (List Int) := shown (slots 1#u8 none true) (.TlsIndex (.Global 0#u32))
def GotStorePair : Option (List Int) := shown (slots 0#u8 none false) (.TlsIndex (.Global 0#u32))
def GotStoreMissing : Option (List Int) := shown (slots 0#u8 none false) (.TpOff (.Global 1#u32))
def GotStoreBlock : Option (List Int) := shown (slots 0#u8 none false) (.DtpOff (.Global 0#u32))
def GotStoreNegated : Option (List Int) := shown (slots 0#u8 none false) (.NegTpOff (.Global 0#u32))
def GotStoreLibrary : Option (List Int) := shown (slots 0#u8 none true) (.TpOff (.Global 0#u32))

/-- Whether the loader fills these entries, one after another, if it fills each address (`loads`). -/
def spanned (loads : Bool) (entries : List GotEntry) : Option (Option (Nat × Nat)) :=
  let asks : core.ops.function.Fn Unit GotTarget Bool := {FnMutInst := ⟨⟨fun _ _ => ok loads⟩,fun u _ => ok (loads,u)⟩, call := fun _ _ => ok loads}
  let rows : List (GotEntry × Std.U64) := entries.mapIdx fun i e => (e,⟨BitVec.ofNat 64 (8*i)⟩)
  if h : rows.length ≤ Std.Usize.max then
    let table := {(by fill : bald_got_types.GotTable (σ := Unit)) with entries := .from rows h, word := 8#u64}
    match (table.thread_offset_span asks ()).match with
    | .ok r => some (r.map fun (a,n) => (a.val,n.val))
    | _ => none
  else none

def GotSpanBound := spanned false [.TpOff (.Global 0#u32)]
def GotSpanKind := spanned true [.TpOff (.Global 0#u32),.Addr (.Global 0#u32)]

end GotStoresCases
