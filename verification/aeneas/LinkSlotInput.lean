import LinkSlotContext

/-! Assign each global slot once. Local addresses are still supplied by
the reference layout. The fresh path reads both arrays at the original
symbol number, including when a single winner is used for different
widths or for both address and size relocations. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types
open LinkReference.Batch LinkReference.Dispatch.Values
namespace LinkReference.Slots
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

private def blocked : SymbolValue × Std.U8 := (0#u64,symbol_flags.DEFERRED)

private def assignOne (c : FileSymbolContext) (o : ObjectFile) (s : Symbols) (n : Std.U32) : SymbolValue × Std.U8 :=
  if n.val < s.firstGlobal.val then
    match s.rows[n.val]? with
    | some (some t) => (t.address, Symbols.flag t)
    | _ => blocked
  else
    match (lookup c o n).match with
    | .ok pair => pair
    | _ => blocked

def values (b : Base) (s : Symbols) : List (SymbolValue × Std.U8) :=
  s.ids.map (assignOne (context b s) (source b s) s)

variable {s : Symbols} {t : Destination} {n : Std.U32}

theorem filled (b : Base) (hit : s.rows[n.val]? = some (some t))
    (weak : t.weak_undefined → t.address.val = 0) :
    (values b s)[n.val]? = some (t.address,Symbols.flag t) := by
  simp only [values,List.getElem?_map,Symbols.idAt hit,Option.map_some,assignOne]
  split
  · rw [hit]
  · rename_i gl
    simp [assigned b hit (Nat.le_of_not_lt gl) weak]

def table (b : Base) (s : Symbols) (first : Bool)
    (file : bald_output_apply_merge.bald_input_types.ObjectFile) : Table :=
  let slots := values b s
  ⟨first,file,
    .from (slots.map Prod.fst) (by simpa [slots,values,Symbols.ids] using s.fits),
    .from (slots.map Prod.snd) (by simpa [slots,values,Symbols.ids] using s.fits)⟩

def input (b : Base) (first : Bool) (file : bald_output_apply_merge.bald_input_types.ObjectFile)
    (hit : s.rows[n.val]? = some (some t)) (weak : t.weak_undefined → t.address.val = 0) :
    Input n t.address := by
  refine ⟨table b s first file,?_,Symbols.flag t,?_,?_⟩
  · simp [table,filled b hit weak]
  · simp [table,filled b hit weak]
  cases isWeak : t.weak_undefined <;> simp only [Symbols.flag,isWeak] <;> decide

theorem fetched (b : Base) (first : Bool) (file : bald_output_apply_merge.bald_input_types.ObjectFile)
    (hit : s.rows[n.val]? = some (some t)) (weak : t.weak_undefined → t.address.val = 0) :
    fetch (table b s first file) n = ok (some t.address) :=
  fetch_eq (input b first file hit weak)

end LinkReference.Slots
