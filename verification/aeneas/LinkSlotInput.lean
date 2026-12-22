import LinkSlotRows
import LinkSlotVisitor

/-! Feed the arrays returned by both eager loops to the fresh
writer at the original ELF symbol number. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types
open LinkReference.Batch LinkReference.Dispatch.Values
namespace LinkReference.Slots
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

/-- Prefetching is a read-only performance hint. -/
def populate (b : Base) (s : Symbols) : Result (Slice SymbolValue × Slice (Option Std.U8)) := do
  let (values,bytes) ← localsFor b.wide s
  assign_globals b.wide false (BuiltinFn _ _) (context b s) (0#usize,source b s)
    s.firstGlobal values bytes (fun _ => ok ())

variable {s : Symbols} {t : Destination} {n : Std.U32}

/-- Every byte must be initialized, including rows with no active use. -/
theorem complete (b : Base) (valid : Shape s) :
    ∃ vs fs, populate b s = ok (vs,fs) ∧
      vs.val.length = s.rows.length ∧ fs.val.length = s.rows.length ∧
      ∀ i, i < s.rows.length →
        vs.val[i]? = some (expected b.wide s i).1 ∧ fs.val[i]? = some (some (expected b.wide s i).2) := by
  obtain ⟨vs,fs,run,values,bytes⟩ := fill (normalized b valid)
    (by rw [source_length]; exact valid.boundary)
    (addresses s) (flags b.wide s) (by simp) (by simp)
  rw [populate,seeded b.wide valid,bind_ok]
  exact ⟨vs,fs,run,initialized values bytes⟩

/-- Model exposing the initialized flag slice. The diagnostic sentinel
and empty arrays cannot be reached on the inputs covered by complete. -/
def expose (result : Result (Slice SymbolValue × Slice (Option Std.U8))) (first : Bool)
    (file : bald_output_apply_merge.bald_input_types.ObjectFile) : Table :=
  match result.match with
  | .ok (vs,fs) => ⟨first,file,vs,
      .from (fs.val.map fun flag => flag.getD symbol_flags.DEFERRED) (by simp)⟩
  | _ => ⟨first,file,.new _,.new _⟩

def table (b : Base) (s : Symbols) := expose (populate b s)

theorem filled (b : Base) (first : Bool) (file : bald_output_apply_merge.bald_input_types.ObjectFile)
    (valid : Shape s) (hit : s.rows[n.val]? = some (some t))
    (weak : t.weak_undefined → t.address.val = 0) :
    let result := table b s first file
    result.values.val[n.val]? = some t.address ∧
      result.flags.val[n.val]? = some (wideFlag b.wide t.address
        (if n.val < s.firstGlobal.val then 0#u8 else Symbols.flag t)) := by
  obtain ⟨vs,fs,run,_,_,all⟩ := complete b valid
  obtain ⟨v,f⟩ := all n.val (List.getElem?_eq_some_iff.mp hit).choose
  rw [expected_hit b.wide hit weak] at v f
  simp [table,expose,run,v,f]

def input (b : Base) (first : Bool) (file : bald_output_apply_merge.bald_input_types.ObjectFile)
    (valid : Shape s) (hit : s.rows[n.val]? = some (some t)) (weak : t.weak_undefined → t.address.val = 0) :
    Input n t.address := by
  obtain ⟨v,f⟩ := filled b first file valid hit weak
  refine ⟨table b s first file,v,_,f,?_⟩
  unfold wideFlag Symbols.flag
  split_ifs <;> decide

theorem fetched (b : Base) (first : Bool) (file : bald_output_apply_merge.bald_input_types.ObjectFile)
    (valid : Shape s) (hit : s.rows[n.val]? = some (some t)) (weak : t.weak_undefined → t.address.val = 0) :
    fetch (table b s first file) n = ok (some t.address) :=
  fetch_eq (input b first file valid hit weak)

end LinkReference.Slots
