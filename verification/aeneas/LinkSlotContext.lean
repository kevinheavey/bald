import LinkSlotRefines
import LinkBatchSymbols

/-! Build a single resolution for every symbol index in an input. Repeated
queries use the same defining symbol and value, as in the size view.
An absolute definition at address zero is still a surviving definition.
The eager loop reads each global ID from the file map. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types
open LinkReference.Batch Relr.Extracted.Reader
namespace LinkReference.Slots
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

structure Base where
  context : FileSymbolContext
  file : ObjectFile
  wide : Bool

private def blank : Global := by
  repeat' first | exact default | exact ⟨0⟩ | constructor!

private def one {α : Type} (x : α) : Slice α := ⟨1,.cons x .nil,by scalar_tac⟩

private def sym (t : Destination) : Slots.bald_elf_abi.Sym :=
  let sectionId := if t.weak_undefined then 0#u16 else if t.address = 0#u64 then 65521#u16 else 1#u16
  ⟨1#u32,17#u8,0#u8,sectionId,t.address,t.size⟩

private def global (s : Symbols) (n : Std.U32) : Global :=
  let t := s.rows[n.val]?.join.getD Binding.nullTarget
  { blank with «def» := if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ }

def source (b : Base) (s : Symbols) : ObjectFile :=
  { b.file with first_global := s.firstGlobal, symbols := s.slice sym }

def context (b : Base) (s : Symbols) : FileSymbolContext :=
  { b.context with
    files := one (source b s)
    resolution := { b.context.resolution with
      gc_dead_globals := ⟨0,.nil,Nat.zero_le _⟩
      file_globals := ⟨one s.row⟩
      values := ⟨s.byGlobal (fun m => (s.rows[m.val]?.join.getD Binding.nullTarget).address)⟩
      globals := ⟨s.byGlobal (global s)⟩ } }

variable {s : Symbols} {n : Std.U32} {o : Option Destination}

/-- Unused rows may be unresolved. Even for these we must show the
native loop completes. A nonzero address never sets the import bit. -/
def targetAt (s : Symbols) (i : Nat) := s.rows[i]?.join.getD Binding.nullTarget

def expected (wide : Bool) (s : Symbols) (i : Nat) : SymbolValue × Std.U8 :=
  let t := targetAt s i
  let flag := if i < s.firstGlobal.val then 0#u8 else if t.address = 0#u64 then Symbols.flag t else 0#u8
  (t.address,wideFlag wide t.address flag)

theorem expected_hit (wide : Bool) {t : Destination} (hit : s.rows[n.val]? = some (some t))
    (weak : t.weak_undefined → t.address.val = 0) :
    expected wide s n.val = (t.address,wideFlag wide t.address
      (if n.val < s.firstGlobal.val then 0#u8 else Symbols.flag t)) := by
  cases h : t.weak_undefined with
  | false => simp [expected,targetAt,hit,Symbols.flag,h]
  | true =>
    have zero : t.address = 0#u64 := UScalar.eq_of_val_eq (weak h)
    simp [expected,targetAt,hit,zero]

private theorem definition (hit : s.rows[n.val]? = some o) :
    (global s n).def = if (o.getD Binding.nullTarget).weak_undefined then
      .WeakUndef else .Section ⟨0#u32,n⟩ := by
  simp [global,hit]

theorem live (b : Base) {id : Std.U32} (owner : s.owners.val[id.val]? = some n)
    (hit : s.rows[n.val]? = some o) :
    Live (context b s) id (global s n) (o.getD Binding.nullTarget).address := by
  refine ⟨?_,?_,?_,?_⟩
  · have clear : (context b s).resolution.gc_dead_globals.val = [] := rfl
    simp [swept,clear]
  · change (s.byGlobal (global s)).val[(index id).val]? = _
    simp [Symbols.byGlobal,index,owner]
  · change (s.byGlobal (fun m => (s.rows[m.val]?.join.getD Binding.nullTarget).address)).val[
      (index id).val]?.getD 0#u64 = _
    simp [Symbols.byGlobal,index,owner,hit]
  · rw [definition hit]
    split <;> simp

theorem owner_value (b : Base) {id : Std.U32} (owner : s.owners.val[id.val]? = some n)
    (hit : s.rows[n.val]? = some o) :
    ∃ g, Live (context b s) id g (o.getD Binding.nullTarget).address ∧
      g.def = if (o.getD Binding.nullTarget).weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ :=
  ⟨global s n,live b owner hit,definition hit⟩

private theorem source_at (b : Base) (hit : s.rows[n.val]? = some o) :
    (source b s).symbols.val[(index n).val]? = some (sym (o.getD Binding.nullTarget)) := by
  simp [source,index,Symbols.slice,hit]

private theorem normal (b : Base) (hit : s.rows[n.val]? = some o)
    {m : Std.U32} (chosen : s.rows[m.val]? = some o) :
    let t := o.getD Binding.nullTarget
    Static (context b s) (source b s) 0#usize (index n) (global s m).def t.address
      (if t.address = 0#u64 then Symbols.flag t else 0#u8) := by
  intro t
  have read : (source b s).symbols.val[(index n).val]? = some (sym t) := source_at b hit
  have winner : (source b s).symbols.val[(index m).val]? = some (sym t) :=
    source_at b chosen
  rw [definition chosen]
  change Static _ _ _ _ (if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,m⟩) _ _
  by_cases zero : t.address = 0#u64
  · rw [ite_eq_left zero,zero,Symbols.flag]
    split
    · rename_i undef
      exact .weak (noSection read (.inl (by simp [sym,undef])))
    · rename_i defined
      refine .winner (o := source b s) ?_ (noSection winner (.inr (by simp [sym,zero,defined])))
      change [source b s][(UScalar.cast .Usize 0#u32).val]? = _
      have z : (UScalar.cast .Usize 0#u32).val = 0 := by scalar_tac
      rw [z]; rfl
  · rw [ite_eq_right zero]
    exact .placed zero

theorem file_row (b : Base) (s : Symbols) :
    (context b s).resolution.file_globals.val[(0#usize).val]? = some s.row := by
  change [s.row][(0#usize).val]? = _
  have z : (0#usize).val = 0 := by scalar_tac
  rw [z]; rfl

theorem assigned (b : Base) (hit : s.rows[n.val]? = some o) (gl : s.firstGlobal.val ≤ n.val) :
    ∃ a, (source b s).symbols.val[(index n).val]? = some a ∧ a.st_info &&& 15#u8 ≠ 3#u8 ∧
      global_slot b.wide false (context b s) (0#usize,source b s) (index n) (s.redirect n)
        (a.st_info &&& 15#u8,false) = ok (expected b.wide s n.val) := by
  refine ⟨_,source_at b hit,by change 17#u8 &&& 15#u8 ≠ 3#u8; decide,?_⟩
  have ty : (sym (o.getD Binding.nullTarget)).st_info &&& 15#u8 ≠ 6#u8 := by
    change 17#u8 &&& 15#u8 ≠ 6#u8
    decide
  obtain ⟨m,owner,chosen⟩ := s.preserves hit gl
  simpa [expected,targetAt,hit,Nat.not_lt_of_ge gl] using
    assign b.wide (f := 0#usize) (live b owner chosen) ty (normal b hit chosen)

end LinkReference.Slots
