import LinkSlotInspect

/-! Totality of an ordinary static global slot, including rows that
have no relocation. Only the merge and deferred bits matter for the
subsequent address fetch. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 4700000

inductive StaticDefinition (c : FileSymbolContext) : Definition → Prop
  | weak : StaticDefinition c .WeakUndef
  | linker : StaticDefinition c .LinkerDefined
  | common (size align) : StaticDefinition c (.Common size align)
  | defined {d : InputSymbolId} {obj : ObjectFile} :
      c.files.val[(index d.file).val]? = some obj →
      Inspect c obj (index d.file) (index d.sym) → StaticDefinition c (.Section d)

variable {c : FileSymbolContext} {obj : ObjectFile} {f i : Std.Usize}
    {d : Definition} {v : Std.U64} {id : GlobalId} {g : Global}

theorem StaticDefinition.resolved (h : StaticDefinition c d) : d ≠ .DeferredUndef := by
  cases h <;> simp

theorem StaticDefinition.flags (h : StaticDefinition c d) (use : Inspect c obj f i) (v : Std.U64) :
    ∃ base, Static c obj f i d v base := by
  by_cases zero : v = 0#u64
  · subst v
    cases h with
    | weak =>
      obtain ⟨_,read⟩ := use.weak
      exact ⟨_,.weakZero read⟩
    | common => exact ⟨_,.common _ _⟩
    | linker => exact ⟨_,.linker⟩
    | defined hit slot =>
      obtain ⟨_,read⟩ := slot.winner hit f obj i
      exact ⟨_,.placedZero read⟩
  · exact ⟨_,.placed zero⟩

def DirectFlag (flag : Std.U8) := flag.val &&& 8 = 0 ∧ flag.val &&& 1 = 0

theorem Static.direct {base} (h : Static c obj f i d v base) (wide : Bool) :
    DirectFlag (wideFlag wide v base) := by
  cases h <;> unfold DirectFlag wideFlag <;> split_ifs <;> decide

theorem static_slot {ty : Std.U8} (wide : Bool) (live : Live c id g v) (ordinary : ty ≠ 6#u8)
    (input : Inspect c obj f i) (valid : StaticDefinition c g.def) :
    ∃ flag, global_slot wide false c (f,obj) i id (ty,false) = ok (v,flag) ∧ DirectFlag flag := by
  obtain ⟨_,normal⟩ := valid.flags input v
  exact ⟨_,assign wide live ordinary normal,normal.direct wide⟩

end LinkReference.Slots
