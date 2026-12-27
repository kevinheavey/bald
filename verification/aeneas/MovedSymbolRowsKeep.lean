import RowsThatStay
import MovedSymbolRows

/-! From the translated Rows.keep to the Follows premise for retained
non-TLS definitions. The Spans lookup is foreign to this extraction. -/
open Aeneas Aeneas.Std Result bald_elf_replace_symtab_rows
open RowsThatStay (Sym Text Ordinary Name keep_exact)
open ReplacedLink (Layout Placed Follows)
namespace MovedSymbolRows

variable {σ : Type} [Foreign σ] [Calls σ] {T S N β : Type}
  {thread : core.ops.function.Fn T Sym Bool} {place : core.ops.function.Fn S Std.U64 Std.U32}
  {number : core.ops.function.Fn N Std.U32 Std.U32}
  {r : Rows (σ := σ) T S N} {objects : List (Old Text)}

/-- The two inputs to keep built by rewrite. Equality of membership allows
Spans to coalesce ranges and the hash set to discard duplicate names. -/
structure Inputs (objects : List (Old Text)) (r : Rows (σ := σ) T S N) : Prop where
  lookup : ∀ a, bald_elf_replace_spans.Spans.contains r.old a = ok true ↔
    Covers (replaced false objects) a.val
  keys : ∀ n, n ∈ r.globals.keys ↔ n ∈ globals objects

/-- FILE and SECTION rows deliberately bypass the name check. -/
def NamedDefinition (s : Sym) : Prop :=
  Ordinary s ∧ s.info &&& 15#u8 ≠ 4#u8 ∧ s.info &&& 15#u8 ≠ 3#u8

/-- A covered global cannot survive a successful keep. The full link
may have localized it, so there is no assumption about the binding. -/
theorem excludes {s : Sym} {n : Text} {global : Bool} {k : Option Sym}
    (inputs : Inputs objects r) (row : NamedDefinition s) (named : Name thread place number r s n)
    (ran : Rows.keep thread place number r s global = ok (.Ok k))
    (hit : Covers (replaced false objects) s.value.val) (key : n ∈ globals objects) :
    k = none := by
  have exact_ := keep_exact (thread := thread) (place := place) (number := number) r s global _ ran k rfl
  exact exact_.1.mpr (.inl ⟨row.1,row.2.1,row.2.2,.inr
    ⟨.inl (.inl ((inputs.lookup _).mpr hit)),n,named,.inl ((inputs.keys n).mpr key)⟩⟩)

/-- Each read describes the symbol of the input row that actually
returned Some. The output can have a different section number. -/
def Retained (thread : core.ops.function.Fn T Sym Bool) (place : core.ops.function.Fn S Std.U64 Std.U32)
    (number : core.ops.function.Fn N Std.U32 Std.U32) (r : Rows (σ := σ) T S N)
    (old : Layout Text β) (p : Placed Text β) : Prop :=
  ∃ s global out, NamedDefinition s ∧ Rows.keep thread place number r s global = ok (.Ok (some out)) ∧
    ∀ n ∈ p.source.reads, Name thread place number r s n ∧ old.names n = s.value.val

theorem kept_follows {old new : Layout Text β} {kept : List (Placed Text β)}
    (inputs : Inputs objects r)
    (rows : ∀ p ∈ kept, Retained thread place number r old p)
    (changed : ∀ n, new.names n ≠ old.names n → Definition objects n (old.names n)) :
    Follows old new kept := by
  apply follows changed
  intro p mem n reads hit key
  obtain ⟨s,global,out,row,ran,read⟩ := rows p mem
  obtain ⟨named,value⟩ := read n reads
  rw [value] at hit
  exact Option.some_ne_none _ (excludes inputs row named ran hit key)

#print axioms excludes
#print axioms kept_follows
end MovedSymbolRows
