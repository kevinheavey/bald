import ShardWinner

/-! What kinds of definition a walk over the objects can leave. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_input_types (ObjectFile InputSymbolId)
open bald_resolve_types (Global)
variable {σ : Type} [Foreign σ] {T R : Type}

/-- Nothing, a definition in a section of one of these symbols' files, or a COMMON symbol. The rank says which. -/
inductive Kind (os : List (Visit σ)) : Choice → Prop
  | nothing : Kind os start
  | placed {o rank} : o ∈ os → o.live = true → rank = 1 ∨ rank = 3 → Kind os ⟨rank,.Section o.source⟩
  | common {size align} : Kind os ⟨2,.Common size align⟩

private theorem Kind.more {os : List (Visit σ)} {c : Choice} (o : Visit σ) (k : Kind os c) : Kind (os ++ [o]) c := by
  cases k with
  | nothing => exact .nothing
  | placed m live r => exact .placed (List.mem_append_left _ m) live r
  | common => exact .common

theorem steps_kind {files : Slice (ObjectFile (σ := σ))} {os : List (Visit σ)} {c : Choice} {many clash : Bool}
    (steps : Steps files many os c clash) : Kind os c := by
  induction steps with
  | nil => exact .nothing
  | @snoc os o c next hit clash _ step ih =>
    have ih := ih.more o
    cases step with
    | keep => exact ih
    | tentative =>
      unfold allot
      cases ih with
      | nothing => exact .common
      | common => exact .common
      | placed m live r =>
        rcases r with rfl | rfl
        · exact .common
        · exact .placed m live (.inr rfl)
    | @definition source earlier present plain live file sym asked =>
      have same : source = o.source := by
        have e1 : source.file = o.source.file := UScalar.eq_of_val_eq file
        have e2 : source.sym = o.source.sym := UScalar.eq_of_val_eq sym
        cases source; cases hs : o.source; simp_all
      subst same
      have new (rank : Nat) (r : rank = 1 ∨ rank = 3) : Kind (os ++ [o]) ⟨rank,.Section o.source⟩ :=
        .placed (by simp) (by simp [Visit.live,present,live]) r
      generalize (o.sym.st_info.val / 16 == 2) = weak
      cases ih with
      | nothing => cases weak <;> first | exact new 3 (.inr rfl) | exact new 1 (.inl rfl)
      | common => cases weak <;> first | exact new 3 (.inr rfl) | exact .common
      | placed m alive r =>
        rcases r with rfl | rfl
        · cases weak <;> cases earlier <;>
            first | exact new 3 (.inr rfl) | exact new 1 (.inl rfl) | exact .placed m alive (.inl rfl)
        · cases weak <;> cases many <;> cases earlier <;> first | exact .placed m alive (.inr rfl) | exact new 3 (.inr rfl)

/-- **The inputs define no name as the linker does.** After the walk over a shard, a global is undefined, COMMON or
defined by one of the symbols with its name. -/
theorem walk_kinds {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {on : Contents}
    {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop} {Does : Place → Global (σ := σ) → Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) {inputs : Inputs (σ := σ)} (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) {n : Nat}
    {g : Global (σ := σ)} (has : shows out.1 n = some g) :
    ∃ c, Holds g c ∧ Kind (symbolsOf inputs on (places on inputs.files.val.length) n) c := by
  obtain ⟨_,good,_⟩ := walk_exact laws steady plain few inv empty ran
  rcases good n with ⟨_,none_,_⟩ | ⟨g',c,_,some_,holds,steps,_⟩
  · rw [has] at none_; cases none_
  · obtain rfl := Option.some.inj (has.symm.trans some_)
    exact ⟨c,holds,steps_kind steps⟩

/-- So no such global is one of the linker's own. -/
theorem walk_own {os : List (Visit σ)} {g : Global (σ := σ)} {c : Choice} (holds : Holds g c) (kind : Kind os c) :
    g.def ≠ .LinkerDefined ∧ g.def ≠ .DeferredUndef ∧ (g.def = .WeakUndef ↔ g.rank = 0#u8) := by
  have zero := holds.empty
  have is := holds.1
  rw [is,zero]
  cases kind with
  | nothing => simp [start]
  | placed _ _ r => rcases r with rfl | rfl <;> simp
  | common => simp

#print axioms walk_kinds
#print axioms walk_own
end bald_resolve_walk
