import LinkTlsLower

/-! What the thread-local accesses of a section looked like before they were rewritten, seen from the result. A linker that rewrites the same accesses can then scan the original section. -/
namespace LinkReference.TlsLower

/-- The rows after the rewriting, in their order. -/
def rewritten (gap : Option Nat) (v : View) : List Row → List Row
  | x::y::rest => match pair gap v x y with
    | some c => c.rows ++ rewritten gap v rest
    | none => ((single gap v x).map Change.rows).getD [x] ++ rewritten gap v (y::rest)
  | [x] => ((single gap v x).map Change.rows).getD [x]
  | [] => []

/-- Each row of the list is one that `good` allows, an access that is rewritten alone, or one that is rewritten with the call in the next row. -/
inductive Handled (gap : Option Nat) (v : View) (good : Nat → Prop) : List Row → Prop
  | nil : Handled gap v good []
  | plain {x rest} : good x.record.code → Handled gap v good rest → Handled gap v good (x::rest)
  | alone {x rest c} : single gap v x = some c → Handled gap v good rest → Handled gap v good (x::rest)
  | pair {x y rest c} : TlsLower.pair gap v x y = some c → Handled gap v good rest → Handled gap v good (x::y::rest)

/-- **If all types are good after the rewriting, each original row is good or was rewritten.** -/
theorem handled {gap : Option Nat} {v : View} {good : Nat → Prop} : ∀ {rs : List Row}, (∀ r ∈ rewritten gap v rs, good r.record.code) → Handled gap v good rs
  | x::y::rest,all => by
    unfold rewritten at all
    cases p : TlsLower.pair gap v x y with
    | some c =>
      rw [p] at all
      exact .pair p (handled fun r m => all r (List.mem_append_right _ m))
    | none =>
      rw [p] at all
      have rest_ := handled (rs := y::rest) fun r m => all r (List.mem_append_right _ m)
      cases s : single gap v x with
      | some c => exact .alone s rest_
      | none => exact .plain (all x (List.mem_append_left _ (by simp [s]))) rest_
  | [x],all => by
    cases s : single gap v x with
    | some c => exact .alone s .nil
    | none => exact .plain (all x (by simp [rewritten,s])) .nil
  | [],_ => .nil

private theorem single_rows {gap : Option Nat} {v : View} {x : Row} {c : Change} (h : single gap v x = some c) : c.rows.map Row.pos = [x.pos] := by
  unfold single at h
  dsimp only at h
  split at h
  all_goals
    simp only [guard,bind,Option.bind,pure,failure,Functor.map] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
  all_goals
    simp only [Option.map_eq_some_iff,Option.some.injEq] at h
  all_goals first
    | (obtain rfl := h; rfl)
    | (obtain ⟨f,_,rfl⟩ := h; repeat' split)
  all_goals rfl

/-- A row keeps its place in the table. -/
theorem rewritten_places (gap : Option Nat) (v : View) : ∀ rs : List Row, (rewritten gap v rs).map Row.pos = rs.map Row.pos
  | x::y::rest => by
    have one : (((single gap v x).map Change.rows).getD [x]).map Row.pos = [x.pos] := by
      cases s : single gap v x with
      | none => rfl
      | some c => exact single_rows s
    unfold rewritten
    split
    · rename_i c p
      have two : c.rows.map Row.pos = [x.pos,y.pos] := by
        unfold TlsLower.pair at p
        simp only [bind,Option.bind_eq_some_iff,pure] at p
        obtain ⟨_,_,p⟩ := p
        split at p
        all_goals
          simp only [Option.bind_eq_some_iff,Option.some.injEq] at p
          obtain ⟨_,_,_,_,rfl⟩ := p
          dsimp only
          split <;> rfl
      rw [List.map_append,two,rewritten_places gap v rest]; rfl
    · rw [List.map_append,one,rewritten_places gap v (y::rest)]; rfl
  | [x] => by
    unfold rewritten
    cases s : single gap v x with
    | none => rfl
    | some c => exact single_rows s
  | [] => rfl

#print axioms handled
#print axioms rewritten_places
end LinkReference.TlsLower
