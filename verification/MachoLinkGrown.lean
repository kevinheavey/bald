import MachoLinkFrameReads

/-! What the Lean linker leaves as it was when it gives the unwind records of an object relocations (`ObjectFile.explicit`): all but the records
themselves. New symbols come after the old ones. -/
namespace MachoLink
open CoreLink

/-- The symbols of `x` come first in `y`. -/
def Frames.State.Before (x y : State) : Prop := ∀ (i : Nat) s, x.symbols[i]? = some s → y.symbols[i]? = some s

namespace Frames
theorem State.Before.refl (x : State) : x.Before x := fun _ _ h => h
theorem State.Before.trans {x y z : State} (a : x.Before y) (b : y.Before z) : x.Before z := fun i s h => b i s (a i s h)

theorem State.name_before {x : State} {k a : Nat} : x.Before (x.name k a).1 := fun i s h => by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  simp only [State.name]
  rw [Array.getElem?_push_lt lt,← h,Array.getElem?_eq_getElem lt]

theorem State.find_before {x : State} {f : ObjectFile} {a : Int} {r : State × Nat} (run : x.find f a = .ok r) : x.Before r.1 := by
  unfold State.find at run
  split at run
  · cases run; exact State.name_before
  · cases run

theorem State.point_before {x : State} {f : ObjectFile} {k : Nat} {fixups} {p e : Nat} {r : State × Nat} (run : x.point f k fixups p e = .ok r) : x.Before r.1 := by
  unfold State.point at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨y,found,run⟩ := bind_ok.mp run
  cases run
  exact (State.find_before found).trans (State.name_before (x := y.1))

theorem State.common_before {x y : State} {f : ObjectFile} {k p next : Nat} (run : x.common f k p next = .ok y) : x.Before y := by
  unfold State.common at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  have done_ : ∀ (person : Option Nat) (c : Runtime.Frames.Common), (pure { (x.name k ((f.sections[k]!).address+p)).1 with
      commons := (x.name k ((f.sections[k]!).address+p)).1.commons.insert p ⟨(x.name k ((f.sections[k]!).address+p)).2,person,c⟩ } : Result State) = .ok y → x.Before y := by
    intro _ _ run; cases run; exact State.name_before (x := x)
  simp only at run
  split at run
  · exact done_ _ _ run
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · exact done_ _ _ run
    · cases run
  · cases run

theorem State.frame_before {x y : State} {f : ObjectFile} {k : Nat} {fixups} {p next : Nat} (run : x.frame f k fixups p next = .ok y) : x.Before y := by
  unfold State.frame at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  simp only at run
  split at run
  case h_2 => cases run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨z,first,run⟩ := bind_ok.mp run
  have start : x.Before z.1 := fun i s h => State.point_before first i s (State.name_before (x := x) i s h)
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      split at run
      · obtain ⟨u,second,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases run
        exact start.trans (State.point_before second)
      · obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases run; exact start
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases run; exact start
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; exact start

theorem Records.before {f : ObjectFile} {k : Nat} {fixups} {p : Nat} {x y : State} {ps : List (Nat × Nat)} (r : Records f k fixups p x ps y) : x.Before y := by
  induction r with
  | done => exact .refl _
  | stop => exact .refl _
  | skip _ _ ih => exact ih
  | next _ _ _ _ one _ ih =>
    refine .trans ?_ ih
    unfold State.one at one
    obtain ⟨_,_,one⟩ := bind_ok.mp one
    obtain ⟨_,_,one⟩ := bind_ok.mp one
    split at one
    · exact State.common_before one
    · exact State.frame_before one

/-- Only the contents and relocations of the section change. -/
theorem section_same {f : ObjectFile} {k : Nat} {x y : State} {s : Section} (run : section_ f k x = .ok (y,s)) :
    x.Before y ∧ s = { f.sections[k]! with data := s.data, fixups := s.fixups } := by
  obtain ⟨_,records⟩ := section_ok run
  refine ⟨fun i s h => records.before i s h,?_⟩
  unfold section_ at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  cases run; rfl
end Frames

/-- **File `g`, as it was read, and the same file `f` with relocations for its unwind records.** -/
structure ObjectFile.Grown (g f : ObjectFile) : Prop where
  arch : f.arch = g.arch
  count : f.sections.size = g.sections.size
  sections : ∀ (k : Nat) (p q : Section), g.sections[k]? = some p → f.sections[k]? = some q → q = { p with data := q.data, fixups := q.fixups } ∧ (Read.isFrames p = false → q = p)
  symbols : ∀ (i : Nat) (s : Symbol), g.symbols[i]? = some s → f.symbols[i]? = some s

theorem ObjectFile.explicit_grown {g f : ObjectFile} (run : g.explicit = .ok f) : g.Grown f := by
  unfold ObjectFile.explicit at run
  have run := Pieces.label_ok.mp run
  obtain ⟨z,loop,run⟩ := bind_ok.mp run
  cases run
  -- What holds after section `n`.
  have kept := Pieces.range_loop (I := fun _ (s : Frames.State × Array Section) => s.2.size = g.sections.size ∧
      (∀ (k : Nat) (p q : Section), g.sections[k]? = some p → s.2[k]? = some q → q = { p with data := q.data, fixups := q.fixups } ∧ (Read.isFrames p = false → q = p)) ∧
      ∀ (i : Nat) (y : Symbol), g.symbols[i]? = some y → s.1.symbols[i]? = some y) (fun n lt b r now one => by
    obtain ⟨size,same,symbols⟩ := now
    simp only at one
    split at one
    · next frames =>
      obtain ⟨⟨y,s⟩,ran,one⟩ := bind_ok.mp one
      cases one
      obtain ⟨before,is⟩ := Frames.section_same (Pieces.label_ok.mp ran)
      refine ⟨_,rfl,by simpa using size,fun k p q hp hq => ?_,fun i y h => before i y (symbols i y h)⟩
      simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hq
      split at hq
      · next e =>
        subst e
        split at hq
        · cases hq
          have own : g.sections[n]! = p := by rw [getElem!_def,hp]
          rw [own] at is frames
          exact ⟨is,fun no => by rw [no] at frames; cases frames⟩
        · cases hq
      · exact same k p q hp hq
    · cases one; exact ⟨_,rfl,size,same,symbols⟩) ⟨rfl,fun _ p q hp hq => by rw [hp] at hq; cases hq; exact ⟨rfl,fun _ => rfl⟩,fun _ _ h => h⟩ loop
  exact ⟨rfl,kept.1,kept.2.1,kept.2.2⟩

#print axioms ObjectFile.explicit_grown
end MachoLink
