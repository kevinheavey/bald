import SymbolClassLoop

/-! A pattern as the Lean linker has it, and what backtracking over its stars has to keep. -/
open Aeneas Aeneas.Std
open LinkReference.Dynamic (VersionPattern)
open LinkReference.Dynamic.VersionPattern (atoms member Member group never)
open Relr.Dynamic.Script.Glob (Atom Language)
open SymbolClass SymbolClassStep SymbolClassLoop
namespace SymbolGlob

/-! ## The atoms of a text -/

theorem group_shape {neg : Bool} : ∀ {fuel : Nat} {first known : Bool} {set : List (Char × Char)} {cs : List Char} {a : Atom} {tail : List Char},
    group neg fuel first set known cs = some (a,tail) → a ≠ .star ∧ tail.length ≤ cs.length
  | 0, _, _, _, _, _, _, h => by simp [group] at h
  | k+1, first, known, set, [], a, tail, h => by
    unfold group at h
    split at h
    · simp at h
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [never]
  | k+1, first, known, set, x::cs, a, tail, h => by
    by_cases close : x = ']' ∧ first = false
    · obtain ⟨rfl,rfl⟩ := close
      rw [group_close] at h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      cases known <;> cases neg <;> simp [never]
    rw [group_step (by by_cases h : x = ']' <;> simp_all)] at h
    have less := member_shorter (x::cs)
    revert h less
    cases member (x::cs) with
    | range low high rest => intro h less; have := group_shape h; simp only [left] at less; exact ⟨this.1,by omega⟩
    | several more rest => intro h less; have := group_shape h; simp only [left] at less; exact ⟨this.1,by omega⟩
    | unknown rest =>
      intro h less
      cases rest with
      | none =>
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [never]
      | some rest => have := group_shape h; simp only [left] at less; exact ⟨this.1,by omega⟩
    | cut low =>
      intro h less
      dsimp only at h
      split at h
      · simp at h
      · simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [never]

/-- What the Lean linker reads after the bracket of a class. -/
def classOf (cs : List Char) : Option (Atom × List Char) :=
  group (cs.head? == some '!' || cs.head? == some '^') (cs.length+1) true [] true (if cs.head? == some '!' || cs.head? == some '^' then cs.tail else cs)

theorem classOf_shape {cs tail : List Char} {a : Atom} (h : classOf cs = some (a,tail)) : a ≠ .star ∧ tail.length ≤ cs.length := by
  have := group_shape h
  refine ⟨this.1,this.2.trans ?_⟩
  split <;> simp

theorem atoms_class (k : Nat) (cs : List Char) : atoms false (k+1) ('['::cs) = match classOf cs with
    | some (a,tail) => (a :: ·) <$> atoms false k tail
    | none => (.literal '[' :: ·) <$> atoms false k cs := by
  rw [atoms]
  show (match classOf cs with | some (a,tail) => _ | none => _ : Except String (List Atom)) = _
  cases classOf cs <;> rfl

theorem atoms_escape (k : Nat) (c : Char) (cs : List Char) : atoms false (k+1) ('\\'::c::cs) = (.literal c :: ·) <$> atoms false k cs := by
  rw [atoms]; rfl

theorem atoms_end (k : Nat) : atoms false (k+1) ['\\'] = .ok [never] := by rw [atoms]; rfl

theorem atoms_plain (k : Nat) {c : Char} (cs : List Char) (h : c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '[' ∧ c ≠ '\\') :
    atoms false (k+1) (c::cs) = (.literal c :: ·) <$> atoms false k cs := by
  conv_lhs => unfold atoms
  split <;> simp_all

/-- The atoms of a text do not depend on the bound, and there is no error. -/
theorem atoms_stable : ∀ (k k' : Nat) (cs : List Char), cs.length ≤ k → cs.length ≤ k' → ∃ l, atoms false k cs = .ok l ∧ atoms false k' cs = .ok l := by
  intro k
  induction k with
  | zero =>
    intro k' cs h _
    obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp [atoms]; rfl,by cases k' <;> (simp [atoms]; rfl)⟩
  | succ k ih =>
    intro k' cs h h'
    rcases cs with _ | ⟨c,cs⟩
    · exact ⟨[],by simp [atoms]; rfl,by cases k' <;> (simp [atoms]; rfl)⟩
    obtain ⟨k',rfl⟩ : ∃ n, k' = n+1 := ⟨k'-1,by simp at h'; omega⟩
    simp only [List.length_cons,Nat.add_le_add_iff_right] at h h'
    by_cases star : c = '*'
    · subst star
      obtain ⟨l,one,two⟩ := ih k' cs h h'
      exact ⟨.star::l,by rw [atoms,one]; rfl,by rw [atoms,two]; rfl⟩
    by_cases one : c = '?'
    · subst one
      obtain ⟨l,one,two⟩ := ih k' cs h h'
      exact ⟨.one::l,by rw [atoms,one]; rfl,by rw [atoms,two]; rfl⟩
    by_cases open_ : c = '['
    · subst open_
      simp only [atoms_class]
      cases of : classOf cs with
      | none =>
        obtain ⟨l,one,two⟩ := ih k' cs h h'
        exact ⟨.literal '['::l,by rw [one]; rfl,by rw [two]; rfl⟩
      | some p =>
        obtain ⟨a,tail⟩ := p
        have short := (classOf_shape of).2
        obtain ⟨l,one,two⟩ := ih k' tail (by omega) (by omega)
        exact ⟨a::l,by dsimp only; rw [one]; rfl,by dsimp only; rw [two]; rfl⟩
    by_cases slash : c = '\\'
    · subst slash
      rcases cs with _ | ⟨d,cs⟩
      · exact ⟨[never],atoms_end k,atoms_end k'⟩
      · simp only [List.length_cons] at h h'
        obtain ⟨l,one,two⟩ := ih k' cs (by omega) (by omega)
        exact ⟨.literal d::l,by rw [atoms_escape,one]; rfl,by rw [atoms_escape,two]; rfl⟩
    obtain ⟨l,one_,two⟩ := ih k' cs h h'
    exact ⟨.literal c::l,by rw [atoms_plain k cs ⟨star,one,open_,slash⟩,one_]; rfl,by rw [atoms_plain k' cs ⟨star,one,open_,slash⟩,two]; rfl⟩

/-- The atoms of a text. -/
def text (cs : List Char) : List Atom := match atoms false cs.length cs with
  | .ok l => l
  | .error _ => []

theorem atoms_text {k : Nat} {cs : List Char} (h : cs.length ≤ k) : atoms false k cs = .ok (text cs) := by
  obtain ⟨l,one,two⟩ := atoms_stable k cs.length cs h (Nat.le_refl _)
  rw [one,text,two]

/-- A step of `atoms` is a step of `text`. -/
theorem text_step {cs rest : List Char} {k : Nat} {a : Atom} (h : atoms false (k+1) cs = (a :: ·) <$> atoms false k rest) (fits : cs.length ≤ k+1)
    (fits' : rest.length ≤ k) : text cs = a :: text rest := by
  rw [atoms_text fits,atoms_text fits'] at h
  exact Except.ok.inj h

theorem text_nil : text [] = [] := by unfold text; simp [atoms]; rfl
theorem text_star (cs : List Char) : text ('*'::cs) = .star :: text cs :=
  text_step (k := cs.length) (by rw [atoms]; rfl) (by simp) (Nat.le_refl _)
theorem text_one (cs : List Char) : text ('?'::cs) = .one :: text cs :=
  text_step (k := cs.length) (by rw [atoms]; rfl) (by simp) (Nat.le_refl _)
theorem text_class (cs : List Char) : text ('['::cs) = match classOf cs with
    | some (a,tail) => a :: text tail
    | none => .literal '[' :: text cs := by
  have := atoms_class cs.length cs
  cases of : classOf cs with
  | none => rw [of] at this; exact text_step this (by simp) (Nat.le_refl _)
  | some p => rw [of] at this; exact text_step this (by simp) (classOf_shape of).2
theorem text_end : text ['\\'] = [never] := by unfold text; rw [show ['\\'].length = 0+1 from rfl,atoms_end]
theorem text_escape (c : Char) (cs : List Char) : text ('\\'::c::cs) = .literal c :: text cs :=
  text_step (atoms_escape (cs.length+1) c cs) (by simp) (by simp)
theorem text_plain {c : Char} (cs : List Char) (h : c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '[' ∧ c ≠ '\\') : text (c::cs) = .literal c :: text cs :=
  text_step (atoms_plain cs.length cs h) (by simp) (Nat.le_refl _)

/-! ## The language of the atoms -/

theorem language_eat {a : Atom} {l : List Atom} {xs : List Char} (h : a ≠ .star) : Language (a::l) xs ↔ ∃ c cs, xs = c::cs ∧ a.accepts c = true ∧ Language l cs := by
  rw [Language,ite_eq_right h]

theorem language_cons {a : Atom} {l : List Atom} {x : Char} {xs : List Char} (h : a ≠ .star) : Language (a::l) (x::xs) ↔ a.accepts x = true ∧ Language l xs := by
  rw [language_eat h]
  exact ⟨fun ⟨_,_,eq,rest⟩ => by obtain ⟨rfl,rfl⟩ := List.cons.inj eq; exact rest,fun rest => ⟨x,xs,rfl,rest⟩⟩

theorem language_star {l : List Atom} {xs : List Char} : Language (.star::l) xs ↔ ∃ k, k ≤ xs.length ∧ Language l (xs.drop k) := by
  rw [Language,ite_eq_left rfl]
  constructor
  · rintro ⟨pre,rest,rfl,h⟩
    exact ⟨pre.length,by simp,by simpa using h⟩
  · rintro ⟨k,_,h⟩
    exact ⟨xs.take k,xs.drop k,(List.take_append_drop k xs).symm,h⟩

/-- Atoms without a star use up one character each. -/
theorem language_seg {seg l : List Atom} (plain : ∀ a ∈ seg, a ≠ .star) {xs : List Char} (h : Language (seg++l) xs) :
    seg.length ≤ xs.length ∧ Language l (xs.drop seg.length) := by
  induction seg generalizing xs with
  | nil => exact ⟨Nat.zero_le _,h⟩
  | cons a seg ih =>
    obtain ⟨c,cs,rfl,_,rest⟩ := (language_eat (plain a (List.mem_cons_self ..))).mp h
    have := ih (fun b mem => plain b (List.mem_cons_of_mem _ mem)) rest
    exact ⟨by simpa using this.1,by simpa using this.2⟩
end SymbolGlob
