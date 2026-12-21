import Std

/-! Shell-style wildcards for section and file names. A row has one
cell for each suffix of the name. A star can consume a character or
move to the next pattern atom, without recursive backtracking. -/
namespace Relr.Dynamic.Script.Glob

inductive Atom where
  | literal (c : Char)
  | one
  | star
  | group (negated : Bool) (intervals : List (Char × Char))
  deriving Repr, DecidableEq

def Atom.accepts (c : Char) : Atom → Bool
  | .literal x => x == c
  | .one => true
  | .group neg ranges => neg != ranges.any fun (lo,hi) => lo ≤ c && c ≤ hi
  | .star => false

/-- A star matches any prefix, including the empty prefix. Every
other atom consumes exactly one character of the input. -/
def Language : List Atom → List Char → Prop
  | [],xs => xs = []
  | a::as,xs =>
    if a = .star then ∃ pre rest, xs = pre ++ rest ∧ Language as rest
    else ∃ c cs, xs = c::cs ∧ a.accepts c ∧ Language as cs

def bit (bs : List Bool) := bs.headD false

def advance (a : Atom) : List Char → List Bool → List Bool
  | [],bs => [decide (a = .star) && bit bs]
  | c::cs,bs =>
    let tail := advance a cs bs.tail
    let hit := if a = .star then bit bs || bit tail else a.accepts c && bit bs.tail
    hit::tail

def row (xs : List Char) : List Atom → List Bool
  | [] => (xs.map fun _ => false) ++ [true]
  | a::as => advance a xs (row xs as)

def accept (as : List Atom) (xs : List Char) := bit (row xs as)

private def Correct (as : List Atom) : List Char → List Bool → Prop
  | [],bs => bit bs ↔ Language as []
  | c::cs,bs => (bit bs ↔ Language as (c::cs)) ∧ Correct as cs bs.tail

private theorem first {as xs bs} (ok : Correct as xs bs) : bit bs ↔ Language as xs := by
  cases xs with
  | nil => exact ok
  | cons => exact ok.1

private theorem consume (as : List Atom) (c : Char) (cs : List Char) :
    Language (.star::as) (c::cs) ↔ Language as (c::cs) ∨ Language (.star::as) cs := by
  simp only [Language,ite_true]
  constructor
  · rintro ⟨_ | ⟨x,xs⟩,ys,h,m⟩
    · exact .inl (by simpa [h] using m)
    · exact .inr ⟨xs,ys,(List.cons.inj h).2,m⟩
  · rintro (m | ⟨xs,ys,h,m⟩)
    · exact ⟨[],_,rfl,m⟩
    · exact ⟨c::xs,ys,by rw [h]; rfl,m⟩

private theorem advanced (a : Atom) (as : List Atom) (xs : List Char) (bs : List Bool)
    (ok : Correct as xs bs) : Correct (a::as) xs (advance a xs bs) := by
  induction xs generalizing bs with
  | nil =>
    have h := first ok
    by_cases e : a = .star
    · simpa [Correct,advance,bit,Language,e,and_assoc] using h
    · simp [Correct,advance,bit,Language,e]
  | cons c cs ih =>
    have tail := ih _ ok.2
    refine ⟨?_,tail⟩
    rw [advance]
    simp only [bit,List.headD_cons]
    by_cases e : a = .star
    · subst a
      rw [consume,ite_eq_left rfl,Bool.or_eq_true]
      exact or_congr ok.1 (first tail)
    · rw [ite_eq_right e,Bool.and_eq_true,Language,ite_eq_right e]
      simpa [and_assoc] using and_congr (Iff.rfl (a := a.accepts c = true)) (show bs.tail.headD false ↔ Language as cs from first ok.2)

private theorem correct (xs : List Char) (as : List Atom) : Correct as xs (row xs as) := by
  induction as with
  | nil =>
    induction xs with
    | nil => simp [Correct,bit,row,Language]
    | cons c cs ih => exact ⟨by simp [bit,row,Language],ih⟩
  | cons a as ih => exact advanced a as xs _ ih

theorem accept_iff (as : List Atom) (xs : List Char) :
    accept as xs ↔ Language as xs := first (correct xs as)

end Relr.Dynamic.Script.Glob
