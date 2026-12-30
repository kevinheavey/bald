import SymbolGlobLoop

/-! Patterns whose only wildcards are stars. Between the first and the last of them, taking the first place of each text finds a match if there is one. -/
open Aeneas Aeneas.Std
open Relr.Dynamic.Script.Glob (Atom Language)
open SymbolClass SymbolClassStep SymbolGlob SymbolGlobLoop
namespace SymbolStars

/-- A text that stands for itself. -/
def lits (l : List Std.U8) : List Atom := l.map fun b => .literal (ch b)

def Plain (b : Std.U8) : Prop := b ≠ 42#u8 ∧ b ≠ 63#u8 ∧ b ≠ 91#u8 ∧ b ≠ 92#u8

instance : DecidablePred Plain := fun b => inferInstanceAs (Decidable (b ≠ 42#u8 ∧ b ≠ 63#u8 ∧ b ≠ 91#u8 ∧ b ≠ 92#u8))

theorem text_lits {l : List Std.U8} (plain : ∀ b ∈ l, Plain b) (rest : List Char) : text (txt l ++ rest) = lits l ++ text rest := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show text (ch b::(txt l ++ rest)) = _
    rw [text_plain _ (special (plain b (List.mem_cons_self ..))),ih fun c mem => plain c (List.mem_cons_of_mem _ mem)]
    rfl

theorem language_lits {p : List Std.U8} {R : List Atom} {w : List Std.U8} : Language (lits p ++ R) (txt w) ↔ ∃ v, w = p ++ v ∧ Language R (txt v) := by
  induction p generalizing w with
  | nil => simp [lits]
  | cons b p ih =>
    show Language (.literal (ch b)::(lits p ++ R)) (txt w) ↔ _
    rcases w with _ | ⟨c,w⟩
    · rw [show txt [] = [] from rfl,language_eat (by simp)]; simp
    · rw [show txt (c::w) = ch c::txt w from rfl,language_cons (by simp),ih]
      simp only [Atom.accepts,beq_iff_eq,List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨same,v,rfl,h⟩
        exact ⟨v,⟨UScalar.eq_of_val_eq (by rw [← ch_nat,← same,ch_nat]),rfl⟩,h⟩
      · rintro ⟨v,⟨rfl,rfl⟩,h⟩
        exact ⟨rfl,v,rfl,h⟩

/-- The texts between the stars. There is always one. -/
def cut : List Std.U8 → List (List Std.U8)
  | [] => [[]]
  | x::l => if x = 42#u8 then []::cut l else match cut l with
    | p::ps => (x::p)::ps
    | [] => [[x]]

def shape : List (List Std.U8) → List Atom
  | [] => []
  | [p] => lits p
  | p::ps => lits p ++ .star::shape ps

theorem cut_ne : ∀ l, cut l ≠ []
  | [] => by simp [cut]
  | x::l => by
    unfold cut
    split
    · simp
    · split <;> simp

theorem shape_cut {l : List Std.U8} (plain : ∀ b ∈ l, b = 42#u8 ∨ Plain b) : text (txt l) = shape (cut l) := by
  induction l with
  | nil => exact text_nil
  | cons b l ih =>
    have ih := ih fun c mem => plain c (List.mem_cons_of_mem _ mem)
    show text (ch b::txt l) = _
    unfold cut
    rcases plain b (List.mem_cons_self ..) with rfl | other
    · rw [ite_eq_left rfl,show ch 42#u8 = '*' from rfl,text_star,ih]
      rcases h : cut l with _ | ⟨p,ps⟩
      · exact absurd h (cut_ne l)
      · rfl
    · rw [ite_eq_right other.1,text_plain _ (special other),ih]
      rcases h : cut l with _ | ⟨p,_ | ⟨q,ps⟩⟩
      · exact absurd h (cut_ne l)
      · rfl
      · rfl

/-- The texts occur one after the other. -/
def InOrder : List (List Std.U8) → List Std.U8 → Prop
  | [], _ => True
  | m::ms, w => ∃ a b, w = a ++ (m ++ b) ∧ InOrder ms b

theorem InOrder.more {ms : List (List Std.U8)} {w : List Std.U8} (h : InOrder ms w) (a : List Std.U8) : InOrder ms (a ++ w) := by
  cases ms with
  | nil => trivial
  | cons m ms => obtain ⟨b,c,rfl,h⟩ := h; exact ⟨a ++ b,c,by simp,h⟩

theorem between {ms : List (List Std.U8)} {last w : List Std.U8} :
    Language (.star::shape (ms ++ [last])) (txt w) ↔ ∃ mid, w = mid ++ last ∧ InOrder ms mid := by
  have star {R : List Atom} {w : List Std.U8} : Language (.star::R) (txt w) ↔ ∃ a v, w = a ++ v ∧ Language R (txt v) := by
    rw [language_star]
    constructor
    · rintro ⟨k,_,h⟩
      rw [← List.map_drop] at h
      exact ⟨w.take k,w.drop k,(List.take_append_drop k w).symm,h⟩
    · rintro ⟨a,v,rfl,h⟩
      exact ⟨a.length,by simp,by rw [← List.map_drop,List.drop_left]; exact h⟩
  induction ms generalizing w with
  | nil =>
    rw [star]
    constructor
    · rintro ⟨a,v,rfl,h⟩
      rw [show shape ([] ++ [last]) = lits last ++ [] by simp [shape],language_lits] at h
      obtain ⟨u,rfl,h⟩ := h
      obtain rfl : u = [] := by simpa [Language] using h
      exact ⟨a,by simp,trivial⟩
    · rintro ⟨mid,rfl,_⟩
      refine ⟨mid,last,rfl,?_⟩
      rw [show shape ([] ++ [last]) = lits last ++ [] by simp [shape],language_lits]
      exact ⟨[],by simp,by simp [Language]⟩
  | cons m ms ih =>
    have shape_ : shape (m::ms ++ [last]) = lits m ++ .star::shape (ms ++ [last]) := by cases ms <;> rfl
    rw [star,shape_]
    constructor
    · rintro ⟨a,v,rfl,h⟩
      obtain ⟨u,rfl,g⟩ := language_lits.mp h
      obtain ⟨mid,rfl,f⟩ := ih.mp g
      exact ⟨a ++ (m ++ mid),by simp,a,mid,rfl,f⟩
    · rintro ⟨_,rfl,a,b,rfl,h⟩
      exact ⟨a,m ++ (b ++ last),by simp,language_lits.mpr ⟨_,rfl,ih.mpr ⟨b,rfl,h⟩⟩⟩

/-- A pattern of a first text, more texts and a last one. -/
theorem starred {first last w : List Std.U8} {ms : List (List Std.U8)} :
    Language (shape (first::(ms ++ [last]))) (txt w) ↔ ∃ v mid, w = first ++ v ∧ v = mid ++ last ∧ InOrder ms mid := by
  have shape_ : shape (first::(ms ++ [last])) = lits first ++ .star::shape (ms ++ [last]) := by cases ms <;> rfl
  rw [shape_,language_lits]
  constructor
  · rintro ⟨v,rfl,h⟩
    obtain ⟨mid,rfl,g⟩ := between.mp h
    exact ⟨_,mid,rfl,rfl,g⟩
  · rintro ⟨v,mid,rfl,rfl,h⟩
    exact ⟨_,rfl,between.mpr ⟨mid,rfl,h⟩⟩

/-- Empty texts don't matter. -/
theorem in_order_filter {ms : List (List Std.U8)} {w : List Std.U8} : InOrder (ms.filter fun m => !m.isEmpty) w ↔ InOrder ms w := by
  induction ms generalizing w with
  | nil => rfl
  | cons m ms ih =>
    rcases m with _ | ⟨x,m⟩
    · rw [List.filter_cons_of_neg (by simp),ih]
      constructor
      · exact fun h => ⟨[],w,rfl,h⟩
      · rintro ⟨a,b,rfl,h⟩; exact h.more a
    · rw [List.filter_cons_of_pos (by simp)]
      constructor
      · rintro ⟨a,b,rfl,h⟩; exact ⟨a,b,rfl,ih.mp h⟩
      · rintro ⟨a,b,rfl,h⟩; exact ⟨a,b,rfl,ih.mpr h⟩

/-- It is enough to look at the first place of the next text. -/
theorem in_order_first {m : List Std.U8} {ms : List (List Std.U8)} {w : List Std.U8} {i : Nat} (at_ : m <+: w.drop i) (first : ∀ j < i, ¬m <+: w.drop j) :
    InOrder (m::ms) w ↔ InOrder ms (w.drop (i+m.length)) := by
  constructor
  · rintro ⟨a,b,rfl,h⟩
    have le : i ≤ a.length := by
      by_contra lt
      exact first a.length (by omega) (by rw [List.drop_left]; exact ⟨b,rfl⟩)
    obtain ⟨c,eq⟩ : ∃ c, (a ++ (m ++ b)).drop (i+m.length) = c ++ b := by
      refine ⟨((a ++ m).drop (i+m.length)),?_⟩
      rw [← List.append_assoc,List.drop_append_of_le_length (by simp; omega)]
    rw [eq]; exact h.more c
  · intro h
    obtain ⟨b,eq⟩ := at_
    refine ⟨w.take i,b,by rw [eq,List.take_append_drop],?_⟩
    rw [← List.drop_drop,← eq,List.drop_left] at h
    exact h

/-! ## Where the stars are -/

theorem cut_none {l : List Std.U8} (h : ∀ b ∈ l, b ≠ 42#u8) : cut l = [l] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold cut
    rw [ite_eq_right (h b (List.mem_cons_self ..)),ih fun c mem => h c (List.mem_cons_of_mem _ mem)]

theorem cut_star (a b : List Std.U8) : cut (a ++ 42#u8::b) = cut a ++ cut b := by
  induction a with
  | nil => simp [cut]
  | cons x a ih =>
    show cut (x::(a ++ 42#u8::b)) = _
    conv_lhs => unfold cut
    conv_rhs => enter [1]; unfold cut
    rw [ih]
    by_cases star : x = 42#u8
    · simp [star]
    · rw [ite_eq_right star,ite_eq_right star]
      rcases h : cut a with _ | ⟨p,ps⟩
      · exact absurd h (cut_ne a)
      · rfl
end SymbolStars
