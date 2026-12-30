import SymbolGlob

/-! Bald's matcher, which backtracks to the last star, finds what the Lean linker's pattern says. -/
open Aeneas Aeneas.Std Result ControlFlow bald_symbol_pattern bald_symbol_class
open LinkReference.Dynamic.VersionPattern (never)
open Relr.Dynamic.Script.Glob (Atom Language)
open SymbolClass SymbolClassStep SymbolClassLoop SymbolGlob
namespace SymbolGlobLoop
set_option linter.unusedSimpArgs false

variable {pat word : List Std.U8}

/-- What is left of the pattern, as atoms, and of the name. -/
abbrev P (pat : List Std.U8) (p : Nat) : List Atom := text (txt (pat.drop p))
abbrev N (word : List Std.U8) (n : Nat) : List Char := txt (word.drop n)

/-- After a star, only its last place matters: each later place of an earlier star is one of this star too. -/
def Kept (pat word : List Std.U8) (p n : Nat) (star : Option Nat) (from_ : Nat) : Prop :=
  n ≤ word.length ∧ match star with
  | none => Language (P pat 0) (N word 0) ↔ Language (P pat p) (N word n)
  | some s => from_ ≤ n ∧ (∃ seg, (∀ a ∈ seg, a ≠ .star) ∧ seg.length+from_ = n ∧ P pat (s+1) = seg++P pat p) ∧
      (Language (P pat 0) (N word 0) ↔ Language (P pat p) (N word n) ∨ ∃ k, from_ < k ∧ k ≤ word.length ∧ Language (P pat (s+1)) (N word k))

theorem name_cons {n : Nat} {c : Std.U8} (h : word[n]? = some c) : N word n = ch c::N word (n+1) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
  show txt _ = _
  rw [List.drop_eq_getElem_cons lt,eq]; rfl

theorem Kept.eat {p n p' : Nat} {star : Option Nat} {from_ : Nat} {c : Std.U8} {a : Atom} (h : Kept pat word p n star from_) (c_ : word[n]? = some c)
    (step : P pat p = a::P pat p') (plain : a ≠ .star) (fits : a.accepts (ch c) = true) : Kept pat word p' (n+1) star from_ := by
  have lt := (List.getElem?_eq_some_iff.mp c_).1
  have same : Language (P pat p) (N word n) ↔ Language (P pat p') (N word (n+1)) := by
    rw [step,name_cons c_,language_cons plain]; simp [fits]
  obtain ⟨_,h⟩ := h
  refine ⟨lt,?_⟩
  cases star with
  | none => exact h.trans same
  | some s =>
    obtain ⟨up,⟨seg,segs,len,eq⟩,h⟩ := h
    refine ⟨by omega,⟨seg++[a],?_,by simp; omega,by rw [eq,step]; simp⟩,by rw [h,same]⟩
    intro b mem
    rcases List.mem_append.mp mem with mem | mem
    · exact segs b mem
    · rw [List.mem_singleton.mp mem]; exact plain

theorem Kept.back {p n s : Nat} {from_ : Nat} (h : Kept pat word p n (some s) from_) (lt : n < word.length)
    (miss : ¬Language (P pat p) (N word n)) : Kept pat word (s+1) (from_+1) (some s) (from_+1) := by
  obtain ⟨_,up,_,h⟩ := h
  refine ⟨by omega,Nat.le_refl _,⟨[],by simp,by simp,rfl⟩,?_⟩
  rw [h]
  constructor
  · rintro (h | ⟨k,gt,le,h⟩)
    · exact absurd h miss
    · rcases Nat.lt_or_ge (from_+1) k with more | same
      · exact .inr ⟨k,more,le,h⟩
      · obtain rfl : k = from_+1 := by omega
        exact .inl h
  · rintro (h | ⟨k,gt,le,h⟩)
    · exact .inr ⟨_,by omega,by omega,h⟩
    · exact .inr ⟨k,by omega,le,h⟩

/-- A match with an earlier star further on has the text of this place further on too. -/
theorem later {p n s from_ : Nat} (seg : ∃ seg, (∀ a ∈ seg, a ≠ Atom.star) ∧ seg.length+from_ = n ∧ P pat (s+1) = seg++P pat p) {k : Nat} (gt : from_ < k) (le : k ≤ word.length)
    (h : Language (P pat (s+1)) (N word k)) : ∃ j, n < j ∧ j ≤ word.length ∧ Language (P pat p) (N word j) := by
  obtain ⟨seg,plain,len,eq⟩ := seg
  rw [eq] at h
  obtain ⟨room,h⟩ := language_seg plain h
  refine ⟨k+seg.length,by omega,by simp at room; omega,?_⟩
  simpa [List.map_drop,List.drop_drop] using h

theorem Kept.star {p n : Nat} {star : Option Nat} {from_ : Nat} (h : Kept pat word p n star from_) (step : P pat p = .star::P pat (p+1)) :
    Kept pat word (p+1) n (some p) n := by
  obtain ⟨within,h⟩ := h
  have here : Language (P pat p) (N word n) ↔ Language (P pat (p+1)) (N word n) ∨ ∃ k, n < k ∧ k ≤ word.length ∧ Language (P pat (p+1)) (N word k) := by
    rw [step,language_star]
    constructor
    · rintro ⟨k,le,h⟩
      simp only [List.length_map,List.length_drop] at le
      rw [← List.map_drop,List.drop_drop] at h
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · exact .inl h
      · exact .inr ⟨n+k,by omega,by omega,h⟩
    · rintro (h | ⟨k,gt,le,h⟩)
      · exact ⟨0,Nat.zero_le _,h⟩
      · refine ⟨k-n,by simp; omega,?_⟩
        rw [← List.map_drop,List.drop_drop,show n+(k-n) = k by omega]; exact h
  refine ⟨within,Nat.le_refl _,⟨[],by simp,by simp,rfl⟩,?_⟩
  cases star with
  | none => exact h.trans here
  | some s =>
    obtain ⟨up,seg,h⟩ := h
    rw [h,here,or_assoc]
    constructor
    · rintro (h | h | ⟨k,gt,le,h⟩)
      · exact .inl h
      · exact .inr h
      · obtain ⟨j,gt,le,h⟩ := later seg gt le h
        rw [step,language_star] at h
        obtain ⟨m,le',h⟩ := h
        simp only [List.length_map,List.length_drop] at le'
        rw [← List.map_drop,List.drop_drop] at h
        exact .inr ⟨j+m,by omega,by omega,h⟩
    · rintro (h | h)
      · exact .inl h
      · exact .inr (.inl h)

/-- At the end of the name, an earlier star has no place left. -/
theorem Kept.last {p n : Nat} {star : Option Nat} {from_ : Nat} (h : Kept pat word p n star from_) (over : word.length ≤ n) :
    Language (P pat 0) (N word 0) ↔ Language (P pat p) [] := by
  obtain ⟨within,h⟩ := h
  have nil_ : N word n = [] := by show txt _ = _; rw [List.drop_eq_nil_of_le over]; rfl
  cases star with
  | none =>
    dsimp only at h
    rw [h,nil_]
  | some s =>
    obtain ⟨up,seg,h⟩ := h
    rw [h,nil_]
    constructor
    · rintro (h | ⟨k,gt,le,h⟩)
      · exact h
      · obtain ⟨j,gt,le,_⟩ := later seg gt le h
        omega
    · exact .inl

/-! ## The translation -/

/-- The loop goes on, or ends with the right answer. -/
def Next (pat word : List Std.U8) : ControlFlow (Std.Usize × Std.Usize × Option Std.Usize × Std.Usize) Bool → Prop
  | cont (p,n,star,from_) => p.val ≤ pat.length ∧ (∀ x, star = some x → x.val < pat.length) ∧ Kept pat word p.val n.val (star.map (·.val)) from_.val
  | done b => b = true ↔ Language (P pat 0) (N word 0)

/-- Nothing matches at this place, so the last star takes one more character, if there is one. -/
theorem back_step {pat s : Slice Std.U8} {p n from_ : Std.Usize} {star : Option Std.Usize} (h : Kept pat.val s.val p.val n.val (star.map (·.val)) from_.val)
    (lt : n.val < s.val.length) (stars : ∀ x, star = some x → x.val < pat.val.length) (miss : ¬Language (P pat.val p.val) (N s.val n.val)) :
    match star with
    | none => Next pat.val s.val (done false)
    | some x => ∃ a b, (x + 1#usize = ok a ∧ Std.Usize.wrapping_add x 1#usize = a) ∧ (from_ + 1#usize = ok b ∧ Std.Usize.wrapping_add from_ 1#usize = b) ∧
        Next pat.val s.val (cont (a,b,star,b)) := by
  cases star with
  | none =>
    simp only [Next,Bool.false_eq_true,false_iff]
    rw [show _ ↔ _ from h.2]
    exact miss
  | some x =>
    have room := stars x rfl
    have up := h.2.1
    obtain ⟨a,plus1,wrap1,a_⟩ := Straight.plusSize x 1#usize (by have := pat.property; simp; scalar_tac)
    obtain ⟨b,plus2,wrap2,b_⟩ := Straight.plusSize from_ 1#usize (by have := s.property; simp; scalar_tac)
    have a_ : a.val = x.val+1 := by simpa using a_
    have b_ : b.val = from_.val+1 := by simpa using b_
    refine ⟨a,b,⟨plus1,wrap1⟩,⟨plus2,wrap2⟩,by omega,stars,?_⟩
    rw [a_,b_]
    exact h.back lt miss

theorem P_cons {pat : List Std.U8} {p : Nat} {x : Std.U8} (h : pat[p]? = some x) : P pat p = text (ch x::txt (pat.drop (p+1))) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
  show text (txt _) = _
  rw [List.drop_eq_getElem_cons lt,eq]; rfl

/-- Only stars match nothing. -/
theorem no_empty {x : Std.U8} {l : List Char} (h : x ≠ 42#u8) : ¬Language (text (ch x::l)) [] := by
  have none_ {a : Atom} {l : List Atom} (h : a ≠ .star) : ¬Language (a::l) [] := by rw [language_eat h]; simp
  by_cases one : x = 63#u8
  · subst one; rw [show ch 63#u8 = '?' from rfl,text_one]; exact none_ (by simp)
  by_cases class_ : x = 91#u8
  · subst class_
    rw [show ch 91#u8 = '[' from rfl,text_class]
    cases of : classOf l with
    | none => exact none_ (by simp)
    | some p => exact none_ (classOf_shape of).1
  by_cases slash : x = 92#u8
  · subst slash
    rw [show ch 92#u8 = '\\' from rfl]
    rcases l with _ | ⟨y,l⟩
    · rw [text_end]; exact none_ (by simp [never])
    · rw [text_escape]; exact none_ (by simp)
  rw [text_plain l (by simpa [ch_eq,UScalar.eq_equiv] using (⟨h,one,class_,slash⟩ : x ≠ 42#u8 ∧ x ≠ 63#u8 ∧ x ≠ 91#u8 ∧ x ≠ 92#u8))]
  exact none_ (by simp)

theorem stars_step {pat : Slice Std.U8} {p : Std.Usize} {r} (within : p.val ≤ pat.val.length) (ran : glob_match_loop0_loop0 pat p = ok r) :
    r = pat.len ↔ Language (P pat.val p.val) [] := by
  unfold glob_match_loop0_loop0 at ran
  refine PartialLoop.returns (fun q : Std.Usize => q.val ≤ pat.val.length ∧ (Language (P pat.val p.val) [] ↔ Language (P pat.val q.val) []))
    (fun q => q = pat.len ↔ Language (P pat.val p.val) []) (fun q r going ran => ?_) ⟨within,Iff.rfl⟩ ran
  obtain ⟨le,same⟩ := going
  unfold glob_match_loop0_loop0.body at ran
  by_cases lt : q.val < pat.val.length
  · have lt_ : q < pat.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact lt
    obtain ⟨x,x_⟩ : ∃ x, pat.val[q.val]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
    have at_ : pat.index_usize q = ok x := by simp [Slice.index_usize,x_]
    simp only [lt_,at_,bind_ok,ite_true] at ran
    split at ran
    · rename_i star
      subst star
      obtain ⟨z,plus_,wrap_,v⟩ := Straight.plusSize q 1#usize (by have := pat.property; simp; scalar_tac)
      have v : z.val = q.val+1 := by simpa using v
      simp only [lift,plus_,wrap_,bind_ok,ok.injEq] at ran
      subst ran
      refine ⟨by omega,?_⟩
      rw [same,v,P_cons x_,show ch 42#u8 = '*' from rfl,text_star,language_star]
      constructor
      · rintro ⟨k,_,h⟩; rw [List.drop_nil] at h; exact h
      · exact fun h => ⟨0,Nat.zero_le _,h⟩
    · rename_i other
      simp only [ok.injEq] at ran
      subst ran
      have ne : q ≠ pat.len := fun h => by rw [h,Slice.len_val] at lt; exact absurd lt (Nat.lt_irrefl _)
      simp only [ne,false_iff,same,P_cons x_]
      exact no_empty other
  · have lt_ : ¬q < pat.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact lt
    simp only [lt_,ite_false,ok.injEq] at ran
    subst ran
    have : q = pat.len := UScalar.eq_of_val_eq (by rw [Slice.len_val]; show q.val = pat.val.length; omega)
    simp only [this,true_iff]
    rw [same,this,Slice.len_val]
    show Language (text (txt (pat.val.drop pat.val.length))) []
    rw [List.drop_length]
    exact (text_nil ▸ rfl : Language (text []) [])

set_option hygiene false in
/-- Nothing matches here: go back to the last star. -/
local macro "go_back " h:term : tactic => `(tactic| (
  have back_ := back_step kept lt_n stars $h
  rcases star with _ | sp
  · simp only [ok.injEq] at ran
    rw [← ran]; exact back_
  · obtain ⟨a,b,⟨plus1_,wrap1_⟩,⟨plus2_,wrap2_⟩,back_⟩ := back_
    simp only [lift,plus1_,wrap1_,plus2_,wrap2_,bind_ok,ok.injEq] at ran
    rw [← ran]; exact back_))

theorem refused {cs : List Char} {c : Char} {xs : List Char} (h : Refuses (classOf cs) c) : ¬Language (text ('['::cs)) (c::xs) := by
  rw [text_class]
  cases of : classOf cs with
  | none =>
    rw [of] at h
    dsimp only
    rw [language_cons (by simp)]
    intro both
    exact h (by simpa [Atom.accepts] using both.1 : '[' = c).symm
  | some p =>
    rw [of] at h
    dsimp only
    rw [language_cons (classOf_shape of).1]
    intro both
    rw [show p.1.accepts c = false from h] at both
    exact absurd both.1 (by simp)

/-- Which bytes have a meaning of their own. -/
theorem special {x : Std.U8} (h : x ≠ 42#u8 ∧ x ≠ 63#u8 ∧ x ≠ 91#u8 ∧ x ≠ 92#u8) : ch x ≠ '*' ∧ ch x ≠ '?' ∧ ch x ≠ '[' ∧ ch x ≠ '\\' := by
  simpa [ch_eq,UScalar.eq_equiv] using h

theorem glob_step {pat s : Slice Std.U8} {p n from_ : Std.Usize} {star : Option Std.Usize} {r} (within : p.val ≤ pat.val.length)
    (kept : Kept pat.val s.val p.val n.val (star.map (·.val)) from_.val) (stars : ∀ x, star = some x → x.val < pat.val.length)
    (ran : glob_match_loop0.body pat s p n star from_ = ok r) : Next pat.val s.val r := by
  unfold glob_match_loop0.body at ran
  by_cases lt_n : n.val < s.val.length
  swap
  · have lt_ : ¬n < s.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact lt_n
    simp only [lt_,ite_false] at ran
    obtain ⟨q,q_,ran⟩ := PartialLoop.bound ran
    simp only [ok.injEq] at ran
    subst ran
    show decide _ = true ↔ _
    rw [kept.last (by omega),decide_eq_true_iff]
    exact stars_step within q_
  have ltn_ : n < s.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact lt_n
  obtain ⟨c,c_⟩ : ∃ c, s.val[n.val]? = some c := ⟨_,List.getElem?_eq_getElem lt_n⟩
  have atn_ : s.index_usize n = ok c := by simp [Slice.index_usize,c_]
  obtain ⟨n1,plusn,wrapn,vn⟩ := Straight.plusSize n 1#usize (by have := s.property; simp; scalar_tac)
  have vn : n1.val = n.val+1 := by simpa using vn
  by_cases lt_p : p.val < pat.val.length
  swap
  · have ltp_ : ¬p < pat.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact lt_p
    simp only [ltn_,ltp_,ite_true,ite_false] at ran
    obtain ⟨p1,_,ran⟩ := PartialLoop.bound ran
    have none_ : ∀ y, pat.index_usize p ≠ ok y := fun y h => lt_p (List.getElem?_eq_some_iff.mp (index_ok h)).1
    split at ran
    · obtain ⟨y,y_,_⟩ := PartialLoop.bound ran
      exact absurd y_ (none_ y)
    have : P pat.val p.val = [] := by show text (txt _) = _; rw [List.drop_eq_nil_of_le (by omega)]; exact text_nil
    go_back (by rw [this,name_cons c_]; simp [Language])
  have ltp_ : p < pat.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact lt_p
  obtain ⟨x,x_⟩ : ∃ x, pat.val[p.val]? = some x := ⟨_,List.getElem?_eq_getElem lt_p⟩
  have atp_ : pat.index_usize p = ok x := by simp [Slice.index_usize,x_]
  obtain ⟨p1,plusp,wrapp,vp⟩ := Straight.plusSize p 1#usize (by have := pat.property; simp; scalar_tac)
  have vp : p1.val = p.val+1 := by simpa using vp
  have step := P_cons x_
  simp only [ltn_,ltp_,atn_,atp_,plusn,wrapn,plusp,wrapp,lift,bind_ok,ite_true] at ran
  by_cases one : x = 63#u8
  · subst one
    simp only [ite_true,ok.injEq] at ran
    subst ran
    refine ⟨by omega,stars,?_⟩
    rw [vn,vp]
    exact kept.eat c_ (step.trans (text_one _)) (by simp) rfl
  simp only [one,ite_false] at ran
  obtain ⟨b,b_,ran⟩ := PartialLoop.bound ran
  split at b_ <;> (simp only [ok.injEq] at b_; subst b_)
  · -- A star.
    simp +decide only [ite_true,ite_false,ite_self,ok.injEq] at ran
    subst ran
    refine ⟨by omega,fun x eq => by rw [← Option.some.inj eq]; exact lt_p,?_⟩
    rw [vp]
    exact kept.star (step.trans (text_star _))
  · -- A class.
    simp +decide only [ite_true,ite_false,ite_self] at ran
    simp only [from_eq (Nat.le_of_lt lt_p),bind_ok] at ran
    obtain ⟨m,m_,ran⟩ := PartialLoop.bound ran
    have here : (pat.drop p).val = 91#u8::pat.val.drop (p.val+1) := by
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp x_
      rw [show (pat.drop p).val = pat.val.drop p.val by simp,List.drop_eq_getElem_cons lt,eq]; rfl
    have read : ClassRead (pat.drop p).val (classOf (txt (pat.val.drop (p.val+1)))) c m := class_read here m_
    have step : P pat.val p.val = text ('['::txt (pat.val.drop (p.val+1))) := step
    rcases m with ⟨matched,next⟩ | _ | _
    · cases matched with
      | true =>
        obtain ⟨fits,a,plain,G_,yes⟩ := read
        have fits : p.val+next.val ≤ pat.val.length := by rw [show (pat.drop p).val = pat.val.drop p.val by simp,List.length_drop] at fits; omega
        obtain ⟨p2,plus2,wrap2,v2⟩ := Straight.plusSize p next (by have := pat.property; scalar_tac)
        simp only [ite_true,plus2,wrap2,lift,bind_ok,ok.injEq] at ran
        subst ran
        refine ⟨by omega,stars,?_⟩
        rw [vn,v2]
        refine kept.eat c_ (step.trans ?_) plain yes
        rw [text_class,G_]
        simp [P,List.drop_drop]
      | false =>
        simp only [Bool.false_eq_true,ite_false] at ran
        go_back (by rw [step,name_cons c_]; exact refused read)
    · by_cases open_ : c = 91#u8
      · subst open_
        simp only [ite_true,ok.injEq] at ran
        subst ran
        refine ⟨by omega,stars,?_⟩
        rw [vn,vp]
        refine kept.eat c_ (step.trans ?_) (a := .literal '[') (by simp) (by decide)
        rw [text_class,show classOf _ = none from read]
      · simp only [open_,ite_false] at ran
        simp only [ClassRead,open_,ite_false] at read
        go_back (by rw [step,name_cons c_]; exact refused read)
    · go_back (by rw [step,name_cons c_]; exact refused read)
  · -- An escape.
    simp +decide only [ite_true,ite_false,ite_self] at ran
    have step : P pat.val p.val = text ('\\'::txt (pat.val.drop (p.val+1))) := step
    split at ran
    · rename_i lt1
      rw [UScalar.lt_equiv,Slice.len_val] at lt1
      obtain ⟨y,y_,ran⟩ := PartialLoop.bound ran
      have y_ := index_ok y_
      rw [vp] at y_
      have next_ : P pat.val p.val = .literal (ch y)::P pat.val (p.val+2) := by
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp y_
        rw [step,List.drop_eq_getElem_cons lt,eq]
        exact text_escape _ _
      by_cases same : y = c
      · subst same
        obtain ⟨p2,plus2,wrap2,v2⟩ := Straight.plusSize p 2#usize (by have := pat.property; simp; scalar_tac)
        have v2 : p2.val = p.val+2 := by simpa using v2
        simp only [ite_true,plus2,wrap2,lift,bind_ok,ok.injEq] at ran
        subst ran
        refine ⟨by have := (List.getElem?_eq_some_iff.mp y_).1; omega,stars,?_⟩
        rw [vn,v2]
        exact kept.eat c_ next_ (by simp) (by simp [Atom.accepts])
      · simp only [same,ite_false] at ran
        go_back (by
          rw [next_,name_cons c_,language_cons (by simp)]
          intro both
          exact same (UScalar.eq_of_val_eq (by rw [← ch_nat,show ch y = ch c by simpa [Atom.accepts] using both.1,ch_nat])))
    · rename_i ge1
      rw [UScalar.lt_equiv,Slice.len_val,vp] at ge1
      go_back (by
        rw [step,List.drop_eq_nil_of_le (Nat.not_lt.mp ge1),show txt [] = [] from rfl,text_end,name_cons c_,language_cons (by simp [never])]
        exact fun both => absurd both.1 (by rw [never_accepts]; simp))
  · -- Another character.
    rename_i star_ class_ slash
    have star_ : ¬x = 42#u8 := star_
    have class_ : ¬x = 91#u8 := class_
    have slash : ¬x = 92#u8 := slash
    simp only [star_,class_,slash,Bool.false_eq_true,ite_false,ite_self] at ran
    have plain := step.trans (text_plain (txt (pat.val.drop (p.val+1))) (special ⟨star_,one,class_,slash⟩))
    by_cases same : x = c
    · subst same
      simp only [ite_true,ok.injEq] at ran
      subst ran
      refine ⟨by omega,stars,?_⟩
      rw [vn,vp]
      exact kept.eat c_ plain (by simp) (by simp [Atom.accepts])
    · simp only [same,ite_false] at ran
      go_back (by
        rw [plain,name_cons c_,language_cons (by simp)]
        intro both
        exact same (UScalar.eq_of_val_eq (by rw [← ch_nat,show ch x = ch c by simpa [Atom.accepts] using both.1,ch_nat])))

/-- Bald's matcher says yes exactly if the Lean linker's atoms for the pattern have the name. -/
theorem glob_exact {pat s : Slice Std.U8} {b : Bool} (ran : glob_match pat s = ok b) : b = Relr.Dynamic.Script.Glob.accept (text (txt pat.val)) (txt s.val) := by
  rw [Bool.eq_iff_iff,Relr.Dynamic.Script.Glob.accept_iff]
  unfold glob_match glob_match_loop0 at ran
  refine PartialLoop.returns (fun x : Std.Usize × Std.Usize × Option Std.Usize × Std.Usize => Next pat.val s.val (cont x)) (fun b => Next pat.val s.val (done b))
    (fun x r going ran => ?_) ?_ ran
  · obtain ⟨p,n,star,from_⟩ := x
    have := glob_step going.1 going.2.2 going.2.1 ran
    cases r <;> exact this
  · exact ⟨Nat.zero_le _,by simp,Nat.zero_le _,Iff.rfl⟩

#print axioms glob_exact
end SymbolGlobLoop
