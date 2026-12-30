import SymbolClassStep

/-! What Bald makes of a character and a class is what the Lean linker's atom for that class makes of it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_symbol_pattern bald_symbol_class
open LinkReference.Dynamic (VersionPattern)
open LinkReference.Dynamic.VersionPattern (member Member group holds never)
open Relr.Dynamic.Script.Glob (Atom)
open SymbolClass SymbolClassStep
namespace SymbolClassLoop
set_option linter.unusedSimpArgs false

/-- What Bald answers for a class and a character, by what the Lean linker reads for the class: an atom and the text after it, or nothing if its
bracket stands for itself. -/
def ClassRead (l : List Std.U8) (G : Option (Atom × List Char)) (c : Std.U8) : ClassMatch → Prop
  | .Set true n => n.val ≤ l.length ∧ ∃ a, a ≠ .star ∧ G = some (a,txt (l.drop n.val)) ∧ a.accepts (ch c) = true
  | .Set false _ | .Never => Refuses G (ch c)
  | .Unclosed => if c = 91#u8 then G = none else Refuses G (ch c)

theorem holds_append (a b : List (Char × Char)) (c : Char) : holds (a++b) c = (holds a c || holds b c) := List.any_append

theorem group_step {neg first known : Bool} {k : Nat} {set : List (Char × Char)} {x : Char} {cs : List Char} (goes : x ≠ ']' ∨ first = true) :
    group neg (k+1) first set known (x::cs) = match member (x::cs) with
    | .range low high rest => group neg k false (if known then set ++ [(low,high)] else set) known rest
    | .several more rest => group neg k false (if known then set ++ more else set) known rest
    | .unknown (some rest) => group neg k false set false rest
    | .unknown none => some (never,[])
    | .cut low => if holds set '[' || known && low = '[' then none else some (never,[]) := by
  conv_lhs => unfold group
  rw [ite_eq_right (by rcases goes with h | h <;> simp [h])]
  rfl

theorem group_close {neg known : Bool} {k : Nat} {set : List (Char × Char)} {cs : List Char} :
    group neg (k+1) false set known (']'::cs) = some (if known then .group neg set else if neg then never else .group false set,cs) := by
  conv_lhs => unfold group
  rfl

/-- Where the loop is, and what is left to read there. -/
def Going (pat : List Std.U8) (G : Option (Atom × List Char)) (neg : Bool) (start : Std.Usize) (c : Std.U8) (s : Std.Usize × Bool) : Prop :=
  start.val ≤ s.1.val ∧ s.1.val ≤ pat.length ∧ ∃ fuel set known, G = group neg fuel (decide (s.1 = start)) set known (txt (pat.drop s.1.val)) ∧
    pat.length - s.1.val < fuel ∧ (known = false → s.2 = true) ∧ s.2 = holds set (ch c)

theorem open_ch {c : Std.U8} : ch c = '[' ↔ c = 91#u8 := by rw [ch_eq,UScalar.eq_equiv]; rfl

/-- The loop goes on, or ends with the right answer. -/
def Next (pat : List Std.U8) (G : Option (Atom × List Char)) (neg : Bool) (start : Std.Usize) (c : Std.U8) : ControlFlow (Std.Usize × Bool) ClassMatch → Prop
  | cont s => Going pat G neg start c s
  | done m => ClassRead pat G c m

theorem going_step {pat : Slice Std.U8} {c : Std.U8} {neg : Bool} {start : Std.Usize} {G} {s : Std.Usize × Bool} {r}
    (going : Going pat.val G neg start c s) (ran : match_class_loop.body pat c neg start s.1 s.2 = ok r) :
    Next pat.val G neg start c r := by
  obtain ⟨i,matched⟩ := s
  obtain ⟨after,within,fuel,set,known,G_,enough,sure,have_⟩ := going
  dsimp only at after within G_ enough sure have_ ran
  rcases Nat.lt_or_ge i.val pat.val.length with more | over
  swap
  · have over' : ¬i < pat.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact Nat.not_lt.mpr over
    have over'' : i ≥ pat.len := by rw [ge_iff_le,UScalar.le_equiv,Slice.len_val]; exact over
    unfold match_class_loop.body at ran
    simp only [over',over'',ite_false,ite_true,ok.injEq] at ran
    subst ran
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    rw [List.drop_eq_nil_of_le over] at G_
    simp only [Next,ClassRead]
    unfold group at G_
    simp only [List.map_nil] at G_
    split
    · rename_i open_
      rw [G_,ite_eq_left]
      cases known with
      | true => rfl
      | false => rw [← open_ch.mpr open_,← have_,sure rfl]; rfl
    · rename_i shut
      rw [G_]
      split
      · exact fun h => shut (open_ch.mp h)
      · rfl
  obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
  obtain ⟨x,x_⟩ : ∃ x, pat.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem more⟩
  have split_ : pat.val.drop i.val = x::pat.val.drop (i.val+1) := by
    rw [List.drop_eq_getElem_cons more]
    congr 1
    rw [List.getElem?_eq_getElem more] at x_
    simpa using x_
  by_cases close : x = 93#u8 ∧ i ≠ start
  · obtain ⟨rfl,later⟩ := close
    unfold match_class_loop.body at ran
    have at_ : pat.index_usize i = ok 93#u8 := by simp [Slice.index_usize,x_]
    have lt_ : i < pat.len := by rw [UScalar.lt_equiv,Slice.len_val]; exact more
    have ge_ : ¬i ≥ pat.len := by rw [ge_iff_le,UScalar.le_equiv,Slice.len_val]; exact Nat.not_le.mpr more
    obtain ⟨z,plus_,wrap_,v⟩ := Straight.plusSize i 1#usize (by have := pat.property; simp; scalar_tac)
    have v : z.val = i.val+1 := by simpa using v
    simp only [lt_,at_,ge_,later,plus_,wrap_,lift,bind_ok,ite_true,ite_false,bne_self_eq_false,Bool.false_eq_true,ok.injEq] at ran
    subst ran
    rw [split_,show txt (93#u8::_) = ']'::txt _ from rfl,show decide (i = start) = false by simpa using later,group_close] at G_
    simp only [Next]
    have answer : (if known then Atom.group neg set else if neg then never else .group false set).accepts (ch c) = (matched ^^ neg) := by
      cases known with
      | true =>
        rw [have_]
        show (neg != holds set (ch c)) = _
        cases neg <;> cases holds set (ch c) <;> rfl
      | false =>
        have yes := sure rfl
        rw [yes] at have_
        cases neg
        · rw [yes]; simpa [Atom.accepts,holds] using have_.symm
        · rw [yes]; rfl
    cases said : matched ^^ neg with
    | true =>
      refine ⟨by omega,_,?_,by rw [G_,v],by rw [answer,said]⟩
      cases known <;> cases neg <;> simp [never]
    | false =>
      simp only [ClassRead,Refuses,G_]
      rw [answer,said]
  have goes : ch x ≠ ']' ∨ decide (i = start) = true := by
    by_cases h : i = start
    · exact .inr (by simpa using h)
    · refine .inl fun eq => close ⟨?_,h⟩
      rw [ch_eq] at eq
      exact UScalar.eq_of_val_eq eq
  have went := step_ok more (by
    by_cases h : i = start
    · exact .inr h
    · refine .inl fun eq => close ⟨?_,h⟩
      rw [x_] at eq
      exact Option.some.inj eq) ran
  rw [split_,show txt (_::_) = _::txt _ from rfl,group_step goes,show ch x::txt _ = txt (x::_) from rfl,← split_] at G_
  have less := member_shorter (txt (pat.val.drop i.val))
  rw [List.length_map,List.length_drop] at less
  revert went G_ less
  have go {j : Std.Usize} {set' : List (Char × Char)} {known' b : Bool} (up : i.val < j.val) (room : j.val ≤ pat.val.length)
      (G_ : G = group neg k false set' known' (txt (pat.val.drop j.val))) (sure' : known' = false → b = true) (have' : b = holds set' (ch c)) :
      Next pat.val G neg start c (cont (j,b)) := by
    refine ⟨by show _ ≤ j.val; omega,room,k,set',known',?_,by show _ - j.val < k; omega,sure',have'⟩
    rw [G_]
    have : ¬j = start := fun eq => by rw [eq] at up; omega
    simp [this]
  cases member (txt (pat.val.drop i.val)) with
  | range low high rest =>
    intro G_ went less
    obtain ⟨j,rfl,up,room,rfl⟩ := went
    refine go up room G_ (fun h => by rw [sure h]; rfl) ?_
    cases known with
    | true => rw [ite_eq_left rfl,holds_append,have_]; simp [holds]
    | false => rw [ite_eq_right (by simp),← have_,sure rfl]; rfl
  | several more rest =>
    intro G_ went less
    obtain ⟨j,rfl,up,room,rfl⟩ := went
    refine go up room G_ (fun h => by rw [sure h]; rfl) ?_
    cases known with
    | true => rw [ite_eq_left rfl,holds_append,have_]
    | false => rw [ite_eq_right (by simp),← have_,sure rfl]; rfl
  | unknown rest =>
    intro G_ went less
    cases rest with
    | none =>
      rw [show r = _ from went,G_]
      rfl
    | some rest =>
      cases yes : matched with
      | true =>
        simp only [StepAt,yes,ite_true] at went
        obtain ⟨j,rfl,up,room,rfl⟩ := went
        exact go up room G_ (fun _ => rfl) (by rw [← have_,yes])
      | false =>
        have short : rest.length < k := by simp only [left] at less; omega
        have no := group_refuses (neg := neg) (c := ch c) (set := set) (by rw [← have_,yes]) k false rest short
        simp only [StepAt,yes,Bool.false_eq_true,ite_false] at went
        rcases went with rfl | ⟨n,rfl⟩ <;> rw [G_] <;> exact no
  | cut low =>
    intro G_ went less
    dsimp only at G_
    simp only [StepAt] at went
    by_cases yes : (matched || decide (low = ch c)) = true
    · rw [ite_eq_left yes] at went
      subst went
      simp only [Next,ClassRead]
      split
      · rename_i open_
        rw [G_,ite_eq_left]
        rw [open_ch.mpr open_,have_,open_ch.mpr open_] at yes
        cases known with
        | true => simpa using yes
        | false => rw [← open_ch.mpr open_,← have_,sure rfl]; rfl
      · rename_i shut
        rw [G_]
        split
        · exact fun h => shut (open_ch.mp h)
        · rfl
    · rw [ite_eq_right yes] at went
      subst went
      simp only [Next,ClassRead,G_]
      split
      · rename_i open_
        intro eq
        rw [Bool.or_eq_true,not_or,have_] at yes
        rw [← eq] at open_
        simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at open_ yes
        rcases open_ with h | h
        · exact yes.1 h
        · exact yes.2 h.2
      · rfl

theorem loop_read {pat : Slice Std.U8} {c : Std.U8} {neg : Bool} {start : Std.Usize} {fuel : Nat} {m} (within : start.val ≤ pat.val.length)
    (enough : pat.val.length - start.val < fuel) (ran : match_class_loop pat c start neg false start = ok m) :
    ClassRead pat.val (group neg fuel true [] true (txt (pat.val.drop start.val))) c m := by
  unfold match_class_loop at ran
  refine PartialLoop.returns (Going pat.val (group neg fuel true [] true (txt (pat.val.drop start.val))) neg start c) (ClassRead pat.val _ c) (fun s r going ran => ?_) ?_ ran
  · have := going_step going ran
    cases r <;> exact this
  · exact ⟨Nat.le_refl _,within,fuel,[],true,by simp,enough,by simp,rfl⟩

/-- `match_class` on a class: what the Lean linker reads after its bracket, and what Bald answers. -/
theorem class_read {pat : Slice Std.U8} {c : Std.U8} {rest : List Std.U8} {m} (is_ : pat.val = 91#u8::rest) (ran : match_class pat c = ok m) :
      ClassRead pat.val (group ((txt rest).head? == some '!' || (txt rest).head? == some '^') ((txt rest).length+1) true [] true
        (if (txt rest).head? == some '!' || (txt rest).head? == some '^' then (txt rest).tail else txt rest)) c m := by
  unfold match_class at ran
  have first_ : pat.index_usize 0#usize = ok 91#u8 := by simp [Slice.index_usize,is_]
  simp only [first_,get_ok,eq_ok,bind_ok,show massert (91#u8 = 91#u8) = ok () from rfl,show massert True = ok () from rfl] at ran
  have size := pat.property
  have second : pat.val[(1#usize : Std.Usize).val]? = rest.head? := by rw [is_]; cases rest <;> rfl
  have sign : ((txt rest).head? == some '!' || (txt rest).head? == some '^') = (decide (rest.head? = some 33#u8) || decide (rest.head? = some 94#u8)) := by
    have : ∀ (y : Std.U8) (a : Std.U8), (some (ch y) == some (ch a)) = decide (some y = some a) := by
      intro y a
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq,decide_eq_true_eq,Option.some.injEq]
      exact ⟨fun h => UScalar.eq_of_val_eq (by rw [← ch_nat,h,ch_nat]),fun h => h ▸ rfl⟩
    rcases rest with _ | ⟨y,t⟩
    · rfl
    · exact congrArg₂ _ (this y 33#u8) (this y 94#u8)
  rw [second] at ran
  rw [sign]
  generalize neg_ : (decide (rest.head? = some 33#u8) || decide (rest.head? = some 94#u8)) = neg at *
  obtain ⟨b,b_,ran⟩ := PartialLoop.bound ran
  obtain rfl : b = neg := by
    split at b_
    · rename_i h; rw [h] at neg_; simp only [ok.injEq] at b_; rw [← b_,← neg_]; rfl
    · rename_i h; rw [Bool.not_eq_true] at h; rw [h] at neg_; simp only [ok.injEq] at b_; rw [← b_,← neg_]; rfl
  obtain ⟨i,i_,ran⟩ := PartialLoop.bound ran
  have start_ : i.val = 1 + b.toNat := by
    cases b
    · simp at i_; rw [← i_]; rfl
    · obtain ⟨z,plus_,wrap_,v⟩ := Straight.plusSize 1#usize 1#usize (by simp; scalar_tac)
      simp [lift,plus_,wrap_] at i_
      rw [← i_,v]; rfl
  have some_ : b = true → rest ≠ [] := by rintro rfl rfl; simp at neg_
  have within : i.val ≤ pat.val.length := by
    rw [start_,is_]
    cases b
    · simp
    · have := List.length_pos_iff.mpr (some_ rfl); simp; omega
  have left_ : pat.val.drop i.val = if b then rest.tail else rest := by
    rw [start_,is_]; cases b <;> simp
  have := loop_read (fuel := (txt rest).length+1) within (by rw [is_]; simp; omega) ran
  rw [left_] at this
  cases b
  · exact this
  · rw [ite_eq_left rfl] at this ⊢
    rw [← List.map_tail]; exact this

#print axioms class_read
end SymbolClassLoop
