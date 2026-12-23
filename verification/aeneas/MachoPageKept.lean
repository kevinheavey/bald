import MachoPageGrow

/-! The chains that dyld follows stay the same when a segment gets more pages. -/
open Aeneas Aeneas.Std Result
namespace MachoPageKept
open MachoPageChains MachoPageRecord MachoPageDirectory MachoPageGrow
set_option linter.unusedSimpArgs false

private theorem inner (a x b : List Std.U8) (p : Nat) (fits : p + 2 ≤ x.length) : half (a ++ x ++ b) (a.length + p) = half x p := by
  unfold half Stub.field
  rw [List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- A list of starts reads the same `far` bytes later. -/
theorem starts_moved {l r : List Std.U8} {stop far : Nat} : ∀ (left p : Nat), stop - p ≤ left →
    (∀ q, p ≤ q → q + 2 ≤ stop → half r (q+far) = half l q) → starts r (stop+far) (p+far) = starts l stop p := by
  intro left
  induction left with
  | zero =>
    intro p small _
    rw [starts.eq_def l,starts.eq_def r,dite_eq_right (by omega),dite_eq_right (by omega)]
  | succ left ih =>
    intro p small same
    rw [starts.eq_def l,starts.eq_def r]
    by_cases fits : p + 2 ≤ stop
    · rw [dite_eq_left (by omega),dite_eq_left fits,same p (Nat.le_refl _) fits,show p+far+2 = p+2+far by omega,
        ih (p+2) (by omega) fun q lo hi => same q (by omega) hi]
    · rw [dite_eq_right (by omega),dite_eq_right fits]

private theorem in_words (a b : List Std.U8) (ws : List Nat) (i : Nat) (h : i < ws.length) (small : ws[i] < 65536) :
    half (a ++ ws.flatMap (wire 2) ++ b) (a.length + 2*i) = ws[i] := by
  rw [inner _ _ _ _ (by rw [flatMap_wire]; omega)]
  have cut : ws.flatMap (wire 2) = (ws.take i).flatMap (wire 2) ++ wire 2 ws[i] ++ (ws.drop (i+1)).flatMap (wire 2) := by
    have parts : ws = ws.take i ++ ws[i] :: ws.drop (i+1) := by rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
    refine (congrArg (List.flatMap (wire 2)) parts).trans ?_
    rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have len : ((ws.take i).flatMap (wire 2)).length = 2*i := by rw [flatMap_wire,List.length_take]; omega
  have := inner ((ws.take i).flatMap (wire 2)) (wire 2 ws[i]) ((ws.drop (i+1)).flatMap (wire 2)) 0 (by simp)
  rw [cut,← len]
  simp only [Nat.add_zero] at this
  rw [this,half,Stub.field,List.drop_zero,List.take_of_length_le (by simp),unsigned_wire]
  exact Nat.mod_eq_of_lt small

/-- In a longer record, the pages from before have the same chains and the new pages have none. The condition holds for every
page that `chains` accepts. -/
theorem pages_kept {old rec a b a' b' : List Std.U8} {n m : Nat} (more : n < m) (few : m < 65536) (is : Longer old n m rec) :
    (∀ page < n, let w := half (a ++ old ++ b) (a.length+22+2*page)
      ¬ (32768 ≤ w ∧ w ≠ 65535 ∧ w % 32768 < n) →
      paged (a' ++ rec ++ b') (a'.length+22) (a'.length+(old.length+2*(m-n))) page = paged (a ++ old ++ b) (a.length+22) (a.length+old.length) page) ∧
    ∀ page, n ≤ page → page < m → paged (a' ++ rec ++ b') (a'.length+22) (a'.length+(old.length+2*(m-n))) page = [] := by
  obtain ⟨ws,count,fits,are,_,rec_⟩ := is
  have h20 : ((old.take 20).drop 4).length = 16 := by rw [List.length_drop,List.length_take]; omega
  have words := flatMap_wire ws 2
  rw [count] at words
  -- The parts of the new record, by what comes before and behind them.
  have start (i : Nat) (h : i < n) (small : ∀ w, ws[i]? = some w → w < 65536) : some (half (a' ++ rec ++ b') (a'.length+22+2*i)) = ws[i]? := by
    have h' : i < ws.length := by omega
    rw [List.getElem?_eq_getElem h']
    have := in_words (a' ++ (wire 4 (old.length + 2*(m-n)) ++ (old.take 20).drop 4 ++ wire 2 m)) ((List.replicate (2*(m-n)) 255#u8 ++
      old.drop (22+2*n)) ++ pad (old.length + 2*(m-n)) ++ b') ws i h' (small _ (List.getElem?_eq_getElem h'))
    simp only [List.length_append,wire_length,h20] at this
    rw [← this,rec_]
    simp only [List.append_assoc]
  have fresh (i : Nat) (lo : n ≤ i) (hi : i < m) : half (a' ++ rec ++ b') (a'.length+22+2*i) = 65535 := by
    have := inner (a' ++ (wire 4 (old.length + 2*(m-n)) ++ (old.take 20).drop 4 ++ wire 2 m) ++ ws.flatMap (wire 2)) (List.replicate (2*(m-n)) 255#u8)
      (old.drop (22+2*n) ++ pad (old.length + 2*(m-n)) ++ b') (2*(i-n)) (by rw [List.length_replicate]; omega)
    simp only [List.length_append,wire_length,h20,words] at this
    have ones : half (List.replicate (2*(m-n)) 255#u8) (2*(i-n)) = 65535 := by
      rw [half,Stub.field,List.drop_replicate,List.take_replicate,show min 2 (2*(m-n)-2*(i-n)) = 2 by omega]; rfl
    rw [ones] at this
    rw [← this,rec_]
    simp only [List.append_assoc]
    congr 1; omega
  have lists (q : Nat) (lo : 22+2*n ≤ q) (hi : q+2 ≤ old.length) : half (a' ++ rec ++ b') (a'.length+(q+2*(m-n))) = half old q := by
    have := inner (a' ++ (wire 4 (old.length + 2*(m-n)) ++ (old.take 20).drop 4 ++ wire 2 m) ++ ws.flatMap (wire 2) ++ List.replicate (2*(m-n)) 255#u8)
      (old.drop (22+2*n)) (pad (old.length + 2*(m-n)) ++ b') (q-(22+2*n)) (by rw [List.length_drop]; omega)
    simp only [List.length_append,wire_length,h20,words,List.length_replicate] at this
    have back : half (old.drop (22+2*n)) (q-(22+2*n)) = half old q := by
      rw [half,half,Stub.field,Stub.field,List.drop_drop]; congr 3; omega
    rw [back] at this
    rw [← this,rec_]
    simp only [List.append_assoc]
    congr 1; omega
  constructor
  · intro page less w okay
    have w_ : w = half old (22+2*page) := by
      have := inner a old b (22+2*page) (by omega)
      rw [← this]; exact congrArg (half _) (Nat.add_assoc ..)
    have shifted := are page less
    rw [← w_] at shifted
    have w' : some (half (a' ++ rec ++ b') (a'.length+22+2*page)) = shift w (m-n) := by
      rw [shifted]
      refine start page less fun x h => ?_
      rw [← shifted,shift] at h
      have : w < 65536 := by
        have (l : List Std.U8) (h : l.length = 2) : Stub.unsigned l < 65536 := by
          match l, h with
          | [x,y], _ => have := x.hBounds; have := y.hBounds; simp only [Stub.unsigned]; scalar_tac
        rw [w_]; exact this _ (by rw [Stub.field,List.length_take,List.length_drop]; omega)
      split_ifs at h <;> (simp at h; omega)
    rw [paged,paged]
    change _ = (if w = 65535 then [] else if w < 32768 then [some w] else starts (a ++ old ++ b) (a.length+old.length) (a.length+22+2*(w%32768)))
    rw [shift] at w'
    by_cases last : w = 65535
    · rw [ite_eq_left (.inl last),last] at w'
      rw [Option.some.inj w']; simp [last]
    by_cases single : w < 32768
    · rw [ite_eq_left (.inr single)] at w'
      rw [Option.some.inj w']; simp only [last,single,ite_true,ite_false]
    rw [ite_eq_right (by omega)] at w'
    split_ifs at w' with room
    have w' := Option.some.inj w'
    simp only [w',last,single,show ¬ w+(m-n) = 65535 by omega,show ¬ w+(m-n) < 32768 by omega,ite_false]
    have far : (w+(m-n))%32768 = w%32768+(m-n) := by omega
    have behind : n ≤ w%32768 := by
      by_contra h; exact okay ⟨by omega,last,by omega⟩
    have one := starts_moved (l := old) (r := a ++ old ++ b) (stop := old.length) (far := a.length) old.length (22+2*(w%32768)) (by omega) fun q lo hi => by
      rw [Nat.add_comm]; exact inner a old b q hi
    have two := starts_moved (l := old) (r := a' ++ rec ++ b') (stop := old.length) (far := a'.length+2*(m-n)) old.length (22+2*(w%32768)) (by omega)
      fun q lo hi => by rw [← lists q (by omega) hi]; congr 1; omega
    rw [far]
    refine Eq.trans ?_ (two.trans (one.symm.trans ?_)) <;> (congr 1 <;> omega)
  · intro page lo hi
    simp only [paged,fresh page lo hi,ite_true]

#print axioms pages_kept

end MachoPageKept
