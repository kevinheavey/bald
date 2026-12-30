import MachoLinkFunctions

/-! Which fixups a piece of a section has. -/
namespace MachoLink.Read
open CoreLink Std

/-- One round of the search. -/
private def halve (start : Nat → Nat) (p : Nat) (s : Nat × Nat) : Nat × Nat :=
  if s.1+1 < s.2 then if start ((s.1+s.2)/2) ≤ p then ((s.1+s.2)/2,s.2) else (s.1,(s.1+s.2)/2) else s

private theorem search {start : Nat → Nat} {n p : Nat} (rises : ∀ i j, i ≤ j → j < n → start i ≤ start j) : ∀ (l : List Nat) (s : Nat × Nat),
    s.2-s.1 ≤ 2^l.length → s.1 < s.2 → s.2 ≤ n → start s.1 ≤ p → (∀ j, s.2 ≤ j → j < n → p < start j) →
    let r := l.foldl (fun s _ => halve start p s) s
    r.1 < n ∧ start r.1 ≤ p ∧ ∀ j, r.1 < j → j < n → p < start j
  | [], s, near, lt, le, low, high => by
    simp only [List.foldl_nil]
    have : 2^([] : List Nat).length = 1 := rfl
    exact ⟨by omega,low,fun j a b => high j (by omega) b⟩
  | _ :: l, (w,h), near, lt, le, low, high => by
    simp only [List.foldl_cons]
    simp only [List.length_cons,Nat.pow_succ] at near lt le low high
    have pos := Nat.two_pow_pos l.length
    by_cases more : w+1 < h
    · by_cases at_ : start ((w+h)/2) ≤ p
      · have e : halve start p (w,h) = ((w+h)/2,h) := by simp [halve,more,at_]
        rw [e]
        exact search rises l _ (by simp only; omega) (by simp only; omega) le at_ high
      · have e : halve start p (w,h) = (w,(w+h)/2) := by simp [halve,more,at_]
        rw [e]
        exact search rises l _ (by simp only; omega) (by simp only; omega) (by simp only; omega) low
          (fun j a b => Nat.lt_of_lt_of_le (Nat.lt_of_not_le at_) (rises _ j a b))
    · have e : halve start p (w,h) = (w,h) := by simp [halve,more]
      rw [e]
      exact search rises l _ (by simp only; omega) lt le low high

/-- The search finds the last start that is not after a place. -/
theorem lastBefore_is {start : Nat → Nat} {n p : Nat} (rises : ∀ i j, i ≤ j → j < n → start i ≤ start j) (some_ : 0 < n) (first : start 0 ≤ p) :
    lastBefore start n p < n ∧ start (lastBefore start n p) ≤ p ∧ ∀ j, lastBefore start n p < j → j < n → p < start j := by
  have go : ∀ (l : List Nat) (s : Nat × Nat), (forIn (m := Id) l s fun _ s => if s.1+1 < s.2 then
      if start ((s.1+s.2)/2) ≤ p then pure (.yield ((s.1+s.2)/2,s.2)) else pure (.yield (s.1,(s.1+s.2)/2)) else pure (.yield (s.1,s.2))) = l.foldl (fun s _ => halve start p s) s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih =>
      intro s
      rw [List.forIn_cons,List.foldl_cons,← ih]
      unfold halve
      split
      · split <;> rfl
      · rfl
  have is : lastBefore start n p = ((List.range' 0 (n.log2+1)).foldl (fun s _ => halve start p s) (0,n)).1 := by
    rw [← go]
    unfold lastBefore
    simp [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run]
    rfl
  rw [is]
  refine search rises _ (0,n) ?_ some_ (Nat.le_refl _) first fun j a b => by simp only at a; omega
  simp only [List.length_range']
  have := Nat.lt_log2_self (n := n)
  omega

/-- Where a tile starts and ends among the others. -/
theorem Tiles.apart {size : Nat} : ∀ {p : Nat} {l : List (Nat × Nat)}, Tiles size p l → (∀ x ∈ l, p ≤ x.1 ∧ x.1+x.2 ≤ size) ∧ l.Pairwise fun x y => x.1+x.2 ≤ y.1
  | p, [], h => ⟨fun _ m => by simp at m,.nil⟩
  | p, x :: l, ⟨at_,rest⟩ => by
    obtain ⟨bounds,apart⟩ := Tiles.apart rest
    have low : p+x.2 ≤ size := by
      cases l with
      | nil => exact Nat.le_of_eq rest
      | cons y l => have := bounds y List.mem_cons_self; omega
    refine ⟨fun y m => ?_,List.pairwise_cons.mpr ⟨fun y m => ?_,apart⟩⟩
    · rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := bounds y m; omega
    · have := bounds y m; omega

/-- The offsets of piece `p`. -/
def Fixup.within (p : Nat × Nat) (x : Fixup) : Bool := p.1 ≤ x.offset && x.offset < p.1+p.2

/-- **A piece has the fixups in its range**, which then count from its start. -/
theorem shared {s : Section} {parts : Array (Nat × Nat)} {out : Array (Array Fixup)} (run : shareFixups s parts = .ok out) (tiles : Tiles s.size 0 parts.toList)
    (wide : ∀ x ∈ s.fixups, 0 < x.kind.width) : out.size = parts.size ∧ ∀ (k : Nat) (fs : Array Fixup) (p : Nat × Nat), out[k]? = some fs → parts[k]? = some p →
      fs.toList = (s.fixups.toList.filter (Fixup.within p)).map fun x => { x with offset := x.offset-p.1 } := by
  have one : ∀ (i j : Nat) (p q : Nat × Nat) (x : Fixup), parts[i]? = some p → parts[j]? = some q → Fixup.within p x = true → Fixup.within q x = true → i = j := by
    intro i j p q x hi hj hp hq
    obtain ⟨li,rfl⟩ := Array.getElem?_eq_some_iff.mp hi
    obtain ⟨lj,rfl⟩ := Array.getElem?_eq_some_iff.mp hj
    simp only [Fixup.within,Bool.and_eq_true,decide_eq_true_eq] at hp hq
    have order := List.pairwise_iff_getElem.mp tiles.apart.2
    rcases Nat.lt_trichotomy i j with lt | e | lt
    · have := order i j (by simpa using li) (by simpa using lj) lt
      simp only [Array.getElem_toList] at this; omega
    · exact e
    · have := order j i (by simpa using lj) (by simpa using li) lt
      simp only [Array.getElem_toList] at this; omega
  have go : ∀ (l done : List Fixup) (now last : Array (Array Fixup)), (∀ x ∈ l, 0 < x.kind.width) → now.size = parts.size →
      (∀ (k : Nat) (fs : Array Fixup) (p : Nat × Nat), now[k]? = some fs → parts[k]? = some p →
        fs.toList = (done.filter (Fixup.within p)).map fun x => { x with offset := x.offset-p.1 }) →
      l.foldlM (init := now) (fun out x => do
        let k := lastBefore (parts[·]!.1) parts.size x.offset
        let (start,size) := parts[k]!
        require (start ≤ x.offset && x.offset+x.kind.width ≤ start+size) s!"relocated field at {x.offset} crosses atoms"
        return out.modify k (·.push { x with offset := x.offset-start })) = .ok last →
      last.size = parts.size ∧ ∀ (k : Nat) (fs : Array Fixup) (p : Nat × Nat), last[k]? = some fs → parts[k]? = some p →
        fs.toList = ((done ++ l).filter (Fixup.within p)).map fun x => { x with offset := x.offset-p.1 } := by
    intro l
    induction l with
    | nil => intro done now last _ size has run; cases run; rw [List.append_nil]; exact ⟨size,has⟩
    | cons x l ih =>
      intro done now last wide size has run
      rw [List.foldlM_cons] at run
      obtain ⟨next,step,run⟩ := bind_ok.mp run
      generalize lastBefore (parts[·]!.1) parts.size x.offset = k at step
      obtain ⟨_,fits,step⟩ := bind_ok.mp step
      have fits := require_ok.mp fits
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
      have fits : parts[k]!.1 ≤ x.offset ∧ x.offset+x.kind.width ≤ parts[k]!.1+parts[k]!.2 := fits
      have step : next = now.modify k (·.push { x with offset := x.offset-parts[k]!.1 }) := (Except.ok.inj step).symm
      have some_ := wide x List.mem_cons_self
      have lt : k < parts.size := by
        by_cases lt : k < parts.size
        · exact lt
        · rw [getElem!_neg parts k lt] at fits
          have : (default : Nat × Nat) = (0,0) := rfl
          rw [this] at fits; simp only at fits; omega
      rw [getElem!_pos parts k lt] at fits step
      subst step
      have inside : Fixup.within parts[k] x = true := by simp only [Fixup.within,Bool.and_eq_true,decide_eq_true_eq]; omega
      have := ih (done ++ [x]) _ last (fun y m => wide y (List.mem_cons_of_mem _ m)) (by simpa using size) (fun j fs p at_ part => ?_) run
      · simpa using this
      rw [Array.getElem?_modify] at at_
      split at at_
      · next e =>
        subst e
        obtain ⟨old,there,rfl⟩ := Option.map_eq_some_iff.mp at_
        have : p = parts[k] := by rw [Array.getElem?_eq_getElem lt] at part; exact (Option.some.inj part).symm
        subst this
        rw [Array.toList_push,has k old _ there part]
        simp [List.filter_append,inside]
      · next ne =>
        have out_ : Fixup.within p x = false := by
          cases w : Fixup.within p x with
          | false => rfl
          | true => exact absurd (one k j _ p x (Array.getElem?_eq_getElem lt) part inside w) ne
        rw [has j fs p at_ part]
        simp [List.filter_append,out_]
  unfold shareFixups at run
  rw [← Array.foldlM_toList] at run
  have := go s.fixups.toList [] _ out (by simpa using wide) (by simp) (fun k fs p at_ _ => by
    rw [Array.getElem?_replicate] at at_
    split at at_
    · cases at_; rfl
    · cases at_) run
  simpa using this

#print axioms shared
end MachoLink.Read
