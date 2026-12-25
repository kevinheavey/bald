import FrameGather

/-! Which output records come from each input section, if every CIE knows the first one that says the same. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather
namespace FrameShare

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type}

/-- For each CIE of `rs`, the number of FDEs before it, of which `n` are earlier, and its length. -/
def rows : Nat → List Rec → List (Nat × Nat)
  | _, [] => []
  | n, r :: rs => if isFde r then rows (n+1) rs else (n,r.len.val) :: rows n rs

def fdeCount (rs : List Rec) : Nat := (rs.filter isFde).length
def fdeBytes (rs : List Rec) : Nat := bytes (rs.filter isFde)

/-- The numbers of the CIEs from `m` that `mine` says are first, of `n`. -/
def first (mine : Nat → Bool) (m n : Nat) : List Nat := (List.range' m n).filter mine

/-- The bytes of those among `rs`. -/
def firstBytes (mine : Nat → Bool) : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | m, r :: rs => (if mine m then r.2 else 0) + firstBytes mine (m+1) rs

theorem first_succ (mine : Nat → Bool) (m n : Nat) : first mine m (n+1) = (if mine m then [m] else []) ++ first mine (m+1) n := by
  unfold first; rw [List.range'_succ,List.filter_cons]; split <;> simp

theorem first_push (mine : Nat → Bool) (n : Nat) : first mine 0 (n+1) = first mine 0 n ++ (if mine n then [n] else []) := by
  unfold first; rw [List.range'_concat,List.filter_append]; simp [List.filter_cons]

/-- The first ones below `o` lead. -/
theorem first_split (mine : Nat → Bool) (n o : Nat) (h : o ≤ n) (i : Nat) (hi : i < (first mine 0 n).length) :
    (first mine 0 n)[i] < o ↔ i < (first mine 0 o).length := by
  have cut : first mine 0 n = first mine 0 o ++ first mine o (n-o) := by
    unfold first
    rw [← List.filter_append]
    have := List.range'_append (s := 0) (m := o) (n := n-o) (step := 1)
    rw [Nat.one_mul,Nat.zero_add,Nat.add_sub_cancel' h] at this
    rw [this]
  simp only [cut] at hi ⊢
  rw [List.getElem_append]
  split
  · rename_i lt
    have m := List.getElem_mem lt
    unfold first at m
    have low : (first mine 0 o)[i] < o := by have := (List.mem_range'_1.mp (List.mem_filter.mp m).1); unfold first; omega
    exact iff_of_true low lt
  · rename_i ge
    have m := List.getElem_mem (l := first mine o (n-o)) (n := i-(first mine 0 o).length) (by rw [List.length_append] at hi; omega)
    unfold first at m ⊢
    have := (List.mem_range'_1.mp (List.mem_filter.mp m).1)
    unfold first at ge
    omega

variable [DecidableEq K]

/-- What the items `its` add to the output. -/
def adds : List (Item K × Nat) → List (Item K) → List (Item K × Nat)
  | _, [] => []
  | out, x :: xs => (if isFde x.record then [(x,(owner out x.key).getD 0)] else if (owner out x.key).isSome then [] else [(x,out.length)]) ++
      adds (place out x) xs

theorem place_adds (out : List (Item K × Nat)) (x : Item K) : place out x =
    out ++ if isFde x.record then [(x,(owner out x.key).getD 0)] else if (owner out x.key).isSome then [] else [(x,out.length)] := by
  unfold place; split
  · rfl
  · split <;> simp

theorem fold_adds : ∀ (its : List (Item K)) (out : List (Item K × Nat)), its.foldl place out = out ++ adds out its
  | [], out => by simp [adds]
  | x :: xs, out => by rw [List.foldl_cons,fold_adds xs,adds,← List.append_assoc,← place_adds]

theorem owner_more {out : List (Item K × Nat)} {k : K} {i : Nat} (h : owner out k = some i) : ∀ more, owner (out ++ more) k = some i
  | [] => by simpa using h
  | e :: more => by
    have step : owner (out ++ [e]) k = some i := by rw [owner_append,h]
    simpa using owner_more step more

/-- One more record can only make its own key known. -/
theorem known_place (out : List (Item K × Nat)) (x : Item K) (k : K) :
    (owner (place out x) k).isSome ↔ (owner out k).isSome ∨ (isFde x.record = false ∧ k = x.key) := by
  unfold place
  by_cases f : isFde x.record = true
  · rw [ite_eq_left f,owner_append]; cases owner out k <;> simp [f]
  · rw [ite_eq_right f]
    have f : isFde x.record = false := by simpa using f
    split
    · rename_i there
      constructor
      · exact .inl
      · rintro (h | ⟨_,rfl⟩)
        · exact h
        · exact there
    · rw [owner_append]; cases owner out k <;> simp [f,eq_comm (a := x.key)]

/-- `mine` says which of the CIEs with the keys `ks` are new to the output `out`. The first of them has the number `m`. -/
def New (mine : Nat → Bool) (out : List (Item K × Nat)) (m : Nat) (ks : List K) : Prop :=
  ∀ j k, ks[j]? = some k → (mine (m+j) = true ↔ (owner out k).isSome = false ∧ k ∉ ks.take j)

theorem New.fde {mine : Nat → Bool} {out : List (Item K × Nat)} {m : Nat} {ks : List K} (h : New mine out m ks) {x : Item K}
    (f : isFde x.record = true) : New mine (place out x) m ks := by
  intro j k at_
  have := known_place out x k
  simp only [f,Bool.true_eq_false,false_and,or_false] at this
  rw [h j k at_,Bool.eq_iff_iff.mpr this]

theorem New.cie {mine : Nat → Bool} {out : List (Item K × Nat)} {m : Nat} {k : K} {ks : List K} (h : New mine out m (k :: ks)) {x : Item K}
    (f : isFde x.record = false) (key : x.key = k) : New mine (place out x) (m+1) ks := by
  intro j k' at_
  have this := known_place out x k'
  have that := h (j+1) k' (by simpa using at_)
  rw [show m+1+j = m+(j+1) by omega,that]
  simp only [f,true_and,key] at this
  simp only [List.take_succ_cons,List.mem_cons,not_or]
  cases a : (owner out k').isSome <;> cases b : (owner (place out x) k').isSome <;> simp_all

theorem New.head {mine : Nat → Bool} {out : List (Item K × Nat)} {m : Nat} {k : K} {ks : List K} (h : New mine out m (k :: ks)) :
    (owner out k).isSome = !mine m := by
  have := h 0 k rfl
  simp only [Nat.add_zero,List.take_zero,List.not_mem_nil,not_false_eq_true,and_true] at this
  cases a : mine m <;> cases b : (owner out k).isSome <;> simp_all

omit [DecidableEq K] in
/-- The step of `items`. -/
theorem items_cons {s : InputSectionId} {met : List K} {r : Rec} {rs : List Rec} {ks : List K} {its : List (Item K)}
    (h : items s met (r :: rs) ks = some its) :
    (isFde r = true ∧ ∃ k rest, met[r.payload.val]? = some k ∧ items s met rs ks = some rest ∧ its = ⟨s,r,k⟩ :: rest) ∨
      (isFde r = false ∧ ∃ k ks' rest, ks = k :: ks' ∧ items s (met ++ [k]) rs ks' = some rest ∧ its = ⟨s,r,k⟩ :: rest) := by
  unfold items at h
  by_cases f : isFde r = true
  · rw [ite_eq_left f] at h
    split at h
    · rename_i k named
      obtain ⟨rest,is,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inl ⟨f,k,rest,named,is,rfl⟩
    · cases h
  · rw [ite_eq_right f] at h
    cases ks with
    | nil => cases h
    | cons k ks =>
      obtain ⟨rest,is,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨by simpa using f,k,ks,rest,rfl,is,rfl⟩

def lengths (out : List (Item K × Nat)) : Nat := (out.map (·.1.record.len.val)).sum

omit [DecidableEq K] in
theorem lengths_append (a b : List (Item K × Nat)) : lengths (a ++ b) = lengths a+lengths b := by simp [lengths]

/-- **How much a section adds, and which keys the output has then.** -/
theorem section_size (mine : Nat → Bool) (s : InputSectionId) : ∀ (rs : List Rec) (ks met : List K) (its : List (Item K)) (out : List (Item K × Nat)) (m c : Nat),
    items s met rs ks = some its → (rows c rs).length = ks.length → New mine out m ks →
    (adds out its).length = fdeCount rs+(first mine m ks.length).length ∧
      lengths (adds out its) = fdeBytes rs+firstBytes mine m (rows c rs) ∧
      ((adds out its).filter fun x => isFde x.1.record).length = fdeCount rs ∧
      ∀ k, (owner (its.foldl place out) k).isSome ↔ (owner out k).isSome ∨ k ∈ ks := by
  intro rs
  induction rs with
  | nil =>
    intro ks met its out m c is len _
    cases is
    have : ks = [] := List.length_eq_zero_iff.mp (by simpa [rows] using len.symm)
    subst this
    simp [adds,fdeCount,first,lengths,fdeBytes,bytes,firstBytes,rows]
  | cons r rs ih =>
    intro ks met its out m c is len new
    rcases items_cons is with ⟨f,k,rest,_,is',rfl⟩ | ⟨f,k,ks',rest,rfl,is',rfl⟩
    · simp only [rows,f,ite_true] at len ⊢
      obtain ⟨a,b,d,e⟩ := ih ks met rest (place out ⟨s,r,k⟩) m (c+1) is' len (new.fde f)
      refine ⟨?_,?_,?_,fun k' => ?_⟩
      · rw [adds]; simp only [f,ite_true,List.length_append,a]; simp [fdeCount,f]; omega
      · rw [adds,lengths_append,b]; simp [f,lengths,fdeBytes,bytes]; omega
      · rw [adds]; simp only [f,ite_true,List.filter_append,List.length_append,d]; simp [fdeCount,f]; omega
      · rw [List.foldl_cons,e,known_place]; simp [f]
    · have off : rows c (r :: rs) = (c,r.len.val) :: rows c rs := by simp [rows,f]
      rw [off] at len ⊢
      obtain ⟨a,b,d,e⟩ := ih ks' _ rest (place out ⟨s,r,k⟩) (m+1) c is' (by simpa using len) (new.cie f rfl)
      have head := new.head
      refine ⟨?_,?_,?_,fun k' => ?_⟩
      · rw [adds,List.length_cons,first_succ]
        simp only [f,Bool.false_eq_true,ite_false,List.length_append,a,head]
        cases mine m <;> simp [fdeCount,f]; omega
      · rw [adds,lengths_append,b,firstBytes]
        simp only [f,Bool.false_eq_true,ite_false,head]
        cases mine m <;> simp [lengths,fdeBytes,f]; omega
      · rw [adds]
        simp only [f,Bool.false_eq_true,ite_false,List.filter_append,List.length_append,d,head]
        cases mine m <;> simp [fdeCount,f]
      · rw [List.foldl_cons,e,known_place]; simp [f,or_assoc]

/-- **Where the output has the first CIE of a kind.** -/
theorem section_place (mine : Nat → Bool) (s : InputSectionId) : ∀ (rs : List Rec) (ks met : List K) (its : List (Item K)) (out : List (Item K × Nat)) (m c : Nat),
    items s met rs ks = some its → (rows c rs).length = ks.length → New mine out m ks → ∀ (j : Nat) (k : K), ks[j]? = some k → mine (m+j) = true →
    ∃ row p, (rows c rs)[j]? = some row ∧ owner (its.foldl place out) k = some p ∧ p+c = out.length+row.1+(first mine m j).length := by
  intro rs
  induction rs with
  | nil =>
    intro ks met its out m c is len _ j k at_
    have : ks = [] := List.length_eq_zero_iff.mp (by simpa [rows] using len.symm)
    subst this; simp at at_
  | cons r rs ih =>
    intro ks met its out m c is len new j k at_ own
    rcases items_cons is with ⟨f,k',rest,_,is',rfl⟩ | ⟨f,k',ks',rest,rfl,is',rfl⟩
    · simp only [rows,f,ite_true] at len ⊢
      obtain ⟨row,p,a,b,d⟩ := ih ks met rest (place out ⟨s,r,k'⟩) m (c+1) is' len (new.fde f) j k at_ own
      refine ⟨row,p,a,b,?_⟩
      rw [place_adds] at d; simp [f] at d; omega
    · have off : rows c (r :: rs) = (c,r.len.val) :: rows c rs := by simp [rows,f]
      rw [off] at len ⊢
      have head := new.head
      cases j with
      | zero =>
        obtain rfl : k' = k := by simpa using at_
        rw [Nat.add_zero] at own
        have fresh : owner out k' = none := by simpa [own] using head
        have : owner (place out ⟨s,r,k'⟩) k' = some out.length := by
          rw [place_adds]; simp only [f,fresh,Bool.false_eq_true,ite_false,Option.isSome_none]; rw [owner_append,fresh]; simp [f]
        refine ⟨_,out.length,rfl,?_,by simp [first]⟩
        rw [List.foldl_cons,fold_adds]; exact owner_more this _
      | succ j =>
        obtain ⟨row,p,a,b,d⟩ := ih ks' _ rest (place out ⟨s,r,k'⟩) (m+1) c is' (by simpa using len) (new.cie f rfl) j k (by simpa using at_)
          (by rw [show m+1+j = m+(j+1) by omega]; exact own)
        refine ⟨row,p,by simpa using a,b,?_⟩
        rw [place_adds] at d
        rw [first_succ]
        cases h : mine m <;> simp [f,head,h] at d ⊢ <;> omega

end FrameShare
