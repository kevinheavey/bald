import MachoLoadLater

/-! What the two ways of registering names do with one more round: on a command line on which no object follows an archive, all names are registered after the objects are read. On any other line, those of
a member are registered where it comes. -/
open CoreLink MachoLink
open MachoLoadRun MachoLoadLeft MachoLoadLater
open MachoLoadMixed (members objects order)
open MachoLoading (World State Task)
open MachoLoadTwins (Same)
namespace MachoLoadTails

/-! ## Command lines -/

theorem members_append (a b : List Candidate) : members (a ++ b) = members a ++ members b := List.filter_append ..
theorem objects_append (a b : List Candidate) : objects (a ++ b) = objects a ++ objects b := List.filter_append ..

theorem order_append : ∀ (a b : List Candidate) (m k : Nat), order (a ++ b) m k = order a m k ++ order b (m+(members a).length) (k+(objects a).length)
  | [], _, _, _ => rfl
  | c :: a, b, m, k => by
    by_cases h : c.always = true
    · simp only [List.cons_append,order,h,ite_true,order_append a b m (k+1),members,objects,List.filter_cons,Bool.not_true,Bool.false_eq_true,ite_false,List.length_cons]
      congr 3; omega
    · simp only [List.cons_append,order,h,Bool.false_eq_true,ite_false,order_append a b (m+1) k,members,objects,List.filter_cons,Bool.not_false,ite_true,List.length_cons]
      congr 3; omega

/-- A part with archive members only. -/
theorem only_members : ∀ {z : List Candidate}, (∀ c ∈ z, c.always = false) → members z = z ∧ objects z = [] ∧ ∀ m k, order z m k = List.range' m z.length
  | [], _ => ⟨rfl,rfl,fun _ _ => rfl⟩
  | c :: z, h => by
    obtain ⟨a,b,d⟩ := only_members fun x hx => h x (List.mem_cons_of_mem _ hx)
    have c_ := h c List.mem_cons_self
    refine ⟨?_,?_,fun m k => ?_⟩
    · unfold members at a ⊢; simp [c_,a]
    · unfold objects at b ⊢; simp [c_,b]
    · simp [order,c_,d,List.range'_succ]

/-- A part with other files only. -/
theorem only_objects : ∀ {e : List Candidate}, (∀ c ∈ e, c.always = true) → members e = [] ∧ objects e = e ∧ ∀ m k, order e m k = List.range' k e.length
  | [], _ => ⟨rfl,rfl,fun _ _ => rfl⟩
  | c :: e, h => by
    obtain ⟨a,b,d⟩ := only_objects fun x hx => h x (List.mem_cons_of_mem _ hx)
    have c_ := h c List.mem_cons_self
    refine ⟨?_,?_,fun m k => ?_⟩
    · unfold members at a ⊢; simp [c_,a]
    · unfold objects at b ⊢; simp [c_,b]
    · simp [order,c_,d,List.range'_succ]

/-! ## Names that are registered -/

variable {r r' : Resolved} {e e' z z1 z2 : List Candidate}

theorem definer_defines {i m : Nat} (h : (setting r e z).w.definer i = some m) : i < (names z).length ∧ i ∈ (setting r e z).w.defines m := by
  have h' := h
  simp only [setting,Option.bind_eq_some_iff] at h'
  obtain ⟨n,at_,x,found,h'⟩ := h'
  split at h'
  · cases h'
  · cases h'
    refine ⟨(List.getElem?_eq_some_iff.mp at_).1,(defines_iff (number_iff.mpr at_)).mpr ?_⟩
    have mem := List.mem_of_find?_eq_some found
    have called : x.1 = n := by simpa using List.find?_some found
    simp only [offers,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨⟨c,k⟩,hc,o,ho,rfl⟩ := mem
    rw [file_member (List.mem_zipIdx_iff_getElem?.mp hc)]
    exact List.mem_map.mpr ⟨o,ho,called⟩

/-- The work for files, of which those from the number `len` on are no members. -/
theorem entries {w : World} {len : Nat} {ord : List Nat} :
    (∀ i, .refer i ∈ ord.flatMap (w.entry fun f => decide (len ≤ f)) ↔ ∃ m ∈ ord, len ≤ m ∧ i ∈ w.refers m) ∧
    (∀ m, .start m ∈ ord.flatMap (w.entry fun f => decide (len ≤ f)) ↔ m ∈ ord ∧ len ≤ m) ∧ (∀ m, .finish m ∈ ord.flatMap (w.entry fun f => decide (len ≤ f)) ↔ m ∈ ord ∧ len ≤ m) ∧
    ∀ i, .register i ∈ ord.flatMap (w.entry fun f => decide (len ≤ f)) ↔ ∃ m ∈ ord, m < len ∧ i ∈ w.defines m ∧ w.definer i = some m := by
  refine ⟨fun i => ?_,fun m => ?_,fun m => ?_,fun i => ?_⟩ <;> rw [List.mem_flatMap]
  · refine exists_congr fun m => and_congr_right fun _ => ?_
    unfold World.entry; by_cases h : len ≤ m <;> simp [h,World.work]
  · constructor
    · rintro ⟨k,hk,h⟩
      unfold World.entry at h; by_cases a : len ≤ k <;> simp [a,World.work] at h
      exact h ▸ ⟨hk,a⟩
    · rintro ⟨hm,h⟩; exact ⟨m,hm,by simp [World.entry,h,World.work]⟩
  · constructor
    · rintro ⟨k,hk,h⟩
      unfold World.entry at h; by_cases a : len ≤ k <;> simp [a,World.work] at h
      exact h ▸ ⟨hk,a⟩
    · rintro ⟨hm,h⟩; exact ⟨m,hm,by simp [World.entry,h,World.work]⟩
  · refine exists_congr fun m => and_congr_right fun _ => ?_
    unfold World.entry; by_cases h : len ≤ m <;> simp [h,World.work]; omega

/-! ## The new archives -/

section
variable {files wants names_ : List Nat} {s : State} {left : Pool MachoLoading.Task} (first : MachoLoadTraced.Left (setting r e (z1 ++ z2)).w (z1 ++ z2).length files wants names_ s left)
include first

/-- Both runs register the names for which they would load this member, apart from names that have a definition. -/
theorem offers_tail {m k : Nat} (is : Later (z1 ++ z2) (Gone s) m k) : ∀ (os : List (Offer Claim)),
    (∀ o ∈ os, (∃ i, (setting r e (z1 ++ z2)).number o.name = some i) ∧ ∃ j, (setting r e' (rest (z1 ++ z2) (Gone s))).number o.name = some j) →
    Same (Alike r r e e' (z1 ++ z2) (rest (z1 ++ z2) (Gone s))) (Later (z1 ++ z2) (Gone s)) (fun i => s.defined i = true)
      (((os.filterMap fun o => (setting r e (z1 ++ z2)).number o.name).filter fun i => decide ((setting r e (z1 ++ z2)).w.definer i = some m)).map .register)
      (((os.filterMap fun o => (setting r e' (rest (z1 ++ z2) (Gone s))).number o.name).filter fun j => decide ((setting r e' (rest (z1 ++ z2) (Gone s))).w.definer j = some k)).map .register)
  | [], _ => .nil
  | o :: os, h => by
    have more := offers_tail is os fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨⟨i,x⟩,j,y⟩ := h o List.mem_cons_self
    rw [List.filterMap_cons_some (f := fun o : Offer Claim => (setting r e (z1 ++ z2)).number o.name) x,
      List.filterMap_cons_some (f := fun o : Offer Claim => (setting r e' (rest (z1 ++ z2) (Gone s))).number o.name) y,List.filter_cons,List.filter_cons]
    by_cases d : s.defined i = true
    · by_cases a : (setting r e (z1 ++ z2)).w.definer i = some m <;> by_cases b : (setting r e' (rest (z1 ++ z2) (Gone s))).w.definer j = some k <;>
        simp only [a,b,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,List.map_cons]
      · exact .register ⟨_,x,y⟩ more
      · exact .passed d more
      · exact .again ⟨_,x,y⟩ d more
      · exact more
    · rcases still_same (e' := e') first x y d with ⟨a,b⟩ | ⟨m',k',a,b,later⟩
      · simpa [a,b] using more
      · have := later_apart later is
        by_cases c : m' = m
        · simp only [a,b,c,this.mp c,decide_true,ite_true,List.map_cons]; exact .register ⟨_,x,y⟩ more
        · simpa [a,b,c,mt this.mpr c] using more

theorem line_tail (few : ∀ m < (z1 ++ z2).length, Gone s m = true → m < z1.length) : ∀ (n q : Nat), q + n = z2.length →
    Same (Alike r r e e' (z1 ++ z2) (rest (z1 ++ z2) (Gone s))) (Later (z1 ++ z2) (Gone s)) (fun i => s.defined i = true)
      ((List.range' (z1.length+q) n).flatMap ((setting r e (z1 ++ z2)).w.entry fun f => decide ((z1 ++ z2).length ≤ f)))
      ((List.range' ((rest z1 (Gone s)).length+q) n).flatMap ((setting r e' (rest (z1 ++ z2) (Gone s))).w.entry fun f => decide ((rest (z1 ++ z2) (Gone s)).length ≤ f)))
  | 0, _, _ => .nil
  | n+1, q, h => by
    rw [List.range'_succ,List.range'_succ,List.flatMap_cons,List.flatMap_cons]
    refine .append ?_ (line_tail few n (q+1) (by omega))
    have lt : q < z2.length := by omega
    have is : Later (z1 ++ z2) (Gone s) (z1.length+q) ((rest z1 (Gone s)).length+q) := by
      refine ⟨z2[q],?_⟩
      rw [kept_pairs few,List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,List.getElem?_zipIdx,List.getElem?_eq_getElem lt]; rfl
    obtain ⟨same,m_,k_⟩ := later_file (e := e) (e' := e') is
    have := offers_tail (e' := e') first is (file e (z1 ++ z2) (z1.length+q)).summary.offers.toList fun o ho => by
      have hn : o.name ∈ named (file e (z1 ++ z2) (z1.length+q)) := List.mem_map_of_mem ho
      refine ⟨number_some.mpr ⟨_,?_,hn⟩,number_some.mpr ⟨_,?_,same ▸ hn⟩⟩
      · rw [file_member (List.getElem?_eq_getElem m_)]; exact List.getElem_mem _
      · rw [file_member (List.getElem?_eq_getElem k_)]; exact List.getElem_mem _
    unfold World.entry
    simp only [Nat.not_le.mpr m_,Nat.not_le.mpr k_,decide_false,Bool.false_eq_true,ite_false]
    have there : (setting r e' (rest (z1 ++ z2) (Gone s))).w.defines ((rest z1 (Gone s)).length+q) =
        (file e (z1 ++ z2) (z1.length+q)).summary.offers.toList.filterMap fun o => (setting r e' (rest (z1 ++ z2) (Gone s))).number o.name := by
      rw [same]; rfl
    rw [there]; exact this
end

/-- The names that are registered when these members have been offered. -/
def offered (w : World) (count : Nat) : List Nat := (List.range count).flatMap fun m => (w.defines m).filter fun i => decide (w.definer i = some m)

theorem offered_iff {w : World} {count i : Nat} : i ∈ offered w count ↔ ∃ m < count, i ∈ w.defines m ∧ w.definer i = some m := by
  unfold offered; simp

theorem offered_low (part : ∃ z2, z = z1 ++ z2) : ∀ i ∈ offered (setting r e z).w z1.length, i < (names z1).length := by
  obtain ⟨z2,rfl⟩ := part
  intro i h
  obtain ⟨m,lt,hm,d⟩ := offered_iff.mp h
  have x := number_iff (r := r) (e := e).mpr (List.getElem?_eq_getElem (definer_defines d).1)
  refine (number_low (l := names z1) (names_from z2) x).mpr (mem_names.mpr ⟨z1[m],List.getElem_mem lt,?_⟩)
  have := (defines_iff x).mp hm
  rwa [file_member (z := z1 ++ z2) (c := z1[m]) (by rw [List.getElem?_append_left lt]; exact List.getElem?_eq_getElem lt)] at this

theorem offered_most : ∀ i < (names z1).length, i ∈ offered (setting r e (z1 ++ z2)).w z1.length ∨ (setting r e (z1 ++ z2)).w.definer i = none := by
  intro i lt
  cases d : (setting r e (z1 ++ z2)).w.definer i with
  | none => exact .inr rfl
  | some m =>
    have num := idx_at (names_once z1) (List.getElem?_eq_getElem lt)
    have able := d
    rw [definer_first (r := r) (r' := r) (e := e) (z2 := z2) (fun _ _ => rfl) num] at able
    exact .inl (offered_iff.mpr ⟨m,definer_able able,(definer_defines d).2,d⟩)

#print axioms line_tail
end MachoLoadTails
