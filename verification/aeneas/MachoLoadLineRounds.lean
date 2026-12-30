import MachoLoadRounds

/-! Loading archive members in rounds, if an object follows an archive on the command line. The first round reads the files in the order of the command, and registers the names of a member where
it comes. A later one reads the files that are there first. -/
open CoreLink MachoLink
open MachoLoadRun MachoLoadLeft MachoLoadLater MachoLoadRounds
open MachoLoadMixed (members objects order)
open MachoLoading (World State Task)
open MachoLoadTwins (Same)
namespace MachoLoadLineRounds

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

/-! ## The rounds -/

/-- The files in the order of reading. -/
theorem read_files {start r : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} {all : List Candidate} {t : State} (h : MachoLoadMixed.Read start r pools roots rules all t)
    {c : Choosing} {pool : Pool MachoLink.Task} (is : start.walked pools roots rules.lax = .ok (c,pool)) : c.resolved.files.toList.map some = t.loaded.map fun m => (file (objects all) (members all) m).file.toOption := by
  obtain ⟨c',_,is',_,size,files⟩ := h.loaded
  rw [is] at is'
  cases is'
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map,List.getElem?_map,Array.getElem?_toList]
  cases at_ : t.loaded[k]? with
  | some m => obtain ⟨f,is,h⟩ := files k m at_; rw [h]; simp [is,Except.toOption]
  | none => rw [Array.getElem?_eq_none (by rw [size]; exact List.getElem?_eq_none_iff.mp at_)]; rfl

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

/-- **Loading in rounds is loading at once, on any command line.** `cs1` are the files of the first round in the order of the command, and `cs2` what new archives have. `start2` knows more libraries than
`start1`, but none of them comes before a member of `cs1`. `c1` and `c2` are what the Lean linker chooses without and with `cs2`. A run that begins with the files of the first round (`e'`) and goes on with the members that
are left reads the same files after them, in the same order (`new`). So it doesn't matter for the choice between definitions. `run_walked` says how the image follows. -/
theorem round_by_line {start1 start2 r1 ra : Resolved} {cs1 cs2 : List Candidate} {pools1 pools2 : List (List Candidate)} {roots : List String} {rules : Rules} (few : rules.overrides = false)
    (line : rules.byPlace = true) (split1 : pools1.flatten.zipIdx.map (fun (c,place) => { c with place }) = cs1) (split2 : pools2.flatten.zipIdx.map (fun (c,place) => { c with place }) = cs1 ++ cs2)
    (h2 : ∀ c ∈ cs2, c.always = false) (sorted : (offers (members cs1 ++ cs2)).Pairwise fun a b => a.2.2 ≤ b.2.2)
    (new1 : start1.table = {}) (none1 : start1.files = #[]) (new2 : start2.table = {}) (none2 : start2.files = #[]) (agree : ∀ x ∈ offers (members cs1), provided start2 x.1 x.2.2 = provided start1 x.1 x.2.2)
    (ok1 : Resolved.run start1 pools1 roots rules = .ok r1) (ok2 : Resolved.run start2 pools2 roots rules = .ok ra) :
    ∃ placed : List Nat, r1.files.toList.map some = placed.map (fun m => (file (objects cs1) (members cs1) m).file.toOption) ∧
      ∀ {e' : List Candidate} {pools3 : List (List Candidate)} {rb : Resolved}, Begins (objects cs1) (members cs1) placed e' →
        pools3.flatten.zipIdx.map (fun (c,place) => { c with place }) = e' ++ (rest (members cs1) (fun m => decide (m ∈ placed)) ++ cs2) → Resolved.run start2 pools3 roots rules = .ok rb →
        ∀ {c1 c2 c3 : Choosing} {p1 p2 p3 : Pool MachoLink.Task}, start1.walked pools1 roots rules.lax = .ok (c1,p1) → start2.walked pools2 roots rules.lax = .ok (c2,p2) → start2.walked pools3 roots rules.lax = .ok (c3,p3) →
        ∃ new, c2.resolved.files.toList.map some = c1.resolved.files.toList.map some ++ new ∧ c3.resolved.files.toList.map some = e'.map (·.file.toOption) ++ new := by
  let e := objects cs1
  let z1 := members cs1
  obtain ⟨m2,o2,ord2⟩ := only_members h2
  have mem2 : members (cs1 ++ cs2) = z1 ++ cs2 := by rw [members_append,m2]
  have obj2 : objects (cs1 ++ cs2) = e := by rw [objects_append,o2,List.append_nil]
  have sorted1 : (offers z1).Pairwise fun a b => a.2.2 ≤ b.2.2 := by rw [offers_append] at sorted; exact (List.pairwise_append.mp sorted).1
  obtain ⟨t1,_,run1,read1⟩ := MachoLoadMixed.run_is few line split1 sorted1 new1 none1 ok1
  obtain ⟨t,_,run2,read2⟩ := MachoLoadMixed.run_is few line split2 (by rw [mem2]; exact sorted) new2 none2 ok2
  have files2 := fun {c pool} => read_files read2 (c := c) (pool := pool)
  rw [mem2,obj2] at run2 files2
  -- One run with all archives begins with the first round.
  rw [order_append,ord2,List.flatMap_append,← List.append_assoc,MachoLoading.go_append rfl] at run2
  obtain ⟨⟨s,left⟩,run2,more⟩ := bind_ok.mp run2
  rw [Nat.zero_add] at more
  have front := (refers_same known_first roots).append (order_same (r := start2) (r' := start1) (e := e) (z1 := z1) (z2 := cs2) agree cs1 0 0 (by simp [z1]) (by simp [e]))
  obtain ⟨t1',_,run1',placed,loaded⟩ := first_round agree front run2
  have run1' := run1.symm.trans run1'
  cases run1'
  let a := setting start2 e (z1 ++ cs2)
  have perm := MachoLoadMixed.order_perm cs1 0 (z1 ++ cs2).length
  have in_order (m : Nat) : m ∈ order cs1 0 (z1 ++ cs2).length ↔ m < z1.length ∨ m ∈ others e (z1 ++ cs2) := by
    rw [perm.mem_iff,List.mem_append,List.mem_range'_1]
    unfold others
    exact or_congr_left ⟨fun h => by have := h.2; simpa [z1] using this,fun h => ⟨Nat.zero_le _,by simpa [z1] using h⟩⟩
  have others_le {m : Nat} (h : m ∈ others e (z1 ++ cs2)) : (z1 ++ cs2).length ≤ m := (List.mem_range'_1.mp h).1
  have high (m : Nat) : (m ∈ order cs1 0 (z1 ++ cs2).length ∧ (z1 ++ cs2).length ≤ m) ↔ m ∈ others e (z1 ++ cs2) := by
    rw [in_order]
    refine ⟨fun ⟨h,le⟩ => h.resolve_left fun h => ?_,fun h => ⟨.inr h,others_le h⟩⟩
    rw [List.length_append] at le; omega
  obtain ⟨en1,en2,en3,en4⟩ := entries (w := a.w) (len := (z1 ++ cs2).length) (ord := order cs1 0 (z1 ++ cs2).length)
  have first := MachoLoadTraced.round_leaves (files := others e (z1 ++ cs2)) (wants := roots.filterMap a.number) (names_ := offered a.w z1.length) (fun _ => others_le)
    (fun i => by
      rw [List.mem_append,en1 i]
      refine or_congr (by simp [a]) (exists_congr fun m => ?_)
      rw [← and_assoc,high m])
    (fun m => by rw [List.mem_append,en2 m,high m]; simp) (fun m => by rw [List.mem_append,en3 m,high m]; simp)
    (fun i => by
      rw [List.mem_append,en4 i,offered_iff]
      constructor
      · rintro (h | ⟨m,h,lt,k⟩)
        · simp at h
        · exact ⟨m,((in_order m).mp h).resolve_right fun h => by have := others_le h; omega,k⟩
      · rintro ⟨m,lt,k⟩; exact .inr ⟨m,(in_order m).mpr (.inl lt),by rw [List.length_append]; omega,k⟩) run2
  have low := offered_low (r := start2) (e := e) (z := z1 ++ cs2) (z1 := z1) ⟨cs2,rfl⟩
  have few_ : ∀ m < (z1 ++ cs2).length, Gone s m = true → m < z1.length := fun m lt h => loaded_low first low m lt (by simpa using h)
  have whole := kept_append few_
  obtain ⟨l,lperm,_,files1⟩ := read1.files
  refine ⟨l,files1,fun {e' pools3 rb} begins split3 ok3 {c1 c2 c3 _ _ _} ch1 ch2 ch3 => ?_⟩
  have there : rest z1 (fun m => decide (m ∈ l)) = rest z1 (Gone s) := same_rest fun m lt => (same_members placed m lt).trans lperm.mem_iff.symm
  rw [show rest (members cs1) (fun m => decide (m ∈ l)) = rest z1 (Gone s) from there,← whole] at split3
  have stand : Stand e (z1 ++ cs2) s.placed e' := fun x => by
    rw [begins.2 x]
    have side : (∃ m ∈ s.placed, (file e (z1 ++ cs2) m).summary = x) ↔ ∃ c ∈ s.placed.map (file e (z1 ++ cs2)), c.summary = x := by simp
    rw [side,same_files first_file placed]
    simp only [lperm.mem_iff,List.mem_map,exists_exists_and_eq_and]
    rfl
  have hz : ∀ c ∈ z1 ++ cs2, c.always = false := fun c hc => (List.mem_append.mp hc).elim (fun h => by simpa using (List.mem_filter.mp h).2) (h2 c)
  let z := rest (z1 ++ cs2) (Gone s)
  have part := rest_part (z1 ++ cs2) (Gone s)
  obtain ⟨m3,o3,ord3⟩ := only_objects begins.1
  obtain ⟨m4,o4,ord4⟩ := only_members (z := z) fun c hc => hz c (part.subset hc)
  have mem3 : members (e' ++ z) = z := by rw [members_append,m3,m4,List.nil_append]
  have obj3 : objects (e' ++ z) = e' := by rw [objects_append,o3,o4,List.append_nil]
  obtain ⟨t3,_,run3,read3⟩ := MachoLoadMixed.run_is few line split3 (by rw [mem3]; exact sorted_part part sorted) new2 none2 ok3
  have files3 := read_files read3 ch3
  rw [mem3,obj3] at run3 files3
  let b := setting start2 e' z
  -- The later run reads the files that are there first, and then registers the names of the members.
  have work_ : (order (e' ++ z) 0 z.length).flatMap (b.w.entry fun f => decide (z.length ≤ f)) = (others e' z).flatMap b.w.work ++
      ((offered b.w (rest z1 (Gone s)).length).map .register ++ (List.range' (rest z1 (Gone s)).length cs2.length).flatMap (b.w.entry fun f => decide (z.length ≤ f))) := by
    have len : z.length = (rest z1 (Gone s)).length + cs2.length := by rw [show z = _ from whole,List.length_append]
    rw [order_append,ord3,m3,ord4,List.flatMap_append]
    congr 1
    · refine List.flatMap_congr fun m hm => ?_
      unfold World.entry; rw [ite_eq_left (by simpa using (List.mem_range'_1.mp hm).1)]
    · rw [show List.range' (0+([] : List Candidate).length) z.length = List.range' 0 ((rest z1 (Gone s)).length + cs2.length) by rw [len]; rfl,← List.range'_append_1,List.flatMap_append,Nat.zero_add]
      congr 1
      rw [← List.range_eq_range']
      unfold offered
      rw [List.map_flatMap]
      refine List.flatMap_congr fun m hm => ?_
      have := List.mem_range.mp hm
      unfold World.entry; rw [ite_eq_right (by simp; omega)]
  rw [show (setting start2 e' z) = b from rfl,work_] at run3
  have tails := line_tail (e' := e') first few_ cs2.length 0 (Nat.zero_add _)
  have jlow := offered_low (r := start2) (e := e') (z := z) (z1 := rest z1 (Gone s)) ⟨cs2,whole⟩
  have jmost := offered_most (r := start2) (e := e') (z1 := rest z1 (Gone s)) (z2 := cs2)
  rw [← whole] at jmost
  obtain ⟨_,new,new',h,h',all⟩ := later_core low offered_most first stand tails more jlow jmost run3
  refine ⟨new.map fun m => (file e (z1 ++ cs2) m).file.toOption,?_,?_⟩
  · rw [files2 ch2,read_files read1 ch1,h,List.map_append]
    congr 1
    have := congrArg (List.map fun c : Candidate => c.file.toOption) (same_files first_file loaded)
    rw [List.map_map,List.map_map] at this; exact this
  · rw [files3,h',List.map_append]
    congr 1
    · have := congrArg (List.map fun c : Candidate => c.file.toOption) (others_are (e := e') (z := z))
      rw [List.map_map] at this; exact this
    · have := congrArg (List.map fun c : Candidate => c.file.toOption) (same_files (e := e) (e' := e') (fun h => (later_file h).1) all)
      rw [List.map_map,List.map_map] at this; exact this.symm

#print axioms round_by_line


end MachoLoadLineRounds
