import MachoLoadMixed
import MachoLoadAll
import MachoLoadTwins
import MachoLoadTraced

/-! What becomes of the names and first definitions of archive members if some members are gone. -/
open CoreLink MachoLink
open MachoLoadRun
open MachoNameTable (firsts firsts_nodup mem_firsts)
namespace MachoLoadLeft

def named (c : Candidate) : List String := c.summary.offers.toList.map (·.name)

/-- Those that are left, each with its former number. -/
def kept (z : List Candidate) (gone : Nat → Bool) : List (Candidate × Nat) := z.zipIdx.filter fun x => !gone x.2

/-- The same for a part of the list. -/
theorem find_left {gone : Nat → Bool} {n : String} : ∀ (cs : List (Candidate × Nat)) (k : Nat), (∀ x ∈ cs, gone x.2 = true → n ∉ named x.1) →
    match (cs.flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)).find? (·.1 == n) with
    | none => ((((cs.filter fun x => !gone x.2).map (·.1)).zipIdx k).flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)).find? (·.1 == n) = none
    | some y => ∃ j c, (((cs.filter fun x => !gone x.2).map (·.1)).zipIdx k |>.flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)).find? (·.1 == n) = some (y.1,k+j,y.2.2) ∧
        (cs.filter fun x => !gone x.2)[j]? = some (c,y.2.1)
  | [], _, _ => by simp
  | (c,m) :: cs, k, no => by
    have own (p : Nat) : (c.summary.offers.toList.map fun o => (o.name,p,c.position)).find? (·.1 == n) = if n ∈ named c then some (n,p,c.position) else none := by
      unfold named
      generalize c.summary.offers.toList = os
      induction os with
      | nil => simp
      | cons o os ih =>
        by_cases e : o.name = n
        · simp [e]
        · simp only [List.map_cons,List.find?_cons,show (o.name == n) = false by simpa using e,ih,List.mem_cons,Ne.symm e,false_or]
    rw [List.flatMap_cons,List.find?_append,own]
    by_cases g : gone m = true
    · have out := no (c,m) (by simp) g
      have ih := find_left cs k fun x hx => no x (List.mem_cons_of_mem _ hx)
      rw [ite_eq_right out,List.filter_cons_of_neg (by simpa using g),Option.none_or]
      exact ih
    · have ih := find_left (gone := gone) (n := n) cs (k+1) fun x hx => no x (List.mem_cons_of_mem _ hx)
      rw [List.filter_cons_of_pos (by simpa using g),List.map_cons,List.zipIdx_cons,List.flatMap_cons,List.find?_append,own]
      by_cases here : n ∈ named c
      · simp only [here,ite_true,Option.some_or]
        exact ⟨0,c,rfl,rfl⟩
      · simp only [here,ite_false,Option.none_or]
        generalize (cs.flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)).find? (·.1 == n) = f at ih
        cases f with
        | none => exact ih
        | some y =>
          obtain ⟨j,c',h1,h2⟩ := ih
          exact ⟨j+1,c',by rw [h1]; simp only [Option.some.injEq,Prod.mk.injEq,true_and,and_true]; omega,by simpa using h2⟩

/-! ## Two command lines -/

variable {r r' : Resolved} {e e' z z' : List Candidate}

/-- One name's numbers in both. -/
def Alike (r r' : Resolved) (e e' z z' : List Candidate) (i j : Nat) : Prop := ∃ n, (setting r e z).number n = some i ∧ (setting r' e' z').number n = some j

theorem number_some {n : String} : (∃ i, (setting r e z).number n = some i) ↔ ∃ c ∈ z, n ∈ named c := by
  change (∃ i, (names z).idxOf? n = some i) ↔ _
  have all := mem_firsts (n := n) ((offers z).map (·.1)) []
  rw [List.nil_append] at all
  rw [← Option.isSome_iff_exists,List.isSome_idxOf?,names,all]
  simp only [List.not_mem_nil,false_or,offers,List.mem_map,List.mem_flatMap,named,Prod.exists,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨_,_,_,⟨c,m,h,o,ho,e⟩,rfl⟩
    cases e
    exact ⟨c,List.mem_of_getElem? h,o,ho,rfl⟩
  · rintro ⟨c,hc,o,ho,rfl⟩
    obtain ⟨m,hm⟩ := List.getElem?_of_mem hc
    exact ⟨_,_,_,⟨c,m,hm,o,ho,rfl⟩,rfl⟩

theorem number_apart {a b : String} {i : Nat} (x : (setting r e z).number a = some i) (y : (setting r e z).number b = some i) : a = b := fine.apart x y

theorem twin {M : Nat → Nat → Prop} (member : ∀ {m k m' k'}, M m k → M m' k' → (m = m' ↔ k = k')) (same : ∀ {m k}, M m k → (file e z m).summary = (file e' z' k).summary)
    (known : ∀ n, (∃ c ∈ z', n ∈ named c) → ∃ c ∈ z, n ∈ named c) : MachoLoadTwins.Twin (setting r e z).w (setting r' e' z').w (Alike r r' e e' z z') M := by
  refine ⟨?_,member,?_,?_⟩
  · rintro i j i' j' ⟨n,a,b⟩ ⟨n',a',b'⟩
    constructor
    · rintro rfl
      cases number_apart a a'
      exact Option.some.inj (b.symm.trans b')
    · rintro rfl
      cases number_apart b b'
      exact Option.some.inj (a.symm.trans a')
  · rintro m k i j mk ⟨n,a,b⟩
    rw [fine.defines m n i a,fine.defines k n j b]
    change (∃ o ∈ (file e z m).summary.offers, _) ↔ ∃ o ∈ (file e' z' k).summary.offers, _
    rw [same mk]
  · intro m k mk
    refine ⟨((file e z m).summary.demands.toList.filterMap fun d => ((setting r e z).asked d).map fun i => (i,(setting r' e' z').asked d)),?_,?_,?_⟩
    · rw [fine.refers m,List.map_filterMap]
      exact List.filterMap_congr fun d _ => by cases (setting r e z).asked d <;> rfl
    · rw [fine.refers k,List.filterMap_filterMap]
      change (file e' z' k).summary.demands.toList.filterMap _ = _
      rw [← same mk]
      refine List.filterMap_congr fun d _ => ?_
      cases a : (setting r e z).asked d with
      | some i => rfl
      | none =>
        cases b : (setting r' e' z').asked d with
        | none => rfl
        | some j =>
          unfold MachoLoadWalk.Setting.asked at a b
          split at b
          · rename_i p
            rw [ite_eq_left p] at a
            obtain ⟨i,hi⟩ := number_some.mpr (known _ (number_some.mp ⟨j,b⟩))
            rw [a] at hi; cases hi
          · cases b
    · intro p hp
      obtain ⟨d,_,hd⟩ := List.mem_filterMap.mp hp
      obtain ⟨i,a,rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only
      unfold MachoLoadWalk.Setting.asked at a ⊢
      split at a
      · rename_i pulls
        rw [ite_eq_left pulls]
        cases b : (setting r' e' z').number d.name with
        | some j => exact ⟨_,a,b⟩
        | none =>
          rintro j ⟨n,a',b'⟩
          cases number_apart a a'
          rw [b] at b'; cases b'
      · cases a

open MachoLoading (World State Task)
open MachoLoadTwins (Same Like Twin)

theorem refers_same {M : Nat → Nat → Prop} {Old : Nat → Prop} (known : ∀ n, (∃ c ∈ z', n ∈ named c) → ∃ c ∈ z, n ∈ named c) :
    ∀ ns : List String, Same (Alike r r' e e' z z') M Old ((ns.filterMap (setting r e z).number).map .refer) ((ns.filterMap (setting r' e' z').number).map .refer)
  | [] => .nil
  | n :: ns => by
    have rest := refers_same (M := M) (Old := Old) known ns
    cases a : (setting r e z).number n with
    | none =>
      cases b : (setting r' e' z').number n with
      | none => rw [List.filterMap_cons_none a,List.filterMap_cons_none b]; exact rest
      | some j =>
        obtain ⟨i,hi⟩ := number_some.mpr (known _ (number_some.mp ⟨j,b⟩))
        rw [a] at hi; cases hi
    | some i =>
      rw [List.filterMap_cons_some a]
      cases b : (setting r' e' z').number n with
      | none =>
        rw [List.filterMap_cons_none b]
        refine .unknown (fun j => ?_) rest
        rintro ⟨n',a',b'⟩
        cases number_apart a a'
        rw [b] at b'; cases b'
      | some j => rw [List.filterMap_cons_some b]; exact .refer ⟨n,a,b⟩ rest

theorem works_same {a b : World} {N M : Nat → Nat → Prop} {Old : Nat → Prop} (t : Twin a b N M) : ∀ {ms ks : List Nat}, List.Forall₂ M ms ks → Same N M Old (ms.flatMap a.work) (ks.flatMap b.work)
  | _, _, .nil => .nil
  | _, _, .cons one rest => (t.work one).append (works_same t rest)

/-! ## The first round, with and without the archives that come later -/

section
variable {z1 z2 : List Candidate}

theorem offers_append : offers (z1 ++ z2) = offers z1 ++ (z2.zipIdx z1.length).flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position) := by
  unfold offers; rw [List.zipIdx_append,List.flatMap_append,Nat.zero_add]

/-- Members and other files of the two command lines. -/
def First (e z1 z2 : List Candidate) (m k : Nat) : Prop := (m = k ∧ k < z1.length) ∨ ∃ q < e.length, m = (z1 ++ z2).length + q ∧ k = z1.length + q

theorem first_file {m k : Nat} (h : First e z1 z2 m k) : file e (z1 ++ z2) m = file e z1 k := by
  rcases h with ⟨rfl,lt⟩ | ⟨q,_,rfl,rfl⟩
  · rw [file_member (z := z1 ++ z2) (by rw [List.getElem?_append_left lt]; exact List.getElem?_eq_getElem lt),file_member (List.getElem?_eq_getElem lt)]
  · rw [file_other,file_other]

theorem firsts_append : ∀ (a b seen : List String), firsts seen (a ++ b) = firsts seen a ++ firsts (seen ++ firsts seen a) b
  | [], b, seen => by simp [firsts]
  | n :: a, b, seen => by
    simp only [List.cons_append,firsts]
    split
    · exact firsts_append a b seen
    · rw [firsts_append a b (seen ++ [n])]; simp

theorem names_append : names (z1 ++ z2) = names z1 ++ firsts (names z1) (z2.flatMap named) := by
  unfold names
  rw [offers_append,List.map_append,firsts_append,List.nil_append]
  congr 2
  have : ∀ (l : List Candidate) (k : Nat), ((l.zipIdx k).flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)).map (·.1) = l.flatMap named := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons c l ih => intro k; rw [List.zipIdx_cons,List.flatMap_cons,List.map_append,ih,List.flatMap_cons]; simp [named]
  exact this z2 _

theorem idx_at {l : List String} {n : String} {j : Nat} (once : l.Nodup) (h : l[j]? = some n) : l.idxOf? n = some j := by
  obtain ⟨a,b,rfl,rfl⟩ : ∃ a b, l = a ++ n :: b ∧ a.length = j := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨l.take j,l.drop (j+1),by rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop],by simp; omega⟩
  refine idx_split fun m => ?_
  rw [List.nodup_append] at once
  exact once.2.2 n m n List.mem_cons_self rfl

theorem names_once (z : List Candidate) : (names z).Nodup := by have := firsts_nodup ((offers z).map (·.1)) [] .nil; rwa [List.nil_append] at this

theorem number_first {n : String} {j : Nat} (h : (setting r' e z1).number n = some j) : (setting r e (z1 ++ z2)).number n = some j ∧ j < (names z1).length := by
  have at_ := idx_get (l := names z1) h
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  exact ⟨idx_at (names_once _) (by rw [names_append,List.getElem?_append_left lt]; exact at_),lt⟩

/-- A name of a member has a first member. -/
theorem found_some {n : String} (h : ∃ c ∈ z, n ∈ named c) : ∃ x, (offers z).find? (·.1 == n) = some x ∧ x.1 = n ∧ x ∈ offers z := by
  obtain ⟨c,hc,hn⟩ := h
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hn
  obtain ⟨m,hm⟩ := List.getElem?_of_mem hc
  obtain ⟨x,found⟩ : ∃ x, (offers z).find? (·.1 == o.name) = some x := Option.isSome_iff_exists.mp (by
    rw [List.find?_isSome]
    exact ⟨(o.name,m,c.position),List.mem_flatMap.mpr ⟨(c,m),List.mk_mem_zipIdx_iff_getElem?.mpr hm,List.mem_map_of_mem ho⟩,by simp⟩)
  exact ⟨x,found,by simpa using List.find?_some found,List.mem_of_find?_eq_some found⟩

/-- The first member that has a name is the same. -/
theorem definer_first (agree : ∀ x ∈ offers z1, provided r x.1 x.2.2 = provided r' x.1 x.2.2) {n : String} {j : Nat} (h : (setting r' e z1).number n = some j) :
    (setting r e (z1 ++ z2)).w.definer j = (setting r' e z1).w.definer j := by
  obtain ⟨x,found,same,mem⟩ := found_some (number_some.mp ⟨j,h⟩)
  rw [MachoLoadMixed.definer_is h found,MachoLoadMixed.definer_is (number_first h).1 (x := x) (by rw [offers_append,List.find?_append,found]; rfl),← same,agree x mem]

theorem known_first (n : String) (h : ∃ c ∈ z1, n ∈ named c) : ∃ c ∈ z1 ++ z2, n ∈ named c := let ⟨c,h,k⟩ := h; ⟨c,List.mem_append_left _ h,k⟩

theorem first_twin : Twin (setting r e (z1 ++ z2)).w (setting r' e z1).w (Alike r r' e e (z1 ++ z2) z1) (First e z1 z2) := by
  refine twin ?_ (fun h => congrArg _ (first_file h)) known_first
  rintro m k m' k' (⟨rfl,a⟩ | ⟨q,a,rfl,rfl⟩) (⟨rfl,b⟩ | ⟨q',b,rfl,rfl⟩) <;> simp only [List.length_append] <;> omega

/-- **The first round is the beginning of a run with all archives.** -/
theorem first_round (agree : ∀ x ∈ offers z1, provided r x.1 x.2.2 = provided r' x.1 x.2.2) {work work' : List MachoLoading.Task}
    (same : Same (Alike r r' e e (z1 ++ z2) z1) (First e z1 z2) (fun _ => False) work work') {s left}
    (ok : (setting r e (z1 ++ z2)).w.walk.go {} ((setting r e (z1 ++ z2)).w.pool (z1 ++ z2).length) work [] = .ok (s,left)) :
    ∃ t rest, (setting r' e z1).w.walk.go {} ((setting r' e z1).w.pool z1.length) work' [] = .ok (t,rest) ∧
      List.Forall₂ (First e z1 z2) s.placed t.placed ∧ List.Forall₂ (First e z1 z2) s.loaded t.loaded := by
  have start_ : Like (setting r e (z1 ++ z2)).w (setting r' e z1).w (Alike r r' e e (z1 ++ z2) z1) (First e z1 z2) (fun _ => False) [] [] [] [] {} ((setting r e (z1 ++ z2)).w.pool (z1 ++ z2).length) {}
      ((setting r' e z1).w.pool z1.length) := by
    refine ⟨fun _ => rfl,fun _ => rfl,fun _ => .inr (.inr rfl),fun h => .inr ?_,fun _ => .inr rfl,fun h => h.elim,fun {m k} mk => ?_,⟨[],[],rfl,rfl,.nil⟩,[],[],rfl,rfl,.nil⟩
    · obtain ⟨n,a,num⟩ := h
      rw [(number_first (r := r) (z2 := z2) num).1] at a
      cases a
      rw [definer_first agree num]
      cases d : (setting r' e z1).w.definer _ with
      | none => exact .inl ⟨rfl,rfl⟩
      | some m => exact .inr ⟨m,m,rfl,rfl,.inl ⟨rfl,definer_able d⟩⟩
    · rw [MachoLoadAll.pool_work,MachoLoadAll.pool_work]
      rcases mk with ⟨rfl,lt⟩ | ⟨q,lt,rfl,rfl⟩
      · right; simp only [List.length_append,lt,ite_true]; exact ⟨ite_eq_left (by omega),trivial⟩
      · left; simp
  obtain ⟨t,rest,run,like⟩ := MachoLoadTwins.twins_go first_twin same start_ ok
  obtain ⟨u,v,a,b,all⟩ := like.placed
  obtain ⟨u',v',a',b',all'⟩ := like.loaded
  refine ⟨t,rest,run,?_,?_⟩
  · rw [a,b]; simpa using all
  · rw [a',b']; simpa using all'

theorem registers_same {M : Nat → Nat → Prop} {Old : Nat → Prop} {N : Nat → Nat → Prop} : ∀ l : List Nat, (∀ i ∈ l, N i i) → Same N M Old (l.map .register) (l.map .register)
  | [], _ => .nil
  | i :: l, h => .register (h i List.mem_cons_self) (registers_same l fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- If no object follows an archive, the first round reads the objects and then goes through the archives. -/
theorem plain_same (roots : List String) : Same (Alike r r' e e (z1 ++ z2) z1) (First e z1 z2) (fun _ => False)
    ((roots.filterMap (setting r e (z1 ++ z2)).number).map .refer ++ ((List.range' (z1 ++ z2).length e.length).flatMap (setting r e (z1 ++ z2)).w.work ++ (List.range (names z1).length).map .register))
    ((roots.filterMap (setting r' e z1).number).map .refer ++ ((List.range' z1.length e.length).flatMap (setting r' e z1).w.work ++ (List.range (names z1).length).map .register)) := by
  refine (refers_same known_first roots).append ((works_same first_twin ?_).append (registers_same _ fun i hi => ?_))
  · rw [List.range'_eq_map_range,List.range'_eq_map_range,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun q hq => .inr ⟨q,List.mem_range.mp hq,rfl,rfl⟩
  · have at_ := idx_at (names_once z1) (List.getElem?_eq_getElem (List.mem_range.mp hi))
    exact ⟨_,(number_first (r' := r') at_).1,at_⟩

theorem member_defines {m : Nat} (lt : m < z1.length) : (setting r e (z1 ++ z2)).w.defines m = (setting r' e z1).w.defines m ∧ ∀ i ∈ (setting r' e z1).w.defines m, ∃ n, (setting r' e z1).number n = some i := by
  constructor
  · change (file e (z1 ++ z2) m).summary.offers.toList.filterMap _ = (file e z1 m).summary.offers.toList.filterMap _
    rw [first_file (.inl ⟨rfl,lt⟩)]
    refine List.filterMap_congr fun o ho => ?_
    obtain ⟨i,hi⟩ : ∃ i, (setting r' e z1).number o.name = some i := number_some.mpr ⟨_,List.getElem_mem lt,by
      rw [file_member (List.getElem?_eq_getElem lt)] at ho; exact List.mem_map_of_mem ho⟩
    exact (number_first (r := r) (z2 := z2) hi).1.trans hi.symm
  · intro i hi
    obtain ⟨o,_,h⟩ := List.mem_filterMap.mp hi
    exact ⟨_,h⟩

/-- On any other line, it goes through the files in the order of the command. -/
theorem order_same (agree : ∀ x ∈ offers z1, provided r x.1 x.2.2 = provided r' x.1 x.2.2) : ∀ (cs : List Candidate) (m k : Nat), m + (MachoLoadMixed.members cs).length ≤ z1.length →
    k + (MachoLoadMixed.objects cs).length ≤ e.length → Same (Alike r r' e e (z1 ++ z2) z1) (First e z1 z2) (fun _ => False)
      ((MachoLoadMixed.order cs m ((z1 ++ z2).length + k)).flatMap ((setting r e (z1 ++ z2)).w.entry fun f => decide ((z1 ++ z2).length ≤ f)))
      ((MachoLoadMixed.order cs m (z1.length + k)).flatMap ((setting r' e z1).w.entry fun f => decide (z1.length ≤ f)))
  | [], _, _, _, _ => .nil
  | c :: cs, m, k, hm, hk => by
    by_cases a : c.always = true
    · simp only [MachoLoadMixed.members,MachoLoadMixed.objects,List.filter_cons,a,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at hm hk
      simp only [MachoLoadMixed.order,a,ite_true,List.flatMap_cons]
      refine .append ?_ (order_same agree cs m (k+1) hm (by unfold MachoLoadMixed.objects; omega))
      simp only [World.entry,Nat.le_add_right,decide_true,ite_true]
      exact first_twin.work (.inr ⟨k,by omega,rfl,rfl⟩)
    · simp only [MachoLoadMixed.members,MachoLoadMixed.objects,List.filter_cons,a,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at hm hk
      simp only [MachoLoadMixed.order,a,Bool.false_eq_true,ite_false,List.flatMap_cons]
      refine .append ?_ (order_same agree cs (m+1) k (by unfold MachoLoadMixed.members; omega) hk)
      have lt : m < z1.length := by omega
      have no1 : ¬ (z1 ++ z2).length ≤ m := by rw [List.length_append]; omega
      have no2 : ¬ z1.length ≤ m := by omega
      simp only [World.entry,no1,no2,decide_false,Bool.false_eq_true,ite_false]
      obtain ⟨eq,some_⟩ := member_defines (r := r) (r' := r') (e := e) (z2 := z2) lt
      have : ((setting r e (z1 ++ z2)).w.defines m).filter (fun i => decide ((setting r e (z1 ++ z2)).w.definer i = some m)) = ((setting r' e z1).w.defines m).filter fun i => decide ((setting r' e z1).w.definer i = some m) := by
        rw [eq]
        refine List.filter_congr fun i hi => ?_
        obtain ⟨n,h⟩ := some_ i hi
        rw [definer_first agree h]
      rw [this]
      refine registers_same _ fun i hi => ?_
      obtain ⟨n,h⟩ := some_ i (List.mem_filter.mp hi).1
      exact ⟨n,(number_first h).1,h⟩
end

#print axioms first_round
end MachoLoadLeft
