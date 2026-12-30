import ForLoops
import PeQueueNames
import ParLaws

/-! The fallbacks with a name in common, found by a sorted table (`bald_pe_extract_fresh::rounds`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeRoundsRust
open PeQueueRust (bind_ok same)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Waiting := alloc.collections.btree.set.BTreeSet Std.Usize alloc.alloc.Global
abbrev Alternate := Slice Std.U8 × Std.Usize × Std.Usize

/-- The numbers in the set, in order. -/
def nums (w : Waiting) : List Nat := List.map (fun x : Std.Usize => x.val) w

theorem insert_ok {w w' : Waiting} {x : Std.Usize} {b} (h : alloc.collections.btree.set.BTreeSet.insert core.alloc.AllocatorCloneGlobal core.cmp.OrdUsize w x = ok (b,w'))
    (sorted : (nums w).Pairwise (· < ·)) : (nums w').Pairwise (· < ·) ∧ ∀ y, y ∈ nums w' ↔ y = x.val ∨ y ∈ nums w := by
  unfold alloc.collections.btree.set.BTreeSet.insert at h
  unfold nums at sorted ⊢
  induction w generalizing w' b with
  | nil =>
    simp only [alloc.collections.btree.set.BTreeSet.insert.go] at h
    cases same h
    simp
  | cons a w ih =>
    simp only [alloc.collections.btree.set.BTreeSet.insert.go] at h
    obtain ⟨o,cmp,h⟩ := bind_ok.mp h
    have cmp : o = compare x.val a.val := (same cmp).symm
    subst cmp
    simp only [List.map_cons,List.pairwise_cons,List.mem_map] at sorted
    split at h
    · rename_i lt
      have lt := Nat.compare_eq_lt.mp lt
      cases same h
      refine ⟨?_,by simp⟩
      simp only [List.map_cons,List.pairwise_cons]
      refine ⟨?_,by simpa using sorted⟩
      intro y m
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · exact Nat.lt_trans lt (sorted.1 y (by simpa using m))
    · split at h
      · rename_i eq
        have eq := Nat.compare_eq_eq.mp eq
        cases same h
        refine ⟨by simpa using sorted,fun y => ?_⟩
        simp only [List.map_cons,List.mem_cons]
        constructor
        · exact .inr
        · rintro (rfl | m)
          · exact .inl eq
          · exact m
      · rename_i no no'
        obtain ⟨⟨new,zs⟩,rest,h⟩ := bind_ok.mp h
        cases same h
        obtain ⟨a1,a2⟩ := ih rest (by simpa using sorted.2)
        have gt : a.val < x.val := by
          rcases Nat.lt_trichotomy x.val a.val with c | c | c
          · exact absurd (Nat.compare_eq_lt.mpr c) no
          · exact absurd (Nat.compare_eq_eq.mpr c) no'
          · exact c
        refine ⟨?_,fun y => ?_⟩
        · simp only [List.map_cons,List.pairwise_cons]
          refine ⟨fun y m => ?_,a1⟩
          rcases (a2 y).mp m with rfl | m
          · exact gt
          · exact sorted.1 y (by simpa using m)
        · simp only [List.map_cons,List.mem_cons,a2 y]
          tauto

theorem mem_take {T : Type} {f : T → Bool} {x : T} : ∀ {l : List T}, x ∈ l.takeWhile f → f x = true
  | a::l, m => by
    rw [List.takeWhile_cons] at m
    split at m
    · rename_i on
      rcases List.mem_cons.mp m with rfl | m
      · exact on
      · exact mem_take m
    · cases m

/-- Where the items end that a sorted table has first. -/
theorem partition_ok {P T : Type} {pred : core.ops.function.FnMut P T Bool} {s : Slice T} {p : P} {i : Std.Usize} (h : core.slice.Slice.partition_point pred s p = ok i)
    {below : T → Bool} (call : ∀ x, pred.call_mut p x = ok (below x,p)) (sorted : s.val.Pairwise fun a b => below b = true → below a = true) :
    (∀ x ∈ s.val.take i.val, below x = true) ∧ ∀ x ∈ s.val.drop i.val, below x = false := by
  let cut := (s.val.takeWhile below).length
  have split_ : s.val = s.val.takeWhile below ++ s.val.dropWhile below := (List.takeWhile_append_dropWhile ..).symm
  have none_ : ∀ x ∈ s.val.dropWhile below, below x = false := by
    generalize s.val = l at sorted
    induction l with
    | nil => simp
    | cons a l ih =>
      have sorted := List.pairwise_cons.mp sorted
      intro x m
      by_cases on : below a = true
      · rw [List.dropWhile_cons_of_pos on] at m; exact ih sorted.2 x m
      · rw [List.dropWhile_cons_of_neg on] at m
        rcases List.mem_cons.mp m with rfl | m
        · simpa using on
        · by_contra yes
          exact on (sorted.1 x m (by simpa using yes))
  have within : cut ≤ s.val.length := (List.takeWhile_prefix below).length_le
  obtain ⟨j,run,j_⟩ := Straight.result (core.slice.Slice.partition_point.spec pred s p cut within fun k lt => by
    rw [call]
    congr 2
    have at_ : s.val[k]? = (s.val.takeWhile below ++ s.val.dropWhile below)[k]? := by rw [← split_]
    rw [List.getElem?_eq_getElem lt] at at_
    by_cases c : k < cut
    · rw [List.getElem?_append_left c] at at_
      have m := List.mem_of_getElem? at_.symm
      rw [mem_take m]; simp [c]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt c)] at at_
      have m := List.mem_of_getElem? at_.symm
      rw [none_ _ m]; simp [c])
  rw [run] at h
  cases same h
  have front : s.val.take cut = s.val.takeWhile below := by conv => lhs; rw [split_]; exact List.take_left' rfl
  have back : s.val.drop cut = s.val.dropWhile below := by conv => lhs; rw [split_]; exact List.drop_left' rfl
  rw [j_,front,back]
  exact ⟨fun x m => mem_take m,none_⟩

/-- The order of the table: by name, and then by place. -/
def Below (a b : Std.Usize × Std.Usize) : Prop := a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val ≤ b.2.val

/-- The table has each name with the places of the fallbacks that have it. -/
structure Table (l : List (Nat × Nat)) (t : List (Std.Usize × Std.Usize)) : Prop where
  sorted : t.Pairwise Below
  has : ∀ (n k : Nat), (∃ x ∈ t, x.1.val = n ∧ x.2.val = k) ↔ ∃ p, l[k]? = some p ∧ (p.1 = n ∨ p.2 = n)

def plain (l : List Alternate) : List (Nat × Nat) := l.map fun x => (x.2.1.val,x.2.2.val)

theorem pair_cmp (a b : Std.Usize × Std.Usize) :
    core.tuple.PartialOrdPair.lt core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize a b = ok (decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)) ∧
      core.tuple.PartialOrdPair.le core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize a b = ok (decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val ≤ b.2.val)) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  simp only [core.tuple.PartialOrdPair.lt,core.tuple.PartialOrdPair.le,liftFun2,core.cmp.impls.PartialOrdUsize.partial_cmp,core.cmp.impls.PartialOrdUsize.lt,
    core.cmp.impls.PartialOrdUsize.le]
  rcases Nat.lt_trichotomy a1.val b1.val with e | e | e
  · simp [Nat.compare_eq_lt.mpr e,e]
  · simp [e]
  · simp [Nat.compare_eq_gt.mpr e,show ¬a1.val < b1.val by omega,show ¬a1.val = b1.val by omega]

theorem pair_lt (wide : System.Platform.numBits = 64) (a b : Std.Usize × Std.Usize) :
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).partialOrdInst.lt a b = ok (decide (a.1.val*2^64 + a.2.val < b.1.val*2^64 + b.2.val)) := by
  have us : ∀ x : Std.Usize, x.val < 2^64 := fun x => by have := x.hBounds; simpa [UScalarTy.numBits,wide] using this
  have := us a.2; have := us b.2
  refine (pair_cmp a b).1.trans (congrArg ok (decide_eq_decide.mpr ?_))
  omega

/-- **`by_name`** -/
theorem by_name_ok (wide : System.Platform.numBits = 64) {l : Slice Alternate} {t} (h : bald_pe_extract_fresh.rounds.by_name l = ok t) : Table (plain l.val) t.val := by
  unfold bald_pe_extract_fresh.rounds.by_name at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨t1,ran,h⟩ := bind_ok.mp h
  have whole : ForLoops.numbered (⟨⟨l,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Alternate)) = l.val.zipIdx := by simp [ForLoops.numbered,ForLoops.left]
  let made : List (Alternate × Nat) → List (Nat × Nat) := fun s => s.flatMap fun x => [(x.1.2.1.val,x.2),(x.1.2.2.val,x.2)]
  have ran : t1.val.map (fun x => (x.1.val,x.2.val)) = made l.val.zipIdx := by
    unfold bald_pe_extract_fresh.rounds.by_name_loop at ran
    refine ForLoops.over (rem := ForLoops.numbered) (inv := fun seen (t : alloc.vec.Vec (Std.Usize × Std.Usize)) => t.val.map (fun x => (x.1.val,x.2.val)) = made seen)
      (post := fun t => t.val.map (fun x => (x.1.val,x.2.val)) = made l.val.zipIdx) ran rfl ?_
    rintro seen jt t r cut here run
    unfold bald_pe_extract_fresh.rounds.by_name_loop.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads_numbered _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => by rw [whole] at x; exact x⟩
    | some x =>
      obtain ⟨k,key,a,b⟩ := x
      obtain ⟨t2,one,run⟩ := bind_ok.mp run
      obtain ⟨t3,two,run⟩ := bind_ok.mp run
      cases same run
      exact ⟨_,next,by rw [PartialLoop.pushed _ two,PartialLoop.pushed _ one,List.map_append,List.map_append,here]; simp [made]⟩
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨s1,sort,h⟩ := bind_ok.mp h
  cases same h
  let key : Std.Usize × Std.Usize → Nat := fun x => x.1.val*2^64 + x.2.val
  obtain ⟨out,run,perm,le⟩ := Straight.result (core.slice.Slice.sort_unstable.spec (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) t1.slice (fun a b => decide (key a < key b))
    ⟨fun a b => pair_lt wide a b,fun _ _ => by simp only [decide_eq_true_iff,decide_eq_false_iff_not]; omega,
      fun _ _ _ => by simp only [decide_eq_false_iff_not]; omega⟩)
  rw [run] at sort
  cases same sort
  have us : ∀ x : Std.Usize, x.val < 2^64 := fun x => by have := x.hBounds; simpa [UScalarTy.numBits,wide] using this
  refine ⟨le.imp fun {a b} h => ?_,fun n k => ?_⟩
  · simp only [decide_eq_false_iff_not,key] at h
    have := us a.2; have := us b.2
    unfold Below
    omega
  · have mem : ∀ x : Std.Usize × Std.Usize, x ∈ s1.val ↔ x ∈ t1.val := fun x => perm.mem_iff
    have : (∃ x ∈ s1.val, x.1.val = n ∧ x.2.val = k) ↔ (n,k) ∈ t1.val.map (fun x => (x.1.val,x.2.val)) := by
      simp only [List.mem_map,mem,Prod.mk.injEq]
    change (∃ x ∈ s1.val, x.1.val = n ∧ x.2.val = k) ↔ _
    rw [this,ran]
    simp only [made,List.mem_flatMap,plain,List.getElem?_map,Option.map_eq_some_iff,List.mem_zipIdx_iff_getElem?,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨⟨x,i⟩,at_,h⟩
      dsimp only at at_ h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨_,⟨x,at_,rfl⟩,.inl rfl⟩
      · exact ⟨_,⟨x,at_,rfl⟩,.inr rfl⟩
    · rintro ⟨_,⟨x,at_,rfl⟩,h⟩
      refine ⟨(x,k),at_,?_⟩
      rcases h with rfl | rfl
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩

/-- The places after `set` with this nm wait too. -/
theorem later_ok {l : List (Nat × Nat)} {t : Slice (Std.Usize × Std.Usize)} (table : Table l t.val) {w w' : Waiting} {nm set : Std.Usize}
    (h : bald_pe_extract_fresh.rounds.add_later w t nm set = ok w') (sorted : (nums w).Pairwise (· < ·)) :
    (nums w').Pairwise (· < ·) ∧ (∀ k ∈ nums w', k ∈ nums w ∨ set.val < k) ∧ (∀ k ∈ nums w, k ∈ nums w') ∧
      ∀ k p, l[k]? = some p → (p.1 = nm.val ∨ p.2 = nm.val) → set.val < k → k ∈ nums w' := by
  unfold bald_pe_extract_fresh.rounds.add_later at h
  obtain ⟨i,cut,h⟩ := bind_ok.mp h
  let below : Std.Usize × Std.Usize → Bool := fun x => decide (x.1.val < nm.val ∨ x.1.val = nm.val ∧ x.2.val ≤ set.val)
  obtain ⟨first,last⟩ := partition_ok (below := below) cut (fun x => by
    have := (pair_cmp x (nm,set)).2
    unfold bald_pe_extract_fresh.rounds.add_later.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeUsizeBool
      bald_pe_extract_fresh.rounds.add_later.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeUsizeBool.call_mut
    exact bind_ok.mpr ⟨_,this,rfl⟩) (table.sorted.imp fun {a b} h => by
    unfold Below at h; simp only [below,decide_eq_true_eq]; omega)
  obtain ⟨s1,tail,h⟩ := bind_ok.mp h
  have tail : s1.val = t.val.drop i.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at tail
    split at tail
    · cases same tail; simp [Slice.drop]
    · simp at tail
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  unfold bald_pe_extract_fresh.rounds.add_later_loop at h
  have whole : ForLoops.left (⟨s1,0⟩ : core.slice.iter.Iter (Std.Usize × Std.Usize)) = s1.val := by simp [ForLoops.left]
  refine PartialLoop.returns (fun x => ∃ seen, s1.val = seen ++ ForLoops.left x.1 ∧ (nums x.2).Pairwise (· < ·) ∧ (∀ k ∈ nums x.2, k ∈ nums w ∨ set.val < k) ∧ (∀ k ∈ nums w, k ∈ nums x.2) ∧
      ∀ y ∈ seen, y.1.val = nm.val ∧ y.2.val ∈ nums x.2)
    (fun w' => (nums w').Pairwise (· < ·) ∧ (∀ k ∈ nums w', k ∈ nums w ∨ set.val < k) ∧ (∀ k ∈ nums w, k ∈ nums w') ∧
      ∀ k p, l[k]? = some p → (p.1 = nm.val ∨ p.2 = nm.val) → set.val < k → k ∈ nums w') ?_ ⟨[],whole.symm,sorted,fun _ m => .inl m,fun _ m => m,by simp⟩ h
  rintro ⟨jt,u⟩ r ⟨seen,cut_,so,from_,keep,got⟩ run
  unfold bald_pe_extract_fresh.rounds.add_later_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  dsimp only at cut_ so from_ keep got
  -- Everything with this nm was seen.
  have finish : (∀ y ∈ ForLoops.left jt, y.1.val ≠ nm.val) → ∀ k p, l[k]? = some p → (p.1 = nm.val ∨ p.2 = nm.val) → set.val < k → k ∈ nums u := by
    intro none_ k p at_ n lt
    obtain ⟨x,xm,xn,xk⟩ := (table.has nm.val k).mpr ⟨p,at_,n⟩
    have : x ∈ t.val.take i.val ∨ x ∈ s1.val := by rw [tail]; exact List.mem_append.mp (by rw [List.take_append_drop]; exact xm)
    rcases this with m | m
    · have := first x m
      simp only [below,decide_eq_true_eq] at this
      omega
    · rw [cut_] at m
      rcases List.mem_append.mp m with m | m
      · rw [← xk]; exact (got x m).2
      · exact absurd xn (none_ x m)
  have order : s1.val.Pairwise Below := by rw [tail]; exact table.sorted.sublist (List.drop_sublist ..)
  cases o with
  | none =>
    cases same run
    exact ⟨so,from_,keep,finish (by rw [next]; simp)⟩
  | some x =>
    obtain ⟨other,at_⟩ := x
    dsimp only at next run
    have mine : (other,at_) ∈ s1.val := by rw [cut_,next]; simp
    have after := last _ (by rw [← tail]; exact mine)
    simp only [below,decide_eq_false_iff_not] at after
    change (if (other != nm) = true then ok (done u) else _) = ok r at run
    split at run
    · rename_i differs
      have differs : other.val ≠ nm.val := fun e => by simp [UScalar.eq_of_val_eq e] at differs
      cases same run
      refine ⟨so,from_,keep,finish fun y m e => ?_⟩
      rw [cut_,next] at order
      rw [next] at m
      have rest := List.pairwise_cons.mp (List.pairwise_append.mp order).2.1
      rcases List.mem_cons.mp m with rfl | m
      · exact differs e
      · have := rest.1 y m
        unfold Below at this
        dsimp only at this after
        omega
    · rename_i eq
      have eq : other.val = nm.val := by simp at eq; rw [eq]
      obtain ⟨⟨b,u'⟩,ins,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨so',mem⟩ := insert_ok ins so
      refine ⟨seen ++ [(other,at_)],by rw [cut_,next]; simp,so',fun k m => ?_,fun k m => (mem k).mpr (.inr (keep k m)),fun y m => ?_⟩
      · rcases (mem k).mp m with rfl | m
        · exact .inr (by omega)
        · exact from_ k m
      · rcases List.mem_append.mp m with m | m
        · exact ⟨(got y m).1,(mem _).mpr (.inr (got y m).2)⟩
        · simp only [List.mem_singleton] at m
          subst m
          exact ⟨eq,(mem _).mpr (.inl rfl)⟩

/-- The places before `set` with this name wait. -/
theorem earlier_ok {l : List (Nat × Nat)} {t s1 : Slice (Std.Usize × Std.Usize)} (table : Table l t.val) {w w' : Waiting} {nm set i : Std.Usize}
    (cut : core.slice.Slice.partition_point bald_pe_extract_fresh.rounds.before.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeUsizeBool t nm = ok i) (tail : s1.val = t.val.drop i.val)
    (h : bald_pe_extract_fresh.rounds.before_loop0_loop0_loop0 ⟨s1,0⟩ w set nm = ok w') (sorted : (nums w).Pairwise (· < ·)) :
    (nums w').Pairwise (· < ·) ∧ (∀ k ∈ nums w, k ∈ nums w') ∧
      ∀ k p, l[k]? = some p → (p.1 = nm.val ∨ p.2 = nm.val) → k < set.val → k ∈ nums w' := by
  let below : Std.Usize × Std.Usize → Bool := fun x => decide (x.1.val < nm.val)
  obtain ⟨first,last⟩ := partition_ok (below := below) cut (fun x => by
    unfold bald_pe_extract_fresh.rounds.before.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeUsizeBool
      bald_pe_extract_fresh.rounds.before.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeUsizeBool.call_mut
    rfl) (table.sorted.imp fun {a b} h => by unfold Below at h; simp only [below,decide_eq_true_eq]; omega)
  unfold bald_pe_extract_fresh.rounds.before_loop0_loop0_loop0 at h
  have whole : ForLoops.left (⟨s1,0⟩ : core.slice.iter.Iter (Std.Usize × Std.Usize)) = s1.val := by simp [ForLoops.left]
  refine PartialLoop.returns (fun x => ∃ seen, s1.val = seen ++ ForLoops.left x.1 ∧ (nums x.2).Pairwise (· < ·) ∧ (∀ k ∈ nums w, k ∈ nums x.2) ∧
      ∀ y ∈ seen, y.2.val ∈ nums x.2)
    (fun w' => (nums w').Pairwise (· < ·) ∧ (∀ k ∈ nums w, k ∈ nums w') ∧
      ∀ k p, l[k]? = some p → (p.1 = nm.val ∨ p.2 = nm.val) → k < set.val → k ∈ nums w') ?_ ⟨[],whole.symm,sorted,fun _ m => m,by simp⟩ h
  rintro ⟨jt,u⟩ r ⟨seen,cut_,so,keep,got⟩ run
  unfold bald_pe_extract_fresh.rounds.before_loop0_loop0_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  dsimp only at cut_ so keep got
  have finish : (∀ y ∈ ForLoops.left jt, y.1.val = nm.val → set.val ≤ y.2.val) → ∀ k p, l[k]? = some p → (p.1 = nm.val ∨ p.2 = nm.val) → k < set.val → k ∈ nums u := by
    intro none_ k p at_ n lt
    obtain ⟨x,xm,xn,xk⟩ := (table.has nm.val k).mpr ⟨p,at_,n⟩
    have : x ∈ t.val.take i.val ∨ x ∈ s1.val := by rw [tail]; exact List.mem_append.mp (by rw [List.take_append_drop]; exact xm)
    rcases this with m | m
    · have := first x m
      simp only [below,decide_eq_true_eq] at this
      omega
    · rw [cut_] at m
      rcases List.mem_append.mp m with m | m
      · rw [← xk]; exact got x m
      · have := none_ x m xn; omega
  have order : s1.val.Pairwise Below := by rw [tail]; exact table.sorted.sublist (List.drop_sublist ..)
  cases o with
  | none =>
    cases same run
    exact ⟨so,keep,finish (by rw [next]; simp)⟩
  | some x =>
    obtain ⟨other,at_⟩ := x
    dsimp only at next run
    have mine : (other,at_) ∈ s1.val := by rw [cut_,next]; simp
    have after := last _ (by rw [← tail]; exact mine)
    simp only [below,decide_eq_false_iff_not] at after
    rw [cut_,next] at order
    have rest := List.pairwise_cons.mp (List.pairwise_append.mp order).2.1
    change (if (other != nm) = true then ok (done u) else _) = ok r at run
    split at run
    · rename_i differs
      have differs : other.val ≠ nm.val := fun e => by simp [UScalar.eq_of_val_eq e] at differs
      cases same run
      refine ⟨so,keep,finish fun y m e => ?_⟩
      rw [next] at m
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd e differs
      · have := rest.1 y m
        unfold Below at this
        dsimp only at this
        omega
    · rename_i eq
      have eq : other.val = nm.val := by simp at eq; rw [eq]
      split at run
      · rename_i far
        have far : set.val ≤ at_.val := by simpa using far
        cases same run
        refine ⟨so,keep,finish fun y m e => ?_⟩
        rw [next] at m
        rcases List.mem_cons.mp m with rfl | m
        · exact far
        · have := rest.1 y m
          unfold Below at this
          dsimp only at this
          omega
      · obtain ⟨⟨b,u'⟩,ins,run⟩ := bind_ok.mp run
        cases same run
        obtain ⟨so',mem⟩ := insert_ok ins so
        refine ⟨seen ++ [(other,at_)],by rw [cut_,next]; simp,so',fun k m => (mem k).mpr (.inr (keep k m)),fun y m => ?_⟩
        rcases List.mem_append.mp m with m | m
        · exact (mem _).mpr (.inr (got y m))
        · simp only [List.mem_singleton] at m
          subst m
          exact (mem _).mpr (.inl rfl)
#print axioms earlier_ok

end PeRoundsRust
