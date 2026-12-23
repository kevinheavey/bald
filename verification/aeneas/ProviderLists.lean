import ArchiveProviders
import Straight

/-! The members that define each archive symbol. A claim is a symbol ID with the member that defines it, and an
index lists the claims of each ID in member order. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_archive_providers
namespace ProviderLists
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Claim := Nat × Nat

/-- The members that claim an ID, in order. -/
def row (l : List Claim) (id : Nat) : List Nat := (l.filter (·.1 = id)).map (·.2)

/-- The claims of one member. -/
def ones (m : Nat) (ids : List Std.Usize) : List Claim := ids.map (fun i => (i.val,m))

/-- Every member's claims, from member `k` on. -/
def claims : Nat → List (List Std.Usize) → List Claim
  | _,[] => []
  | k,x :: xs => ones k x ++ claims (k + 1) xs

def table {α} (f : Nat → α) (n : Nat) : List α := (List.range n).map f

theorem row_nil (id : Nat) : row [] id = [] := rfl

theorem row_append (a b : List Claim) (id : Nat) : row (a ++ b) id = row a id ++ row b id := by simp [row]

theorem row_snoc (l : List Claim) (id m i : Nat) : row (l ++ [(id,m)]) i = if i = id then row l i ++ [m] else row l i := by
  by_cases h : i = id
  · simp [row,h]
  · simp [row,h,Ne.symm h]

theorem row_le (l : List Claim) (id : Nat) : (row l id).length ≤ l.length := by
  simp [row,List.length_filter_le]

theorem table_set {α} (f : Nat → α) (n id : Nat) (x : α) : (table f n).set id x = table (fun i => if i = id then x else f i) n := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n <;> by_cases e : id = i <;> simp [table,List.getElem?_set,h,e,Ne.symm] <;> omega

theorem table_get {α} (f : Nat → α) {n id : Nat} (h : id < n) : (table f n)[id]? = some (f id) := by simp [table,h]

theorem table_congr {α} {f g : Nat → α} {n : Nat} (h : ∀ i, i < n → f i = g i) : table f n = table g n :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem table_length {α} (f : Nat → α) (n : Nat) : (table f n).length = n := by simp [table]

/-- A slice of numbers read as a table. -/
def Reads (s : Slice Std.Usize) (f : Nat → Nat) (n : Nat) : Prop := s.val.map (·.val) = table f n

theorem Reads.size {s f n} (r : Reads s f n) : s.val.length = n := by
  have := congrArg List.length r; simpa [table] using this

theorem Reads.read {s f n} (r : Reads s f n) (id : Std.Usize) (h : id.val < n) :
    ∃ x, Slice.index_usize s id = ok x ∧ x.val = f id.val := by
  have lt : id.val < s.val.length := by rw [r.size]; exact h
  obtain ⟨x,e,hx⟩ := Straight.result (Slice.index_usize_spec s id lt)
  refine ⟨x,e,?_⟩
  have g := congrArg (·[id.val]?) r
  simp only [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,table_get f h] at g
  rw [hx]; exact Option.some.inj g

theorem Reads.write {s f n} (r : Reads s f n) (id x : Std.Usize) (h : id.val < n) :
    ∃ t, Slice.update s id x = ok t ∧ Reads t (fun i => if i = id.val then x.val else f i) n := by
  have lt : id.val < s.val.length := by rw [r.size]; exact h
  obtain ⟨t,e,ht⟩ := Straight.result (Slice.update_spec s id x lt)
  refine ⟨t,e,?_⟩
  unfold Reads
  rw [ht,Slice.set_val_eq,List.map_set,r,table_set]

private theorem next_some (s : Slice Std.Usize) (k : Nat) (w : Std.Usize) (ws : List Std.Usize) (h : s.val.drop k = w :: ws) :
    core.slice.iter.IteratorSliceIter.next (⟨s,k⟩ : core.slice.iter.Iter Std.Usize) = ok (some w,⟨s,k + 1⟩) ∧ s.val.drop (k + 1) = ws := by
  have lt : k < s.val.length := by
    by_contra c; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons lt] at h
  obtain ⟨ew,ews⟩ := List.cons.inj h
  refine ⟨?_,ews⟩
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (show k < s.len.val from lt)]
  exact congrArg (fun x => ok (some x,_)) ew

private theorem next_none {T} (s : Slice T) (k : Nat) (h : s.val.drop k = []) :
    core.slice.iter.IteratorSliceIter.next (⟨s,k⟩ : core.slice.iter.Iter T) = ok (none,⟨s,k⟩) := by
  have := List.drop_eq_nil_iff.mp h
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (show ¬ k < s.len.val from Nat.not_lt.mpr this)]

/-! Counting. -/

def tally (l : List Claim) (id : Nat) : Nat := (row l id).length

theorem tally_snoc (l : List Claim) (id m : Nat) :
    (fun i => if i = id then tally l id + 1 else tally l i) = tally (l ++ [(id,m)]) := by
  funext i
  unfold tally
  rw [row_snoc]
  split <;> simp_all

private theorem unroll_count (it : core.slice.iter.Iter Std.Usize) (c : Slice Std.Usize) :
    count_loop it c = (do
      let r ← count_loop.body it c
      match r with
      | cont x => count_loop x.1 x.2
      | done r => ok r) := by
  unfold count_loop
  rw [loop.eq_def]
  refine congrArg (count_loop.body it c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem count_from (s : Slice Std.Usize) (m n k : Nat) (l : List Claim) (c : Slice Std.Usize) (r : Reads c (tally l) n)
    (room : l.length + (s.val.drop k).length ≤ Usize.max) :
    ∃ b d, count_loop ⟨s,k⟩ c = ok (b,d) ∧ (b = true ↔ ∀ i ∈ s.val.drop k, i.val < n) ∧
      (b = true → Reads d (tally (l ++ ones m (s.val.drop k))) n) := by
  induction h : s.val.drop k generalizing k l c with
  | nil =>
    refine ⟨true,c,?_,by simp,fun _ => by simpa [ones] using r⟩
    rw [unroll_count]
    simp only [count_loop.body,next_none s k h,uncurry,bind_ok,bind_tc_ok]
  | cons w ws ih =>
    obtain ⟨next,rest⟩ := next_some s k w ws h
    rw [h] at room
    simp only [List.length_cons] at room
    have size := r.size
    rw [unroll_count]
    simp only [count_loop.body,next,uncurry,bind_ok,bind_tc_ok]
    by_cases inside : w.val < n
    · have ge : ¬ w ≥ Slice.len c := by
        show ¬ (Slice.len c).val ≤ w.val
        simp only [Slice.len_val,Slice.length]; omega
      obtain ⟨x,read,ex⟩ := r.read w inside
      obtain ⟨y,add,wrap,ey⟩ := Straight.plusSize x 1#usize (by
        rw [ex]; have := row_le l w.val; unfold tally; show _ + 1 ≤ _; omega)
      obtain ⟨t,write,rt⟩ := r.write w y inside
      rw [ey,ex] at rt
      have rt : Reads t (tally (l ++ [(w.val,m)])) n := by
        rw [← tally_snoc]; exact rt
      obtain ⟨b,d,run,iff,done_⟩ := ih (k + 1) (l ++ [(w.val,m)]) t rt (by simp [rest]; omega) rest
      refine ⟨b,d,?_,by rw [iff]; simp [inside],fun hb => by simpa [ones] using done_ hb⟩
      simp only [ge,ite_false,read,add,wrap,lift,write,bind_ok,bind_tc_ok]
      exact run
    · have ge : w ≥ Slice.len c := by
        show (Slice.len c).val ≤ w.val
        simp only [Slice.len_val,Slice.length]; omega
      refine ⟨false,c,?_,by simp; intro a; omega,by simp⟩
      simp only [ge,ite_true,bind_ok,bind_tc_ok]

theorem count_exact (s c : Slice Std.Usize) (m n : Nat) (l : List Claim) (r : Reads c (tally l) n)
    (room : l.length + s.val.length ≤ Usize.max) :
    ∃ b d, count c s = ok (b,d) ∧ (b = true ↔ ∀ i ∈ s.val, i.val < n) ∧ (b = true → Reads d (tally (l ++ ones m s.val)) n)  := by
  have h := count_from s m n 0 l c r room
  rw [List.drop_zero] at h
  simp only [count,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  exact h

/-! One provider for each ID. -/

def sole (l : List Claim) (id : Nat) : Nat := (row l id).getLast?.getD Usize.max

theorem sole_snoc (l : List Claim) (id m : Nat) : (fun i => if i = id then m else sole l i) = sole (l ++ [(id,m)]) := by
  funext i
  unfold sole
  rw [row_snoc]
  split <;> simp_all

private theorem unroll_enter (it : core.slice.iter.Iter Std.Usize) (c : Slice Std.Usize) (m : Std.Usize) :
    enter_loop it c m = (do
      let r ← enter_loop.body m it c
      match r with
      | cont x => enter_loop x.1 x.2 m
      | done r => ok r) := by
  unfold enter_loop
  rw [loop.eq_def]
  refine congrArg (enter_loop.body m it c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem enter_from (s : Slice Std.Usize) (m : Std.Usize) (n k : Nat) (l : List Claim) (c : Slice Std.Usize) (r : Reads c (sole l) n)
    (inside : ∀ i ∈ s.val.drop k, i.val < n) :
    ∃ d, enter_loop ⟨s,k⟩ c m = ok d ∧ Reads d (sole (l ++ ones m.val (s.val.drop k))) n := by
  induction h : s.val.drop k generalizing k l c with
  | nil =>
    refine ⟨c,?_,by simpa [ones] using r⟩
    rw [unroll_enter]
    simp only [enter_loop.body,next_none s k h,uncurry,bind_ok,bind_tc_ok]
  | cons w ws ih =>
    obtain ⟨next,rest⟩ := next_some s k w ws h
    rw [h] at inside
    obtain ⟨t,write,rt⟩ := r.write w m (inside w (by simp))
    rw [sole_snoc] at rt
    obtain ⟨d,run,rd⟩ := ih (k + 1) _ t rt (by rw [rest]; intro i hi; exact inside i (by simp [hi])) rest
    refine ⟨d,?_,by simpa [ones] using rd⟩
    rw [unroll_enter]
    simp only [enter_loop.body,next,write,uncurry,bind_ok,bind_tc_ok]
    exact run

theorem enter_exact (s c : Slice Std.Usize) (m : Std.Usize) (n : Nat) (l : List Claim) (r : Reads c (sole l) n)
    (inside : ∀ i ∈ s.val, i.val < n) : ∃ d, enter c s m = ok d ∧ Reads d (sole (l ++ ones m.val s.val)) n := by
  have h := enter_from s m n 0 l c r inside
  rw [List.drop_zero] at h
  simp only [enter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  exact h

private theorem unroll_claim (it : core.slice.iter.Iter Std.Usize) (c : Slice Std.Usize) (m : Std.Usize) :
    claim_free_loop it c m = (do
      let r ← claim_free_loop.body m it c
      match r with
      | cont x => claim_free_loop x.1 x.2 m
      | done r => ok r) := by
  unfold claim_free_loop
  rw [loop.eq_def]
  refine congrArg (claim_free_loop.body m it c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- Every claim is inside the domain, and no ID has two. -/
def Unique (l : List Claim) (n : Nat) : Prop := (∀ c ∈ l, c.1 < n) ∧ ∀ id, (row l id).length ≤ 1

private theorem Unique.left {a b n} (u : Unique (a ++ b) n) : Unique a n :=
  ⟨fun c h => u.1 c (by simp [h]),fun id => by have := u.2 id; rw [row_append,List.length_append] at this; omega⟩

/-- No provider is stored for an ID exactly when no member claims it. -/
theorem vacant (l : List Claim) (small : ∀ c ∈ l, c.2 < Usize.max) (id : Nat) : sole l id = Usize.max ↔ row l id = [] := by
  unfold sole
  cases h : (row l id).getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some m =>
    have mem := List.mem_of_getLast? h
    obtain ⟨c,hc,e⟩ := List.mem_map.mp mem
    have := small c (List.mem_filter.mp hc).1
    constructor
    · intro w; simp at w; omega
    · intro w; rw [w] at mem; cases mem

private theorem claim_from (s : Slice Std.Usize) (m : Std.Usize) (n k : Nat) (l : List Claim) (c : Slice Std.Usize) (r : Reads c (sole l) n)
    (small : ∀ c ∈ l, c.2 < Usize.max) (hm : m.val < Usize.max) (u : Unique l n) :
    ∃ v d, claim_free_loop ⟨s,k⟩ c m = ok (v,d) ∧ (v = Claimed.Once ↔ Unique (l ++ ones m.val (s.val.drop k)) n) ∧
      (v = Claimed.Once → Reads d (sole (l ++ ones m.val (s.val.drop k))) n) := by
  induction h : s.val.drop k generalizing k l c with
  | nil =>
    refine ⟨.Once,c,?_,by simpa [ones] using u,fun _ => by simpa [ones] using r⟩
    rw [unroll_claim]
    simp only [claim_free_loop.body,next_none s k h,uncurry,bind_ok,bind_tc_ok]
  | cons w ws ih =>
    obtain ⟨next,rest⟩ := next_some s k w ws h
    have size := r.size
    have shape : l ++ ones m.val (w :: ws) = (l ++ [(w.val,m.val)]) ++ ones m.val ws := by simp [ones]
    rw [unroll_claim,shape]
    simp only [claim_free_loop.body,next,uncurry,bind_ok,bind_tc_ok]
    by_cases inside : w.val < n
    · have ge : ¬ w ≥ Slice.len c := by
        show ¬ (Slice.len c).val ≤ w.val
        simp only [Slice.len_val,Slice.length]; omega
      obtain ⟨x,read,ex⟩ := r.read w inside
      simp only [ge,ite_false,read,bind_ok,bind_tc_ok]
      by_cases free : row l w.val = []
      · have is : x = core.num.Usize.MAX := (UScalar.eq_equiv _ _).mpr (by
          rw [ex,(vacant l small w.val).mpr free]; simp [core.num.Usize.MAX])
        obtain ⟨t,write,rt⟩ := r.write w m inside
        rw [sole_snoc] at rt
        have u' : Unique (l ++ [(w.val,m.val)]) n := by
          refine ⟨?_,fun id => ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact u.1 c hc
            · rw [List.mem_singleton.mp hc]; exact inside
          · rw [row_snoc]; split
            · rename_i e; rw [e,free]; simp
            · exact u.2 id
        obtain ⟨v,d,run,iff,done_⟩ := ih (k + 1) _ t rt (by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact small c hc
          · rw [List.mem_singleton.mp hc]; exact hm) u' rest
        refine ⟨v,d,?_,iff,done_⟩
        simp only [is,bne_self_eq_false,Bool.false_eq_true,ite_false,write,bind_ok,bind_tc_ok]
        exact run
      · have is : (x != core.num.Usize.MAX) = true := by
          refine bne_iff_ne.mpr fun e => free ((vacant l small w.val).mp ?_)
          rw [← ex,e]; simp [core.num.Usize.MAX]
        refine ⟨.Twice,c,?_,⟨fun h => (by cases h),fun v => ?_⟩,fun h => (by cases h)⟩
        · simp only [is,ite_true,bind_ok,bind_tc_ok]
        · have := v.left.2 w.val
          rw [row_snoc,ite_eq_left rfl,List.length_append,List.length_singleton] at this
          exact absurd (List.length_eq_zero_iff.mp (by omega)) free
    · have ge : w ≥ Slice.len c := by
        show (Slice.len c).val ≤ w.val
        simp only [Slice.len_val,Slice.length]; omega
      refine ⟨.Outside,c,?_,⟨fun h => (by cases h),fun v => ?_⟩,fun h => (by cases h)⟩
      · simp only [ge,ite_true,bind_ok,bind_tc_ok]
      · exact absurd (v.left.1 (w.val,m.val) (by simp)) inside

theorem claim_exact (s c : Slice Std.Usize) (m : Std.Usize) (n : Nat) (l : List Claim) (r : Reads c (sole l) n)
    (small : ∀ c ∈ l, c.2 < Usize.max) (hm : m.val < Usize.max) (u : Unique l n) :
    ∃ v d, claim_free c s m = ok (v,d) ∧ (v = Claimed.Once ↔ Unique (l ++ ones m.val s.val) n) ∧
      (v = Claimed.Once → Reads d (sole (l ++ ones m.val s.val)) n)  := by
  have h := claim_from s m n 0 l c r small hm u
  rw [List.drop_zero] at h
  simp only [claim_free,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  exact h

/-! Several providers for an ID. -/

/-- The rows while they fill: the members entered so far, then the slots kept for the rest. -/
def filling (whole l : List Claim) (id : Nat) : List Nat := row l id ++ List.replicate (tally whole id - tally l id) 0

def Shows (t : List (List Std.Usize)) (f : Nat → List Nat) (n : Nat) : Prop := t.map (·.map (·.val)) = table f n

private theorem filling_snoc (l rest : List Claim) (id m : Nat) :
    (filling (l ++ (id,m) :: rest) l id).set (tally l id) m = filling (l ++ (id,m) :: rest) (l ++ [(id,m)]) id := by
  have e : tally (l ++ (id,m) :: rest) id = tally l id + (tally rest id + 1) := by
    unfold tally
    rw [show l ++ (id,m) :: rest = (l ++ [(id,m)]) ++ rest by simp,row_append,row_snoc,ite_eq_left rfl]
    simp [Nat.add_assoc,Nat.add_comm]
  have f : tally (l ++ [(id,m)]) id = tally l id + 1 := by unfold tally; rw [row_snoc,ite_eq_left rfl]; simp
  unfold filling
  rw [e,f,row_snoc,ite_eq_left rfl]
  unfold tally
  rw [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,Nat.add_sub_cancel_left]
  simp [List.replicate_succ]
  omega

theorem append_exact (l rest : List Claim) (t : List (List Std.Usize)) (c : Slice Std.Usize) (id m : Std.Usize) (n : Nat)
    (inside : id.val < n) (r : Reads c (tally l) n) (shows_ : Shows t (filling (l ++ (id.val,m.val) :: rest) l) n)
    (room : (l ++ (id.val,m.val) :: rest).length ≤ Usize.max) :
    ∃ t' c', append t c id m = ok (t',c') ∧ Reads c' (tally (l ++ [(id.val,m.val)])) n ∧
      Shows t' (filling (l ++ (id.val,m.val) :: rest) (l ++ [(id.val,m.val)])) n := by
  have whole : (l ++ (id.val,m.val) :: rest) = (l ++ [(id.val,m.val)]) ++ rest := by simp
  have g := congrArg (·[id.val]?) shows_
  simp only [List.getElem?_map,table_get _ inside] at g
  obtain ⟨x,hx,ex⟩ := Option.map_eq_some_iff.mp g
  have more : tally l id.val + 1 ≤ tally (l ++ (id.val,m.val) :: rest) id.val := by
    unfold tally
    rw [whole,row_append,row_snoc,ite_eq_left rfl]; simp
  have len : x.length = tally (l ++ (id.val,m.val) :: rest) id.val := by
    have := congrArg List.length ex
    simp only [List.length_map,filling,List.length_append,List.length_replicate] at this
    unfold tally at *; omega
  have fits : x.length ≤ Usize.max := by
    have := row_le (l ++ (id.val,m.val) :: rest) id.val
    unfold tally at len; omega
  obtain ⟨k,read,ek⟩ := r.read id inside
  obtain ⟨x',put,ex'⟩ := Straight.result (Slice.update_spec (Slice.from x fits) k m (by
    show k.val < (Slice.from x fits).val.length
    rw [Slice.from_val,ek]; omega))
  obtain ⟨k',add,wrap,ek'⟩ := Straight.plusSize k 1#usize (by
    rw [ek]; have := row_le (l ++ (id.val,m.val) :: rest) id.val; show _ + 1 ≤ _; unfold tally at *; omega)
  obtain ⟨c',write,rc⟩ := r.write id k' inside
  rw [ek',ek] at rc
  refine ⟨t.set id.val x'.val,c',?_,by rw [← tally_snoc]; exact rc,?_⟩
  · unfold append bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut
    simp only [hx,fits,_root_.dite_true,read,put,add,wrap,lift,write,uncurry,bind_ok,bind_tc_ok]
  · unfold Shows
    rw [List.map_set,shows_,table_set,ex',Slice.set_val_eq,Slice.from_val,List.map_set,ex,ek,filling_snoc]
    refine table_congr fun i _ => ?_
    by_cases e : i = id.val
    · rw [ite_eq_left e,e]
    · rw [ite_eq_right e]
      unfold filling tally
      rw [row_snoc l,ite_eq_right e]

private theorem unroll_append (it : core.slice.iter.Iter Std.Usize) (t : List (List Std.Usize)) (c : Slice Std.Usize) (m : Std.Usize) :
    append_all_loop it t c m = (do
      let r ← append_all_loop.body m it t c
      match r with
      | cont x => append_all_loop x.1 x.2.1 x.2.2 m
      | done r => ok r) := by
  unfold append_all_loop
  rw [loop.eq_def]
  refine congrArg (append_all_loop.body m it t c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem append_from (s : Slice Std.Usize) (m : Std.Usize) (n k : Nat) (l rest : List Claim) (t : List (List Std.Usize))
    (c : Slice Std.Usize) (r : Reads c (tally l) n) (whole : List Claim) (hw : whole = l ++ (ones m.val (s.val.drop k) ++ rest))
    (shows_ : Shows t (filling whole l) n) (inside : ∀ i ∈ s.val.drop k, i.val < n) (room : whole.length ≤ Usize.max) :
    ∃ t' c', append_all_loop ⟨s,k⟩ t c m = ok (t',c') ∧ Reads c' (tally (l ++ ones m.val (s.val.drop k))) n ∧
      Shows t' (filling whole (l ++ ones m.val (s.val.drop k))) n := by
  induction h : s.val.drop k generalizing k l t c with
  | nil =>
    refine ⟨t,c,?_,by simpa [ones] using r,by simpa [ones] using shows_⟩
    rw [unroll_append]
    simp only [append_all_loop.body,next_none s k h,uncurry,bind_ok,bind_tc_ok]
  | cons w ws ih =>
    obtain ⟨next,left⟩ := next_some s k w ws h
    rw [h] at inside hw
    have hw' : whole = l ++ (w.val,m.val) :: (ones m.val ws ++ rest) := by rw [hw]; simp [ones]
    obtain ⟨t',c',run,rc,st⟩ := append_exact l (ones m.val ws ++ rest) t c w m n (inside w (by simp)) r (by rw [← hw']; exact shows_)
      (by rw [← hw']; exact room)
    rw [← hw'] at st
    obtain ⟨u,d,go,rd,su⟩ := ih (k + 1) _ t' c' rc (by rw [left,hw']; simp) st (by rw [left]; intro i hi; exact inside i (by simp [hi])) left
    refine ⟨u,d,?_,by simpa [ones] using rd,by simpa [ones] using su⟩
    rw [unroll_append]
    simp only [append_all_loop.body,next,run,uncurry,bind_ok,bind_tc_ok]
    exact go

theorem append_all_exact (s c : Slice Std.Usize) (m : Std.Usize) (n : Nat) (l rest : List Claim) (t : List (List Std.Usize))
    (r : Reads c (tally l) n) (shows_ : Shows t (filling (l ++ (ones m.val s.val ++ rest)) l) n) (inside : ∀ i ∈ s.val, i.val < n)
    (room : (l ++ (ones m.val s.val ++ rest)).length ≤ Usize.max) :
    ∃ t' c', append_all t c s m = ok (t',c') ∧ Reads c' (tally (l ++ ones m.val s.val)) n ∧
      Shows t' (filling (l ++ (ones m.val s.val ++ rest)) (l ++ ones m.val s.val)) n := by
  have h := append_from s m n 0 l rest t c r _ rfl shows_ inside room
  rw [List.drop_zero] at h
  simp only [append_all,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  exact h

/-! Every member. -/

section Members
variable {D : Type} (view : core.convert.AsRef D (Slice Std.Usize)) (ids : D → Slice Std.Usize) (asRef : ∀ d, view.as_ref d = ok (ids d))

/-- The claims of the members from `k` on. -/
def from_ (ids : D → Slice Std.Usize) (s : Slice D) (k : Nat) : List Claim := claims k ((s.val.drop k).map (fun d => (ids d).val))

private theorem drop_some (s : Slice D) (k : Nat) (h : k < s.val.length) :
    core.slice.iter.IteratorSliceIter.next (⟨s,k⟩ : core.slice.iter.Iter D) = ok (some s.val[k],⟨s,k + 1⟩) ∧
      from_ ids s k = ones k (ids s.val[k]).val ++ from_ ids s (k + 1) := by
  constructor
  · unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (show k < s.len.val from h)]
    rfl
  · unfold from_
    rw [List.drop_eq_getElem_cons h]; rfl

private theorem drop_none (s : Slice D) (k : Nat) (h : ¬ k < s.val.length) : from_ ids s k = [] := by
  unfold from_
  rw [List.drop_eq_nil_of_le (by omega)]; rfl

private theorem numbered_some (s : Slice D) (k : Std.Usize) (h : k.val < s.val.length) :
    ∃ k' : Std.Usize, k'.val = k.val + 1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter D)
      ⟨⟨s,k.val⟩,k⟩ = ok (some (k,s.val[k.val]),⟨⟨s,k.val + 1⟩,k'⟩) := by
  obtain ⟨k',add,wrap,ek⟩ := Straight.plusSize k 1#usize (by have := s.property; show _ + 1 ≤ _; omega)
  refine ⟨k',ek,?_⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp only [core.iter.traits.iterator.IteratorSliceIter,(drop_some (fun _ => Slice.new _) s k.val h).1,add,wrap,uncurry,bind_ok,bind_tc_ok]

private theorem numbered_none (s : Slice D) (k : Std.Usize) (h : ¬ k.val < s.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter D) ⟨⟨s,k.val⟩,k⟩ = ok (none,⟨⟨s,k.val⟩,k⟩) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp only [core.iter.traits.iterator.IteratorSliceIter,next_none s k.val (List.drop_eq_nil_of_le (by omega)),uncurry,bind_ok,bind_tc_ok]

private theorem unroll_count_all (it : core.slice.iter.Iter D) (c : Slice Std.Usize) :
    count_all_loop view it c = (do
      let r ← count_all_loop.body view it c
      match r with
      | cont x => count_all_loop view x.1 x.2
      | done r => ok r) := by
  unfold count_all_loop
  rw [loop.eq_def]
  refine congrArg (count_all_loop.body view it c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

include asRef in
private theorem count_all_from (s : Slice D) (n k : Nat) (l : List Claim) (c : Slice Std.Usize) (r : Reads c (tally l) n)
    (room : l.length + (from_ ids s k).length ≤ Usize.max) :
    ∃ b d, count_all_loop view ⟨s,k⟩ c = ok (b,d) ∧ (b = true ↔ ∀ c ∈ from_ ids s k, c.1 < n) ∧
      (b = true → Reads d (tally (l ++ from_ ids s k)) n) := by
  by_cases h : k < s.val.length
  · obtain ⟨next,split_⟩ := drop_some ids s k h
    rw [split_,List.length_append] at room
    have size : (ones k (ids s.val[k]).val).length = (ids s.val[k]).val.length := by simp [ones]
    obtain ⟨b,d,run,iff,done_⟩ := count_exact (ids s.val[k]) c k n l r (by omega)
    rw [unroll_count_all]
    simp only [count_all_loop.body,next,asRef,run,uncurry,bind_ok,bind_tc_ok]
    cases b with
    | false =>
      refine ⟨false,d,by simp,?_,by simp⟩
      rw [split_]
      refine ⟨fun h => (by cases h),fun all => iff.mpr fun i hi => ?_⟩
      exact all (i.val,k) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    | true =>
      obtain ⟨b,d',go,iff',done'⟩ := count_all_from s n (k + 1) _ d (done_ rfl) (by rw [List.length_append]; omega)
      refine ⟨b,d',by simpa using go,?_,fun hb => by rw [split_,← List.append_assoc]; exact done' hb⟩
      rw [iff',split_]
      constructor
      · intro all c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨i,hi,e⟩ := List.mem_map.mp hc
          rw [← e]; exact iff.mp rfl i hi
        · exact all c hc
      · exact fun all c hc => all c (List.mem_append_right _ hc)
  · refine ⟨true,c,?_,by simp [drop_none ids s k h],fun _ => by simpa [drop_none ids s k h] using r⟩
    rw [unroll_count_all]
    simp only [count_all_loop.body,next_none s k (List.drop_eq_nil_of_le (by omega)),uncurry,bind_ok,bind_tc_ok]
termination_by s.val.length - k

private theorem unroll_single (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D)) (c : alloc.vec.Vec Std.Usize) :
    group_loop0 view it c = (do
      let r ← group_loop0.body view it c
      match r with
      | cont x => group_loop0 view x.1 x.2
      | done r => ok r) := by
  unfold group_loop0
  rw [loop.eq_def]
  refine congrArg (group_loop0.body view it c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

include asRef in
private theorem single_from (s : Slice D) (n : Nat) (k : Std.Usize) (l : List Claim) (c : alloc.vec.Vec Std.Usize) (r : Reads c.slice (sole l) n)
    (inside : ∀ c ∈ from_ ids s k.val, c.1 < n) :
    ∃ d, group_loop0 view ⟨⟨s,k.val⟩,k⟩ c = ok d ∧ Reads d.slice (sole (l ++ from_ ids s k.val)) n := by
  rw [unroll_single]
  by_cases h : k.val < s.val.length
  · have split_ := (drop_some ids s k.val h).2
    obtain ⟨k',ek,next⟩ := numbered_some s k h
    rw [split_] at inside ⊢
    obtain ⟨d,run,rd⟩ := enter_exact (ids s.val[k.val]) c.slice k n l r (fun i hi =>
      inside (i.val,k.val) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    obtain ⟨e,go,re⟩ := single_from s n k' _ ⟨d⟩ rd (by rw [ek]; exact fun c hc => inside c (List.mem_append_right _ hc))
    rw [ek] at go re
    refine ⟨e,?_,by rw [← List.append_assoc]; exact re⟩
    simp only [group_loop0.body,next,asRef,alloc.vec.Vec.deref_mut,lift,run,uncurry,bind_ok,bind_tc_ok]
    exact go
  · rw [drop_none ids s k.val h,List.append_nil]
    refine ⟨c,?_,r⟩
    simp only [group_loop0.body,numbered_none s k h,uncurry,bind_ok,bind_tc_ok]
termination_by s.val.length - k.val

private theorem unroll_several (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D)) (c : alloc.vec.Vec Std.Usize)
    (t : List (List Std.Usize)) :
    group_loop1 view it c t = (do
      let r ← group_loop1.body view it c t
      match r with
      | cont x => group_loop1 view x.1 x.2.1 x.2.2
      | done r => ok r) := by
  unfold group_loop1
  rw [loop.eq_def]
  refine congrArg (group_loop1.body view it c t >>= ·) (funext fun r => ?_)
  cases r <;> rfl

include asRef in
private theorem several_from (s : Slice D) (n : Nat) (k : Std.Usize) (l : List Claim) (c : alloc.vec.Vec Std.Usize) (t : List (List Std.Usize))
    (r : Reads c.slice (tally l) n) (whole : List Claim) (hw : whole = l ++ from_ ids s k.val) (shows_ : Shows t (filling whole l) n)
    (inside : ∀ c ∈ from_ ids s k.val, c.1 < n) (room : whole.length ≤ Usize.max) :
    ∃ t', group_loop1 view ⟨⟨s,k.val⟩,k⟩ c t = ok t' ∧ Shows t' (filling whole whole) n := by
  rw [unroll_several]
  by_cases h : k.val < s.val.length
  · have split_ := (drop_some ids s k.val h).2
    obtain ⟨k',ek,next⟩ := numbered_some s k h
    rw [split_] at inside hw
    obtain ⟨t',d,run,rd,st⟩ := append_all_exact (ids s.val[k.val]) c.slice k n l (from_ ids s (k.val + 1)) t r (by rw [← hw]; exact shows_)
      (fun i hi => inside (i.val,k.val) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))) (by rw [← hw]; exact room)
    rw [← hw] at st
    obtain ⟨u,go,su⟩ := several_from s n k' _ ⟨d⟩ t' rd whole (by rw [ek,List.append_assoc]; exact hw) st
      (by rw [ek]; exact fun c hc => inside c (List.mem_append_right _ hc)) room
    rw [ek] at go
    refine ⟨u,?_,su⟩
    simp only [group_loop1.body,next,asRef,alloc.vec.Vec.deref_mut,lift,run,uncurry,bind_ok,bind_tc_ok]
    exact go
  · rw [drop_none ids s k.val h,List.append_nil] at hw
    refine ⟨t,?_,by rw [← hw] at shows_; exact shows_⟩
    simp only [group_loop1.body,numbered_none s k h,uncurry,bind_ok,bind_tc_ok]
termination_by s.val.length - k.val

private theorem whole_slice (d : Slice Std.Usize) : alloc.vec.Vec.deref ⟨d⟩ = d := Slice.ext _ _ (by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val])

/-- What an index says about the claims it was built from. -/
def Groups (p : IdProviders) (l : List Claim) (n : Nat) : Prop :=
  match p with
  | .Single v => Unique l n ∧ Reads v.slice (sole l) n
  | .Multiple t => (∀ c ∈ l, c.1 < n) ∧ Shows t (row l) n

private theorem blank (v : Slice Std.Usize) (x : Std.Usize) (f : Nat → Nat) (n : Nat) (size : v.val.length = n) (h : ∀ i, f i = x.val) :
    ∃ w, core.slice.Slice.fill core.clone.CloneUsize v x = ok w ∧ Reads w f n := by
  obtain ⟨w,run,_,e⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneUsize v x (by simp [core.clone.CloneUsize]))
  refine ⟨w,run,?_⟩
  unfold Reads table
  rw [e,List.map_replicate,show v.length = n from size,funext h]
  simp

include asRef in
/-- A name's rows hold every member that claims it, in member order. An ID outside the domain gives no index. -/
theorem group_exact (s : Slice D) (c : alloc.vec.Vec Std.Usize) (n : Nat) (r : Reads c.slice (fun _ => 0) n)
    (room : (from_ ids s 0).length ≤ Usize.max) :
    ∃ p, group view c s = ok p ∧ (p.isSome = true ↔ ∀ c ∈ from_ ids s 0, c.1 < n) ∧ ∀ q, p = some q → Groups q (from_ ids s 0) n := by
  obtain ⟨b,d,run,iff,done_⟩ := count_all_from view ids asRef s n 0 [] c.slice r (by simpa using room)
  have run : count_all view c.slice s = ok (b,d) := by
    simp only [count_all,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
    exact run
  simp only [group,alloc.vec.Vec.deref_mut,whole_slice,lift,run,uncurry,bind_ok,bind_tc_ok]
  cases b with
  | false => exact ⟨none,by simp,by simpa using iff,by simp⟩
  | true =>
    have inside := iff.mp rfl
    have rd := done_ rfl
    rw [List.nil_append] at rd
    have sized := rd.size
    have few : d.val.all (fun x => decide (x ≤ 1#usize)) = true ↔ ∀ i, i < n → tally (from_ ids s 0) i ≤ 1 := by
      have e : d.val.all (fun x => decide (x ≤ 1#usize)) = (d.val.map (·.val)).all (fun x => decide (x ≤ 1)) := by
        rw [List.all_map]; rfl
      rw [e,rd]; simp [table]
    have scan := core.slice.iter.IteratorSliceIter.all_eq (group.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool view) ()
      (fun x => decide (x ≤ 1#usize)) (fun _ => rfl) d 0
    rw [List.drop_zero] at scan
    simp only [core.slice.Slice.iter,scan,ite_true,uncurry,bind_ok,bind_tc_ok]
    by_cases one : d.val.all (fun x => decide (x ≤ 1#usize)) = true
    · obtain ⟨w,fill,rw_⟩ := blank d core.num.Usize.MAX (sole []) n sized (by intro i; simp [sole,row_nil,core.num.Usize.MAX])
      obtain ⟨e,go,re⟩ := single_from view ids asRef s n 0#usize [] ⟨w⟩ rw_ inside
      refine ⟨some (.Single e),?_,by simpa using inside,?_⟩
      · simp only [one,ite_true,fill,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,bind_tc_ok]
        exact Straight.pass go _
      · intro q hq
        obtain rfl := Option.some.inj hq
        refine ⟨⟨inside,fun id => ?_⟩,re⟩
        by_cases lt : id < n
        · exact few.mp one id lt
        · have : row (from_ ids s 0) id = [] := by
            unfold row
            rw [List.filter_eq_nil_iff.mpr fun c hc => ?_]; · rfl
            have := inside c hc
            simp; omega
          rw [this]; simp
    · obtain ⟨w,fill,rw_⟩ := blank d 0#usize (tally []) n sized (by intro i; rfl)
      obtain ⟨t,go,st⟩ := several_from view ids asRef s n 0#usize [] ⟨w⟩ (d.val.map fun x => List.replicate x.val 0#usize) rw_
        (from_ ids s 0) (by simp) (by
          unfold Shows
          have e : (d.val.map fun x => List.replicate x.val 0#usize).map (·.map (·.val)) = (d.val.map (·.val)).map (fun x => List.replicate x 0) := by
            simp [List.map_map,Function.comp_def]
          rw [e,rd]
          simp [table,filling,row_nil,tally,Function.comp_def]) inside room
      refine ⟨some (.Multiple t),?_,by simpa using inside,?_⟩
      · simp only [one,Bool.false_eq_true,ite_false,empty_rows,fill,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,bind_tc_ok]
        exact Straight.pass go _
      · intro q hq
        obtain rfl := Option.some.inj hq
        refine ⟨inside,?_⟩
        have : filling (from_ ids s 0) (from_ ids s 0) = row (from_ ids s 0) := by funext i; simp [filling]
        rw [this] at st; exact st

private theorem unroll_unique (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D)) (c : Slice Std.Usize) :
    enter_unique_loop view it c = (do
      let r ← enter_unique_loop.body view it c
      match r with
      | cont x => enter_unique_loop view x.1 x.2
      | done r => ok r) := by
  unfold enter_unique_loop
  rw [loop.eq_def]
  refine congrArg (enter_unique_loop.body view it c >>= ·) (funext fun r => ?_)
  cases r <;> rfl

include asRef in
private theorem unique_from (s : Slice D) (n : Nat) (k : Std.Usize) (l : List Claim) (c : Slice Std.Usize) (r : Reads c (sole l) n)
    (small : ∀ c ∈ l, c.2 < Usize.max) (u : Unique l n) :
    ∃ v d, enter_unique_loop view ⟨⟨s,k.val⟩,k⟩ c = ok (v,d) ∧ (v = Claimed.Once ↔ Unique (l ++ from_ ids s k.val) n) ∧
      (v = Claimed.Once → Reads d (sole (l ++ from_ ids s k.val)) n) := by
  rw [unroll_unique]
  by_cases h : k.val < s.val.length
  · have split_ := (drop_some ids s k.val h).2
    obtain ⟨k',ek,next⟩ := numbered_some s k h
    have hm : k.val < Usize.max := by have := s.property; omega
    obtain ⟨v,d,run,iff,done_⟩ := claim_exact (ids s.val[k.val]) c k n l r small hm u
    rw [split_,← List.append_assoc]
    simp only [enter_unique_loop.body,next,asRef,run,uncurry,bind_ok,bind_tc_ok]
    cases v with
    | Once =>
      obtain ⟨v,e,go,iff',done'⟩ := unique_from s n k' _ d (done_ rfl) (by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact small c hc
        · obtain ⟨i,_,e⟩ := List.mem_map.mp hc
          rw [← e]; exact hm) (iff.mp rfl)
      rw [ek] at go iff' done'
      exact ⟨v,e,by simpa only [bind_ok,bind_tc_ok] using go,iff',done'⟩
    | Outside => exact ⟨.Outside,d,by simp only [bind_ok,bind_tc_ok],⟨fun h => (by cases h),fun w => iff.mpr w.left⟩,fun h => (by cases h)⟩
    | Twice => exact ⟨.Twice,d,by simp only [bind_ok,bind_tc_ok],⟨fun h => (by cases h),fun w => iff.mpr w.left⟩,fun h => (by cases h)⟩
  · rw [drop_none ids s k.val h,List.append_nil]
    refine ⟨.Once,c,?_,by simpa using u,fun _ => r⟩
    simp only [enter_unique_loop.body,numbered_none s k h,uncurry,bind_ok,bind_tc_ok]
termination_by s.val.length - k.val

include asRef in
/-- The index with one provider for each ID takes exactly the claims that are inside the domain and distinct. -/
theorem unique_exact (s : Slice D) (c : Slice Std.Usize) (n : Nat) (r : Reads c (fun _ => Usize.max) n) :
    ∃ v d, enter_unique view c s = ok (v,d) ∧ (v = Claimed.Once ↔ Unique (from_ ids s 0) n) ∧
      (v = Claimed.Once → Groups (.Single ⟨d⟩) (from_ ids s 0) n) := by
  obtain ⟨v,d,run,iff,done_⟩ := unique_from view ids asRef s n 0#usize [] c r (by simp) ⟨by simp,by simp [row_nil]⟩
  refine ⟨v,d,?_,iff,fun h => ⟨iff.mp h,done_ h⟩⟩
  simp only [enter_unique,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    bind_ok,bind_tc_ok]
  exact run

end Members

#print axioms group_exact
#print axioms unique_exact
end ProviderLists
