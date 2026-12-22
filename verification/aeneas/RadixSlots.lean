import Straight
import MergeRadix

/-! The merge lookup table gives each 64-byte window the last fragment which
starts at or before it, in the wide form and in the compact one. -/
open Aeneas Aeneas.Std Result bald_merge_radix
namespace RadixSlots

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Item := Std.U32 × Std.U32

/-- The last of the fragments which start at or before the first byte of a window. -/
def owner (items : List Item) (window : Nat) : Nat :=
  items.countP (fun x => decide (x.2.val ≤ 64 * window)) - 1

/-- The first `n` windows of the table name the fragments `s`. -/
def Holds (s : Nat → Nat) (r : OrderedRadix) (n : Nat) : Prop :=
  r.next_bucket.val = n ∧
  if r.compact then
    r.fine.val.length = n ∧ r.coarse.val.length = (n + 255) / 256 ∧
    (∀ i < n, ∃ c d, r.coarse.val[i / 256]? = some c ∧ r.fine.val[i]? = some d ∧ c.val + d.val = s i) ∧
    (n % 256 ≠ 0 → r.coarse.val[n / 256]? = some r.base ∧ r.base.val = s (256 * (n / 256)))
  else r.wide.val.length = n ∧ ∀ i < n, ∃ c, r.wide.val[i]? = some c ∧ c.val = s i

/-- Within a block of 256 windows the numbers grow by less than 2^16. -/
def Fits (s : Nat → Nat) : Prop := ∀ i d, d < 256 → s i ≤ s (i + d) ∧ s (i + d) ≤ s i + 65535

theorem pushed {α} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x h)

theorem snoc {α} {l : List α} {x : α} {i : Nat} {y : α} (h : l[i]? = some y) : (l ++ [x])[i]? = some y := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem assign {s r n} (f : Std.U32) (fits : Fits s) (h : Holds s r n) (is : f.val = s n) (room : n < 2 ^ 31) :
    ∃ t, OrderedRadix.assign r f = ok t ∧ t.compact = r.compact ∧ t.last = r.last ∧ Holds s t (n + 1) := by
  obtain ⟨hn,h⟩ := h
  have big : 2 ^ 32 - 1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨m,add,wadd,ism⟩ := Straight.plusSize r.next_bucket 1#usize (by simp; omega)
  have ism : m.val = n + 1 := by simpa [hn] using ism
  rw [OrderedRadix.assign]
  simp only [add,wadd,bind_ok,lift]
  cases mode : r.compact with
  | false =>
    simp only [mode,Bool.false_eq_true,ite_false] at h ⊢
    obtain ⟨len,all⟩ := h
    obtain ⟨w,run,isw⟩ := pushed r.wide f (by omega)
    refine ⟨_,(Straight.pass run _).trans rfl,rfl,rfl,ism,?_⟩
    simp only [Bool.false_eq_true,ite_false,isw]
    refine ⟨by simp [len],fun i hi => ?_⟩
    by_cases old : i < n
    · obtain ⟨c,at_,isc⟩ := all i old
      exact ⟨c,snoc at_,isc⟩
    · obtain rfl : i = n := by omega
      exact ⟨f,by simp [← len],is⟩
  | true =>
    simp only [mode,ite_true] at h ⊢
    obtain ⟨lenf,lenc,all,base⟩ := h
    have multiple : core.num.Usize.is_multiple_of r.next_bucket BLOCK_BUCKETS = ok (decide (n % 256 = 0)) := by
      simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,BLOCK_BUCKETS,hn]; rfl
    rw [multiple]
    simp only [bind_ok]
    -- The block's base and the table of bases, after a new block opens if this window starts one.
    obtain ⟨v,b,open_,lenv,keep,atb,isb⟩ : ∃ v b,
        (if decide (n % 256 = 0) = true then (do let v1 ← alloc.vec.Vec.push r.coarse f; ok (v1,f))
          else ok (r.coarse,r.base)) = ok (v,b) ∧ v.val.length = (n + 256) / 256 ∧
        (∀ i c, r.coarse.val[i]? = some c → v.val[i]? = some c) ∧
        v.val[n / 256]? = some b ∧ b.val = s (256 * (n / 256)) := by
      by_cases start : n % 256 = 0
      · obtain ⟨v,run,isv⟩ := pushed r.coarse f (by omega)
        refine ⟨v,f,by simp only [start,decide_true,ite_true,run,bind_ok],by simp [isv,lenc]; omega,
          fun i c at_ => by rw [isv]; exact snoc at_,?_,by rw [is]; congr 1; omega⟩
        rw [isv,show n / 256 = r.coarse.val.length by omega]; simp
      · obtain ⟨at_,isb⟩ := base start
        exact ⟨r.coarse,r.base,by simp [start],by omega,fun _ _ h => h,at_,isb⟩
    rw [open_]
    simp only [bind_ok]
    have near := fits (256 * (n / 256)) (n % 256) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod,← is,← isb] at near
    obtain ⟨d,sub,wsub,isd⟩ := Straight.minus32 f b near.1
    have small : d.val ≤ 65535 := by omega
    have within : d ≤ core.convert.num.FromU32U16.from core.num.U16.MAX := by
      change d.val ≤ _; exact small
    have cut : (UScalar.cast .U16 d).val = d.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change d.val < 2 ^ 16; omega)
    obtain ⟨w,run,isw⟩ := pushed r.fine (UScalar.cast .U16 d) (by omega)
    refine ⟨{r with compact := true, fine := w, coarse := v, base := b, next_bucket := m},?_,rfl,rfl,ism,?_⟩
    · simp only [uncurry,sub,wsub,Straight.holds _ within,run,bind_ok]
    simp only [ite_true]
    refine ⟨by simp [isw,lenf],lenv,fun i hi => ?_,fun inner => ?_⟩
    · by_cases old : i < n
      · obtain ⟨c,e,atc,ate,sum⟩ := all i old
        exact ⟨c,e,keep _ _ atc,by rw [isw]; exact snoc ate,sum⟩
      · obtain rfl : i = n := by omega
        exact ⟨b,_,atb,by rw [isw,← lenf]; exact List.getElem?_concat_length,by rw [cut]; omega⟩
    · have same : (n + 1) / 256 = n / 256 := by omega
      rw [same]; exact ⟨atb,isb⟩

theorem shifted (x : Std.U64) (h : x.val < 2 ^ 32) :
    ∃ y, x <<< FRAG_BUCKET_SHIFT = ok y ∧ Std.U64.wrapping_shl x FRAG_BUCKET_SHIFT = y ∧ y.val = 64 * x.val := by
  have k : FRAG_BUCKET_SHIFT.val = 6 := by simp [FRAG_BUCKET_SHIFT]
  refine ⟨_,Straight.shlBy x _ (by rw [k]; decide),Straight.shlU64By x _ (by rw [k]; decide),?_⟩
  change (x.bv <<< FRAG_BUCKET_SHIFT.val).toNat = _
  rw [k,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change x.val * 2 ^ 6 % 2 ^ 64 = _
  omega

theorem windowOf (x : Std.U32) :
    ∃ y, x >>> FRAG_BUCKET_SHIFT = ok y ∧ Std.U32.wrapping_shr x FRAG_BUCKET_SHIFT = y ∧ y.val = x.val / 64 := by
  have k : FRAG_BUCKET_SHIFT.val = 6 := by simp [FRAG_BUCKET_SHIFT]
  refine ⟨_,Straight.shrBy x _ (by rw [k]; decide),Straight.shrU32By x _ (by rw [k]; decide),?_⟩
  change (x.bv >>> FRAG_BUCKET_SHIFT.val).toNat = _
  rw [k,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

/-- Before a fragment starts, every window up to it goes to the one before. -/
theorem push_loop {s} (f x : Std.U32) (fits : Fits s) : ∀ k r n, Holds s r n → n < 2 ^ 31 → (x.val + 63) / 64 - n = k →
    (∀ i, n ≤ i → 64 * i < x.val → s i = f.val) →
    ∃ t, OrderedRadix.push_loop r x f = ok (t.compact,t.fine,t.coarse,t.wide,t.base,t.next_bucket) ∧
      t.compact = r.compact ∧ Holds s t (max n ((x.val + 63) / 64)) := by
  intro k
  induction k with
  | zero =>
    intro r n h room size _
    have hx : x.val < 2 ^ 32 := x.hBounds
    have wide : (UScalar.cast .U64 r.next_bucket).val = r.next_bucket.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change r.next_bucket.val < 2 ^ 64; have := h.1; omega)
    have hn := h.1
    obtain ⟨y,shl,wshl,isy⟩ := shifted (UScalar.cast .U64 r.next_bucket) (by omega)
    have stop : ¬ y < core.convert.num.FromU64U32.from x := by change ¬ y.val < _; simp; omega
    refine ⟨r,?_,rfl,by rw [Nat.max_eq_left (by omega)]; exact h⟩
    rw [OrderedRadix.push_loop,loop.eq_def]
    simp only [OrderedRadix.push_loop.body,lift,bind_ok,shl,wshl,stop,ite_false]
  | succ k ih =>
    intro r n h room size own
    have hx : x.val < 2 ^ 32 := x.hBounds
    have wide : (UScalar.cast .U64 r.next_bucket).val = r.next_bucket.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change r.next_bucket.val < 2 ^ 64; have := h.1; omega)
    have hn := h.1
    obtain ⟨y,shl,wshl,isy⟩ := shifted (UScalar.cast .U64 r.next_bucket) (by omega)
    have go : y < core.convert.num.FromU64U32.from x := by change y.val < _; simp; omega
    obtain ⟨t,run,mode,_,next⟩ := assign f fits h (own n (by omega) (by omega)).symm (by omega)
    obtain ⟨u,rest,mode',done⟩ := ih t (n + 1) next (by omega) (by omega) fun i lo hi => own i (by omega) hi
    refine ⟨u,?_,mode'.trans mode,by rw [show max n ((x.val + 63) / 64) = max (n + 1) ((x.val + 63) / 64) by omega]; exact done⟩
    have body : OrderedRadix.push_loop.body x f r = ok (ControlFlow.cont t) := by
      simp only [OrderedRadix.push_loop.body,lift,bind_ok,shl,wshl,go,ite_true,run]
    rw [OrderedRadix.push_loop,loop.eq_def]
    simp only [body,bind_ok]
    exact rest

theorem push {s r n} (f x p q : Std.U32) (fits : Fits s) (h : Holds s r n) (room : n < 2 ^ 31) (last : r.last = some (p,q))
    (own : ∀ i, n ≤ i → 64 * i < x.val → s i = p.val) :
    ∃ t, OrderedRadix.push r f x = ok t ∧ t.last = some (f,x) ∧ t.compact = r.compact ∧
      Holds s t (max n ((x.val + 63) / 64)) := by
  obtain ⟨t,run,mode,done⟩ := push_loop p x fits _ r n h room rfl own
  rw [OrderedRadix.push,last]
  dsimp only
  exact ⟨{t with last := some (f,x)},Straight.pass run _,rfl,mode,done⟩

/-- The last fragment also takes the window which it starts in. -/
theorem complete {s} (f x : Std.U32) (fits : Fits s) : ∀ k r n, Holds s r n → n ≤ x.val / 64 + 1 → x.val / 64 + 1 - n = k →
    (∀ i, n ≤ i → i ≤ x.val / 64 → s i = f.val) →
    ∃ t, OrderedRadix.complete r f x = ok t ∧ t.compact = r.compact ∧ Holds s t (x.val / 64 + 1) := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  obtain ⟨w,shr,wshr,isw⟩ := windowOf x
  have wide : (UScalar.cast .Usize w).val = w.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by scalar_tac
                                                         omega)
  suffices loop_ : ∀ k r n, Holds s r n → n ≤ x.val / 64 + 1 → x.val / 64 + 1 - n = k →
      (∀ i, n ≤ i → i ≤ x.val / 64 → s i = f.val) →
      ∃ t : OrderedRadix, OrderedRadix.complete_loop r f x =
        ok (t.compact,t.fine,t.coarse,t.wide,t.base,t.next_bucket,t.last) ∧
        t.compact = r.compact ∧ Holds s t (x.val / 64 + 1) by
    intro k r n h le size own
    obtain ⟨t,run,rest⟩ := loop_ k r n h le size own
    exact ⟨t,(Straight.pass run _).trans rfl,rest⟩
  intro k
  induction k with
  | zero =>
    intro r n h le size _
    have hn := h.1
    have stop : ¬ r.next_bucket ≤ UScalar.cast .Usize w := by change ¬ r.next_bucket.val ≤ _; omega
    refine ⟨r,?_,rfl,by rw [show x.val / 64 + 1 = n by omega]; exact h⟩
    rw [OrderedRadix.complete_loop,loop.eq_def]
    simp only [OrderedRadix.complete_loop.body,lift,bind_ok,shr,wshr,stop,ite_false]
  | succ k ih =>
    intro r n h le size own
    have hn := h.1
    have go : r.next_bucket ≤ UScalar.cast .Usize w := by change r.next_bucket.val ≤ _; omega
    obtain ⟨t,run,mode,_,next⟩ := assign f fits h (own n (by omega) (by omega)).symm (by omega)
    obtain ⟨u,rest,mode',done⟩ := ih t (n + 1) next (by omega) (by omega) fun i lo hi => own i (by omega) hi
    refine ⟨u,?_,mode'.trans mode,done⟩
    have body : OrderedRadix.complete_loop.body f x r = ok (ControlFlow.cont t) := by
      simp only [OrderedRadix.complete_loop.body,lift,bind_ok,shr,wshr,go,ite_true,run]
    rw [OrderedRadix.complete_loop,loop.eq_def]
    simp only [body,bind_ok]
    exact rest

/-- Fragments sorted by start, with no two at one offset. -/
def Sorted (items : List Item) : Prop := items.Pairwise fun a b => a.2.val < b.2.val

theorem step (items : List Item) (sorted : Sorted items) (x : Nat) :
    items.countP (fun a => decide (a.2.val ≤ x + 1)) ≤ items.countP (fun a => decide (a.2.val ≤ x)) + 1 := by
  induction items with
  | nil => simp
  | cons a l ih =>
    obtain ⟨above,rest⟩ := List.pairwise_cons.mp sorted
    have := ih rest
    simp only [List.countP_cons,decide_eq_true_eq]
    by_cases at_ : a.2.val ≤ x
    · simp only [at_,show a.2.val ≤ x + 1 by omega,ite_true]; omega
    · by_cases next : a.2.val ≤ x + 1
      · have none_ : l.countP (fun a => decide (a.2.val ≤ x + 1)) = 0 :=
          List.countP_eq_zero.mpr fun b hb => by have := above b hb; simp; omega
        simp only [at_,next,none_,ite_true,ite_false]; omega
      · simp only [at_,next,ite_false]; omega

theorem gap (items : List Item) (sorted : Sorted items) (x d : Nat) :
    items.countP (fun a => decide (a.2.val ≤ x)) ≤ items.countP (fun a => decide (a.2.val ≤ x + d)) ∧
    items.countP (fun a => decide (a.2.val ≤ x + d)) ≤ items.countP (fun a => decide (a.2.val ≤ x)) + d := by
  refine ⟨List.countP_mono_left fun a _ h => by simp at h ⊢; omega,?_⟩
  induction d with
  | zero => simp
  | succ d ih => have := step items sorted (x + d); rw [← Nat.add_assoc]; omega

theorem fits (items : List Item) (sorted : Sorted items) : Fits (owner items) := by
  intro i d hd
  have := gap items sorted (64 * i) (64 * d)
  rw [← Nat.mul_add] at this
  simp only [owner]; omega

/-- A window belongs to the fragment which starts by its first byte when the next one does not. -/
theorem owned (pre rest : List Item) (a : Item) (sorted : Sorted (pre ++ a :: rest)) (i : Nat) (lo : a.2.val ≤ 64 * i)
    (hi : ∀ b ∈ rest, 64 * i < b.2.val) : owner (pre ++ a :: rest) i = pre.length := by
  obtain ⟨_,_,before⟩ := List.pairwise_append.mp sorted
  have all : pre.countP (fun x => decide (x.2.val ≤ 64 * i)) = pre.length :=
    List.countP_eq_length.mpr fun b hb => by have := before b hb a (by simp); simp; omega
  have none_ : rest.countP (fun x => decide (x.2.val ≤ 64 * i)) = 0 :=
    List.countP_eq_zero.mpr fun b hb => by have := hi b hb; simp; omega
  simp [owner,List.countP_append,List.countP_cons,all,none_,lo]

def pushes (r : OrderedRadix) : List Item → Result OrderedRadix
  | [] => ok r
  | (f,x) :: rest => do
    let r ← OrderedRadix.push r f x
    pushes r rest

/-- Build the table for some fragments and complete it with the last of them. -/
def build (compact : Bool) (room : Std.Usize) (items : List Item) (last : Item) : Result OrderedRadix := do
  let r ← OrderedRadix.new compact room
  let r ← pushes r items
  OrderedRadix.complete r last.1 last.2

theorem pushes_run (all : List Item) (sorted : Sorted all) (number : ∀ (i : Nat) (a : Item), all[i]? = some a → a.1.val = i) :
    ∀ rest pre a r n, all = pre ++ a :: rest → r.last = some a → Holds (owner all) r n → n = (a.2.val + 63) / 64 →
    ∃ t last, pushes r rest = ok t ∧ t.compact = r.compact ∧ (a :: rest).getLast? = some last ∧ last.1.val + 1 = all.length ∧
      Holds (owner all) t ((last.2.val + 63) / 64) := by
  intro rest
  induction rest with
  | nil =>
    intro pre a r n split _ h isn
    have := number pre.length a (by rw [split]; simp)
    exact ⟨r,a,rfl,rfl,rfl,by rw [split,this]; simp,isn ▸ h⟩
  | cons b rest ih =>
    intro pre a r n split last h isn
    have ha : a.2.val < 2 ^ 32 := a.2.hBounds
    have order : a.2.val < b.2.val ∧ ∀ c ∈ rest, b.2.val < c.2.val := by
      have := (List.pairwise_append.mp (split ▸ sorted)).2.1
      have both := List.pairwise_cons.mp this
      exact ⟨both.1 b (by simp),(List.pairwise_cons.mp both.2).1⟩
    obtain ⟨t,run,last',mode,done⟩ := push b.1 b.2 a.1 a.2 (fits all sorted) h (by omega) last fun i lo hi => by
      rw [number pre.length a (by rw [split]; simp)]
      have := owned pre (b :: rest) a (split ▸ sorted) i (by omega) fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hi
        · have := order.2 c hc; omega
      rw [split]; exact this
    obtain ⟨u,z,run',mode',isz,count,done'⟩ := ih (pre ++ [a]) b t _ (by simp [split]) last' done (by omega)
    exact ⟨u,z,(Straight.pass run _).trans run',mode'.trans mode,by simpa using isz,count,done'⟩

/-- Every window up to the last fragment's own names the last fragment which starts by its first byte. -/
theorem table (compact : Bool) (room : Std.Usize) (first last : Item) (rest : List Item)
    (sorted : Sorted (first :: rest)) (number : ∀ (i : Nat) (a : Item), (first :: rest)[i]? = some a → a.1.val = i)
    (zero : first.2.val = 0) (end_ : (first :: rest).getLast? = some last) :
    ∃ t, build compact room (first :: rest) last = ok t ∧ t.compact = compact ∧
      Holds (owner (first :: rest)) t (last.2.val / 64 + 1) := by
  obtain ⟨r,run,mode,empty,start⟩ : ∃ r, OrderedRadix.new compact room = ok r ∧ r.compact = compact ∧ r.last = none ∧
      ∀ l, Holds (owner (first :: rest)) {r with last := l} 0 := by
    cases compact with
    | false => exact ⟨_,rfl,rfl,rfl,fun _ => ⟨rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]⟩⟩
    | true =>
      obtain ⟨c,div⟩ : ∃ c, core.num.Usize.div_ceil room BLOCK_BUCKETS = ok c := by
        simp [core.num.Usize.div_ceil,UScalar.div_ceil,BLOCK_BUCKETS]
      exact ⟨_,(Straight.pass div _).trans rfl,rfl,rfl,fun _ => ⟨rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]⟩⟩
  have opened : OrderedRadix.push r first.1 first.2 = ok {r with last := some first} := by
    simp only [OrderedRadix.push,empty]
  obtain ⟨t,z,run',mode',isz,count,done⟩ := pushes_run _ sorted number rest [] first {r with last := some first} 0 rfl rfl
    (start _) (by omega)
  obtain rfl : z = last := by rw [isz] at end_; exact Option.some.inj end_
  obtain ⟨u,run'',mode'',done'⟩ := complete z.1 z.2 (fits _ sorted) _ t _ done (by omega) rfl fun i lo hi => by
    obtain ⟨pre,split⟩ := List.getLast?_eq_some_iff.mp end_
    have := owned pre [] z (split ▸ sorted) i (by omega) (by simp)
    rw [split] at count ⊢
    rw [this]; simp at count; omega
  refine ⟨u,?_,mode''.trans (mode'.trans mode),done'⟩
  rw [build]
  exact (Straight.pass run _).trans ((Straight.pass (by rw [pushes]; exact (Straight.pass opened _).trans run') _).trans run'')

#print axioms table

end RadixSlots
