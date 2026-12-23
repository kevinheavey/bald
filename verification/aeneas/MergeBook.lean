import LayoutBinMergeDedup
import PartialLoop

/-! What a shard keeps: a list of placed fragments that lie one after another.
The newest is at the head. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core

/-- A fragment that owns its place in a shard. -/
structure Owned (K : Type) where
  key : K
  len : Nat
  out : Nat

/-- Every kept fragment ends before the older ones' successors start. -/
def Book {K : Type} : List (Owned K) → Nat → Prop
  | [], _ => True
  | e :: kept, top => e.out + e.len ≤ top ∧ Book kept e.out

theorem Book.raise {K : Type} {kept : List (Owned K)} {top more : Nat} (h : Book kept top) (le : top ≤ more) :
    Book kept more := by
  cases kept with
  | nil => trivial
  | cons e kept => exact ⟨h.1.trans le,h.2⟩

theorem Book.below {K : Type} {kept : List (Owned K)} {top : Nat} (h : Book kept top) :
    ∀ e ∈ kept, e.out + e.len ≤ top := by
  induction kept generalizing top with
  | nil => simp
  | cons x kept ih =>
    intro e me
    rcases List.mem_cons.mp me with rfl | me
    · exact h.1
    · have := ih h.2 e me
      have := h.1
      omega

/-- Different places do not overlap. -/
theorem Book.apart {K : Type} {kept : List (Owned K)} {top : Nat} (h : Book kept top) :
    ∀ a ∈ kept, ∀ b ∈ kept, a = b ∨ a.out + a.len ≤ b.out ∨ b.out + b.len ≤ a.out := by
  induction kept generalizing top with
  | nil => simp
  | cons x kept ih =>
    intro a ma b mb
    rcases List.mem_cons.mp ma with rfl | old <;> rcases List.mem_cons.mp mb with rfl | old'
    · exact .inl rfl
    · exact .inr (.inr (h.2.below b old'))
    · exact .inr (.inl (h.2.below a old))
    · exact ih h.2 a old b old'

theorem Book.add {K : Type} {kept : List (Owned K)} {top : Nat} (h : Book kept top) (e : Owned K)
    (after : top ≤ e.out) {next : Nat} (end_ : e.out + e.len ≤ next) : Book (e :: kept) next :=
  ⟨end_,h.raise after⟩

/-- Rounding up to a power of two. -/
theorem align_up_exact (v al : Std.U64) (pow : ∃ k, al.val = 2^k) (room : v.val + al.val ≤ 2^64) :
    Gives (bald_arithmetic.align_up_pow2 v al) fun out =>
      v.val ≤ out.val ∧ out.val < v.val + al.val ∧ out.val % al.val = 0 := by
  intro out ran
  unfold bald_arithmetic.align_up_pow2 at ran
  obtain ⟨k,eq⟩ := pow
  have some_ : 0 < al.val := by rw [eq]; positivity
  obtain ⟨m,run,wraps,less⟩ := Straight.minus64 al 1#u64 (by scalar_tac)
  have less : m.val = 2^k - 1 := by rw [← eq]; simpa using less
  simp only [run,wraps,bind_ok,lift] at ran
  -- The checked translation still has the assertion about the alignment.
  try obtain ⟨_,_,ran⟩ := bound ran
  try obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨w,_,wrap,sum⟩ := Straight.plus64 v m (by scalar_tac)
  have same : core.num.U64.wrapping_add v m = w := wrap
  rw [same] at ran
  have value : out.val = w.val / 2^k * 2^k := by
    have : w &&& ~~~m = out := by simpa using ran
    subst this
    have small : w.val < 2^64 := by scalar_tac
    have : (w &&& ~~~m).val = w.val &&& (2^64 - 1 - (2^k - 1)) := by
      rw [← less]
      show (w.bv &&& ~~~m.bv).toNat = _
      simp [BitVec.toNat_and,BitVec.toNat_not]
    rw [this]
    refine Nat.eq_of_testBit_eq fun i => ?_
    have fits : 2^k ≤ 2^64 := by rw [← eq]; scalar_tac
    have le : k ≤ 64 := (Nat.pow_le_pow_iff_right (by decide)).mp fits
    rw [show 2^64 - 1 - (2^k - 1) = 2^64 - ((2^k - 1) + 1) by omega,Nat.testBit_and,
      Nat.testBit_two_pow_sub_succ (by have := Nat.two_pow_pos k; omega),Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one]
    by_cases low : k ≤ i
    · by_cases high : i < 64
      · simp [low,high,Nat.not_lt.mpr low,Nat.testBit_div_two_pow,Nat.sub_add_cancel low]
      · have : w.val < 2^i := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow this,Nat.testBit_div_two_pow,Nat.sub_add_cancel low]
    · simp [low,Nat.not_le.mp low]
  rw [eq,value]
  rw [sum,less]
  have pos := Nat.two_pow_pos k
  have parts := Nat.div_add_mod (v.val + (2^k - 1)) (2^k)
  have rest := Nat.mod_lt (v.val + (2^k - 1)) pos
  rw [Nat.mul_comm] at parts
  exact ⟨by omega,by omega,Nat.mul_mod_left ..⟩

/-- The word that a compact result stores. -/
theorem tagged (out : Std.U64) (owned : Bool) (small : out.val < 2^31) :
    Gives (dedup_result out owned) fun word => word.val = out.val + if owned then 2^31 else 0 := by
  have tag : DEDUP_OWNED = ok 2147483648#u32 := by unfold DEDUP_OWNED; rfl
  unfold dedup_result
  simp only [tag,bind_ok,lift]
  try refine Gives.step (m := massert _) fun _ _ => ?_
  have cut : (UScalar.cast .U32 out).val = out.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (small.trans (by decide))
  cases owned
  · simp only [Bool.false_eq_true,ite_false,bind_ok]
    refine Gives.ret ?_
    simp [cut]
  · simp only [ite_true,bind_ok]
    refine Gives.ret ?_
    simp only [UScalar.val_or,cut]
    exact (Nat.or_comm ..).trans (by
      have := Nat.two_pow_add_eq_or_of_lt small 1
      simp only [Nat.mul_one] at this
      exact this.symm.trans (Nat.add_comm ..))

/-- The bytes that a scanned fragment covers. -/
def Covers (data : Slice Std.U8) (long : Slice LongFrag) (f : FragScan) (bytes : List Std.U8) : Prop :=
  ∃ l, FragScan.len f long = ok l ∧ f.in_off.val + l.val ≤ data.val.length ∧
    bytes = (data.val.drop f.in_off.val).take l.val

theorem Covers.unique {data : Slice Std.U8} {long : Slice LongFrag} {f : FragScan} {a b : List Std.U8}
    (x : Covers data long f a) (y : Covers data long f b) : a = b := by
  obtain ⟨l,len,_,rfl⟩ := x
  obtain ⟨m,len',_,rfl⟩ := y
  have : l = m := by simpa [len] using len'
  rw [this]

theorem small_size (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem cut_out (data s frag : Slice Std.U8) (f : FragScan) (l : Std.U32) (long : Slice LongFrag) (len : FragScan.len f long = ok l)
    (one : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data
      { start := UScalar.cast .Usize f.in_off } = ok s)
    (two : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := UScalar.cast .Usize l } = ok frag) : Covers data long f frag.val ∧ frag.val.length = l.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at one two
  split at one <;> simp at one
  split at two <;> simp at two
  rename_i lo hi
  subst one two
  simp only [small_size,Slice.length,Slice.getElem!_val_drop,List.length_drop] at lo hi
  have hi : l.val ≤ data.val.length - f.in_off.val := by
    simpa [UScalar.le_equiv,small_size] using hi
  refine ⟨⟨l,len,by omega,?_⟩,?_⟩
  · simp [small_size]
  · simp [small_size]
    omega

/-- Two iterators that advance together over equally long slices. -/
theorem next_pair {A B : Type} {z : core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)}
    (same : z.fst.slice.val.length = z.snd.slice.val.length) (at_ : z.fst.i = z.snd.i) :
    Gives (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter A) (core.iter.traits.iterator.IteratorSliceIter B) z) fun r =>
      (r.1 = none → z.fst.slice.val.length ≤ z.fst.i) ∧ ∀ p, r.1 = some p →
        z.fst.slice.val[z.fst.i]? = some p.1 ∧ z.snd.slice.val[z.fst.i]? = some p.2 ∧
        r.2.fst.slice = z.fst.slice ∧ r.2.snd.slice = z.snd.slice ∧ r.2.fst.i = z.fst.i + 1 ∧ r.2.snd.i = z.fst.i + 1 := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  refine Gives.step fun x ran => ?_
  obtain ⟨keep,stop,go⟩ := next_element x ran
  obtain ⟨o,rest⟩ := x
  cases o with
  | none => exact Gives.ret ⟨fun _ => (stop rfl).1,fun p eq => by cases eq⟩
  | some a =>
    refine Gives.step fun y ran' => ?_
    obtain ⟨keep',stop',go'⟩ := next_element y ran'
    obtain ⟨o',rest'⟩ := y
    cases o' with
    | none => exact Gives.ret ⟨fun _ => by have := (stop' rfl).1; omega,fun p eq => by cases eq⟩
    | some b =>
      refine Gives.ret ⟨fun eq => (by cases eq),fun p eq => ?_⟩
      cases eq
      exact ⟨(go a rfl).1,by rw [at_]; exact (go' b rfl).1,keep,keep',(go a rfl).2,by rw [at_]; exact (go' b rfl).2⟩

/-- What is left of a budget for the fragments from here on. -/
def left_over (size : FragScan → Nat) (align : Nat) (own : List FragScan) (k : Nat) : Nat :=
  ((own.drop k).map fun f => size f + align).sum

theorem left_step {size : FragScan → Nat} {align : Nat} {own : List FragScan} {k : Nat} {f : FragScan}
    (at_ : own[k]? = some f) : left_over size align own k = size f + align + left_over size align own (k+1) := by
  unfold left_over
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.drop_eq_getElem_cons lt,eq]
  simp

theorem even_out {x a : Nat} (pow : ∃ k, a = 2^k) (h : x &&& (a - 1) = 0) : x % a = 0 := by
  obtain ⟨k,rfl⟩ := pow
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h

/-- All that one call adds to a shard. -/
structure Merged {K : Type} (Place : Owned K → FragScan → Nat → Bool → Prop) (own : List FragScan) (words : List Nat)
    (kept after : List (Owned K)) (upto : Nat) : Prop where
  grows : kept <:+ after
  each : ∀ (k : Nat), k < upto → ∀ (f : FragScan) (w : Nat), own[k]? = some f → words[k]? = some w → ∃ e ∈ after, ∃ owned, Place e f w owned
  owner : ∀ e ∈ after, e ∈ kept ∨ ∃ (k : Nat) (f : FragScan) (w : Nat), own[k]? = some f ∧ words[k]? = some w ∧ Place e f w true

theorem Merged.same {K : Type} {Place : Owned K → FragScan → Nat → Bool → Prop} {own : List FragScan} {words : List Nat}
    {kept after : List (Owned K)} {k : Nat} (h : Merged Place own words kept after k) {e : Owned K} (me : e ∈ after)
    {f : FragScan} {w : Nat} (at_ : own[k]? = some f) (at' : words[k]? = some w) {owned : Bool} (place : Place e f w owned) :
    Merged Place own words kept after (k+1) := by
  refine ⟨h.grows,fun j lt g v atg atv => ?_,h.owner⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
  · exact h.each j lt g v atg atv
  · rw [at_] at atg; rw [at'] at atv; cases atg; cases atv
    exact ⟨e,me,owned,place⟩

theorem Merged.new {K : Type} {Place : Owned K → FragScan → Nat → Bool → Prop} {own : List FragScan} {words : List Nat}
    {kept after : List (Owned K)} {k : Nat} (h : Merged Place own words kept after k) (e : Owned K)
    {f : FragScan} {w : Nat} (at_ : own[k]? = some f) (at' : words[k]? = some w) (place : Place e f w true) :
    Merged Place own words kept (e :: after) (k+1) := by
  refine Merged.same ⟨h.grows.trans (List.suffix_cons ..),fun j lt g v atg atv => ?_,fun x mx => ?_⟩ (List.mem_cons_self ..) at_ at' place
  · obtain ⟨x,mx,rest⟩ := h.each j lt g v atg atv
    exact ⟨x,List.mem_cons_of_mem _ mx,rest⟩
  · rcases List.mem_cons.mp mx with rfl | mx
    · exact .inr ⟨k,f,w,at_,at',place⟩
    · exact h.owner x mx

theorem start_slice {T : Type} (s : Slice T) : Gives (core.slice.Slice.iter s) fun a => a = ⟨s,0⟩ := by
  intro a ran
  have : ok ⟨s,0⟩ = ok a := ran
  simpa using this.symm

theorem start_pair {A B : Type} (a : core.slice.iter.Iter A) (s : Slice B) :
    Gives (core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter A)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B) a s) fun z => z = ⟨a,⟨s,0⟩⟩ := by
  intro z ran
  have made := core.iter.traits.iterator.Iterator.zip.trait_default.spec (core.iter.traits.iterator.IteratorSliceIter A)
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B) a s
      ⟨⟨s,0⟩,by simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]⟩
  obtain ⟨w,run,one,two⟩ := Straight.result made
  rw [ran] at run
  have : z = w := by simpa using run
  subst this
  have two : z.snd = ⟨s,0⟩ := by
    simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at two
    obtain ⟨_,a,b⟩ := two
    simp_all
  cases z
  simp_all

theorem start_count {I T : Type} (inst : core.iter.traits.iterator.Iterator I T) (i : I) :
    Gives (core.iter.traits.iterator.Iterator.enumerate.trait_default inst i) fun a => a.iter = i := by
  intro a ran
  obtain ⟨e,run,eq,_⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec inst i)
  rw [ran] at run
  have : a = e := by simpa using run
  rw [this,eq]

theorem counted {I T : Type} {inst : core.iter.traits.iterator.Iterator I T} {it : core.iter.adapters.enumerate.Enumerate I} :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next inst it) fun r =>
      ∃ o, inst.next it.iter = ok (o,r.2.iter) ∧ o = r.1.map Prod.snd := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine Gives.step fun x ran => ?_
  obtain ⟨o,rest⟩ := x
  cases o with
  | none => exact Gives.ret ⟨none,ran,rfl⟩
  | some y => exact Gives.step fun c _ => Gives.ret ⟨some y,ran,rfl⟩

theorem fixed_align (check : Bool) (align al : Std.U64) (one : check = false → align.val = 1)
    (fixed : fragment_align check align = ok al) : align = al := by
  unfold fragment_align at fixed
  cases check
  · simp only [Bool.not_false,Bool.false_eq_true,false_or,ite_false] at fixed
    try obtain ⟨_,_,fixed⟩ := bound fixed
    try obtain ⟨_,_,fixed⟩ := bound fixed
    have : 1#u64 = al := by simpa using fixed
    rw [← this]
    exact (UScalar.eq_equiv _ _).mpr (by simpa using one rfl)
  · try obtain ⟨_,_,fixed⟩ := bound fixed
    try obtain ⟨_,_,fixed⟩ := bound fixed
    have : align = al := by simpa using fixed
    exact this

theorem same_length {A B : Type} (a : Slice A) (b : Slice B) (u : Unit) (equal : massert (Slice.len a = Slice.len b) = ok u) :
    a.val.length = b.val.length := by
  unfold massert at equal
  split at equal
  · rename_i eq
    have := congrArg UScalar.val eq
    simpa using this
  · simp at equal

#print axioms align_up_exact
#print axioms tagged
end bald_layout_bin_merge_dedup
