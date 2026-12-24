import OutputDynMeta
import LoopRounds
import PartialLoop
import LeFields

/-! The `.gnu.hash` table of a full link. `write_gnu_table` fills the bytes of the section in place. A loader that starts at the
bucket of a hash finds the symbols with it, and the filter lets it pass. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_meta
open PartialLoop (Gives)
open LeFields (word)
namespace GnuTable
set_option linter.unusedSimpArgs false

/-! # The table as numbers -/

/-- The first symbol of a bucket starts it, and an empty one has 0. -/
def Starts (buckets first : Nat) (hashes : List Nat) (at_ : Nat → Nat) : Prop := ∀ b < buckets,
  (at_ b = 0 ∧ ∀ h ∈ hashes, h % buckets ≠ b) ∨
    ∃ m h, at_ b = first+m ∧ hashes[m]? = some h ∧ h % buckets = b ∧ ∀ k < m, ∀ g, hashes[k]? = some g → g % buckets ≠ b

/-- The next symbol is in another bucket. -/
def Ends (buckets : Nat) (hashes : List Nat) (n : Nat) : Prop := ∃ here next, hashes[n]? = some here ∧ hashes[n+1]? = some next ∧
  next % buckets ≠ here % buckets

/-- Each symbol has its hash. The lowest bit says instead whether the bucket ends here. `closed` is for the last symbol. -/
def Chained (buckets : Nat) (hashes : List Nat) (closed : Prop) (at_ : Nat → Nat) : Prop := ∀ n h, hashes[n]? = some h →
  at_ n / 2 = h/2 ∧ (at_ n % 2 = 1 ↔ Ends buckets hashes n ∨ closed ∧ n+1 = hashes.length)

/-- Symbols are in the order of their buckets. -/
def Ordered (buckets : Nat) (hashes : List Nat) : Prop := hashes.Pairwise fun a b => a % buckets ≤ b % buckets

theorem starts_nil (buckets first : Nat) (at_ : Nat → Nat) (empty : ∀ b < buckets, at_ b = 0) : Starts buckets first [] at_ :=
  fun b lt => .inl ⟨empty b lt,by simp⟩

/-- One more symbol in the bucket of the one before. -/
theorem starts_same {buckets first h last : Nat} {hashes : List Nat} {at_ : Nat → Nat} (was : Starts buckets first hashes at_)
    (before : hashes.getLast? = some last) (same : last % buckets = h % buckets) : Starts buckets first (hashes ++ [h]) at_ := by
  intro b lt
  rcases was b lt with ⟨zero,none_⟩ | ⟨m,g,is,at',b_,least⟩
  · refine .inl ⟨zero,fun g mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact none_ g mem
    · obtain rfl : g = h := by simpa using mem
      rw [← same]
      exact none_ last (List.mem_of_getLast? before)
  · have lt' := (List.getElem?_eq_some_iff.mp at').1
    refine .inr ⟨m,g,is,by rw [List.getElem?_append_left lt']; exact at',b_,fun k lk g' at'' => least k lk g' ?_⟩
    rwa [List.getElem?_append_left (by omega)] at at''

/-- The first symbol of a later bucket. -/
theorem starts_new {buckets first h : Nat} {hashes : List Nat} {at_ at' : Nat → Nat} (was : Starts buckets first hashes at_)
    (later : ∀ g ∈ hashes, g % buckets < h % buckets) (put : at' (h % buckets) = first+hashes.length)
    (rest : ∀ b, b ≠ h % buckets → b < buckets → at' b = at_ b) : Starts buckets first (hashes ++ [h]) at' := by
  intro b lt
  by_cases here : b = h % buckets
  · subst here
    refine .inr ⟨hashes.length,h,put,by simp,rfl,fun k lk g at_ => ?_⟩
    rw [List.getElem?_append_left lk] at at_
    exact Nat.ne_of_lt (later g (List.mem_of_getElem? at_))
  · rw [rest b here lt]
    rcases was b lt with ⟨zero,none_⟩ | ⟨m,g,is,at',b_,least⟩
    · refine .inl ⟨zero,fun g mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact none_ g mem
      · obtain rfl : g = h := by simpa using mem
        exact fun e => here e.symm
    · have lt' := (List.getElem?_eq_some_iff.mp at').1
      refine .inr ⟨m,g,is,by rw [List.getElem?_append_left lt']; exact at',b_,fun k lk g' at'' => least k lk g' ?_⟩
      rwa [List.getElem?_append_left (by omega)] at at''

theorem ends_old {buckets h : Nat} {hashes : List Nat} {n : Nat} (lt : n+1 < hashes.length) :
    Ends buckets (hashes ++ [h]) n ↔ Ends buckets hashes n := by
  unfold Ends
  rw [List.getElem?_append_left (by omega),List.getElem?_append_left lt]

/-- One more symbol at the end of the chains. The one before is marked if the bucket changes. -/
theorem chained_more {buckets h : Nat} {hashes : List Nat} {at_ at' : Nat → Nat} (was : Chained buckets hashes False at_)
    (put : at' hashes.length = 2*(h/2)) (rest : ∀ n, n+1 < hashes.length → at' n = at_ n)
    (mark : ∀ n last, n+1 = hashes.length → hashes.getLast? = some last →
      (last % buckets ≠ h % buckets → at' n = at_ n + 1) ∧ (last % buckets = h % buckets → at' n = at_ n)) :
    Chained buckets (hashes ++ [h]) False at' := by
  intro n g is
  by_cases old : n < hashes.length
  · rw [List.getElem?_append_left old] at is
    obtain ⟨high,low⟩ := was n g is
    simp only [false_and,or_false] at low ⊢
    by_cases inner : n+1 < hashes.length
    · rw [rest n inner,ends_old inner]
      exact ⟨high,low⟩
    · have end_ : n+1 = hashes.length := by omega
      have last : hashes.getLast? = some g := by rw [List.getLast?_eq_getElem?,← is]; congr 1; omega
      have no : ¬ Ends buckets hashes n := by
        rintro ⟨_,_,_,past,_⟩
        rw [List.getElem?_eq_none (by omega)] at past; cases past
      have yes : Ends buckets (hashes ++ [h]) n ↔ g % buckets ≠ h % buckets := by
        unfold Ends
        rw [List.getElem?_append_left old,is,end_,List.getElem?_append_right (Nat.le_refl _)]
        simp [ne_comm]
      have := mark n g end_ last
      rw [yes]
      have low := mt low.mp no
      by_cases e : g % buckets = h % buckets
      · rw [this.2 e]; exact ⟨high,by simp [e,low]⟩
      · rw [this.1 e]; exact ⟨by omega,by simp [e]; omega⟩
  · have at_end : n = hashes.length := by
      have := (List.getElem?_eq_some_iff.mp is).1
      simp at this; omega
    subst at_end
    obtain rfl : h = g := by simpa using is
    have no : ¬ Ends buckets (hashes ++ [h]) hashes.length := by
      rintro ⟨_,_,_,past,_⟩
      rw [List.getElem?_eq_none (by simp)] at past; cases past
    rw [put]; simp [no]

/-- The last symbol is marked too. -/
theorem chained_closed {buckets : Nat} {hashes : List Nat} {at_ at' : Nat → Nat} (was : Chained buckets hashes False at_)
    (rest : ∀ n, n+1 < hashes.length → at' n = at_ n) (mark : ∀ n, n+1 = hashes.length → at' n = at_ n + 1) :
    Chained buckets hashes True at' := by
  intro n h is
  obtain ⟨high,low⟩ := was n h is
  have lt := (List.getElem?_eq_some_iff.mp is).1
  simp only [false_and,or_false,true_and] at low ⊢
  by_cases inner : n+1 < hashes.length
  · rw [rest n inner,low]
    exact ⟨high,by simp [show n+1 ≠ hashes.length by omega]⟩
  · have end_ : n+1 = hashes.length := by omega
    have no : ¬ Ends buckets hashes n := by
      rintro ⟨_,_,_,past,_⟩
      rw [List.getElem?_eq_none (by omega)] at past; cases past
    have low := mt low.mp no
    rw [mark n end_]
    exact ⟨by omega,by simp [end_]; omega⟩

/-! # Its bytes -/

private theorem odd (x : Std.U8) (even : x.val % 2 = 0) : (x ||| 1#u8).val = x.val+1 := by
  rw [UScalar.val_or,show (1#u8 : Std.U8).val = 1 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => rw [Nat.testBit_or]; simp [Nat.testBit_zero]; omega
  | succ i => rw [Nat.testBit_or,Nat.testBit_succ,Nat.testBit_succ 1,Nat.testBit_succ (x.val+1),show (x.val+1)/2 = x.val/2 by omega]; simp

private theorem word_cons (l : List Std.U8) (j : Nat) (x : Std.U8) (at_ : l[j]? = some x) :
    word l j = x.val + 256 * Stub.unsigned ((l.drop (j+1)).take 3) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [word,List.drop_eq_getElem_cons lt,is,List.take_succ_cons,Stub.unsigned]

/-- Set the lowest bit of an even word. -/
theorem word_marked (l : List Std.U8) (j : Nat) (x : Std.U8) (at_ : l[j]? = some x) (even : word l j % 2 = 0) :
    word (l.set j (x ||| 1#u8)) j = word l j + 1 := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have here := word_cons l j x at_
  rw [word_cons _ j (x ||| 1#u8) (by simp [lt]),here,odd x (by omega),List.drop_set_of_lt (by omega)]
  omega

theorem word_unmarked (l : List Std.U8) (j k : Nat) (y : Std.U8) (apart : k+4 ≤ j ∨ j < k) : word (l.set j y) k = word l k := by
  unfold word
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split_ifs with h
  · exact List.getElem?_set_ne (by omega)
  · rfl

/-- What the code writes to the table. -/
abbrev put32 := bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
  U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))

theorem put32_set (t : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val+4 ≤ t.val.length) :
    ∃ r, put32 t k v = ok r ∧ r.val = LeFields.set t.val k.val v := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.put t k v room
  refine ⟨r,?_,are⟩
  simp only [put32,bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
  change (core.slice.Slice.copy_from_slice core.marker.CopyU8 a (LeFields.bytes v) >>= fun s => ok (back s)) = ok r
  rw [copy]
  simp only [bind_tc_ok,put]

theorem mark_set (t : Slice Std.U8) (k : Std.Usize) (lt : k.val < t.val.length) : ∃ x r, Slice.index_usize t k = ok x ∧ t.val[k.val]? = some x ∧
    Slice.update t k (x ||| 1#u8) = ok r ∧ r.val = t.val.set k.val (x ||| 1#u8) := by
  obtain ⟨x,got,is⟩ := Straight.result (Slice.index_usize_spec t k (by simpa using lt))
  obtain ⟨r,put,are⟩ := Straight.result (Slice.update_spec t k (x ||| 1#u8) (by simpa using lt))
  refine ⟨x,r,got,?_,put,by rw [are]; simp⟩
  rw [is]; simp [lt]

/-! # One more symbol -/

variable {F : Type} (inst : core.ops.function.Fn F Std.Usize (core.result.Result Std.U32 anyhow.Error)) (f : F)

/-- What the loop has done for the first symbols. -/
structure Done (buckets first : Std.U32) (count filters bo co : Std.Usize) (old : List Std.U8) (hashes : List Std.U32) (k : Std.Usize)
    (table : Slice Std.U8) (filter : alloc.vec.Vec Std.U64) (previous : Option Std.U32) : Prop where
  place : k.val = hashes.length
  known : ∀ (i : Std.Usize) h, hashes[i.val]? = some h → inst.call f i = ok (.Ok h)
  size : table.val.length = co.val + 4*count.val
  /-- The filter is written at the end. -/
  head : ∀ j < bo.val, table.val[j]? = old[j]?
  starts : Starts buckets.val first.val (hashes.map UScalar.val) fun b => word table.val (bo.val+4*b)
  chained : Chained buckets.val (hashes.map UScalar.val) False fun n => word table.val (co.val+4*n)
  ordered : Ordered buckets.val (hashes.map UScalar.val)
  previous : previous.map UScalar.val = (hashes.map UScalar.val).getLast?.map (· % buckets.val)
  words : filter.val.length = filters.val
  bits : ∀ h ∈ hashes, ∃ w, filter.val[h.val/64 % filters.val]? = some w ∧ w.val.testBit (h.val%64) ∧ w.val.testBit (h.val/2^26 % 64)

private theorem left_over (x y : Std.U32) (nz : y.val ≠ 0) : ∃ z, x % y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (U32.rem_spec x (y := y) nz)
  exact ⟨z,run,by simpa using is⟩

private theorem divided (x y : Std.U32) (nz : y.val ≠ 0) : ∃ z, x / y = ok z ∧ z.val = x.val / y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (U32.div_spec x (y := y) nz)
  exact ⟨z,run,by simpa using is⟩

private theorem bit {k : Std.U32} (h : k.val < 64) : ∃ w, 1#u64 <<< k = ok w ∧
    Std.U64.wrapping_shl 1#u64 k = w ∧ ∀ i, w.val.testBit i = decide (i = k.val) := by
  refine ⟨_,Straight.shlBy 1#u64 k h,Straight.shlU64By 1#u64 k h,fun i => ?_⟩
  change ((1#64) <<< k.val).toNat.testBit i = _
  rw [BitVec.toNat_shiftLeft]
  change ((1 <<< k.val) % 2^64).testBit i = _
  rw [Nat.testBit_mod_two_pow,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases e : k.val = i
  · subst e; simp [h]
  · simpa [e] using fun h : i = k.val => e h.symm

private theorem masked (x n : Std.Usize) {k : Nat} (is : n.val + 1 = 2^k) : (x &&& n).val = x.val % (n.val + 1) := by
  rw [UScalar.val_and,is,show n.val = 2^k - 1 by omega,Nat.and_two_pow_sub_one_eq_mod]

private theorem to_size (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds ?_)
  scalar_tac

private theorem cleared (h : Std.U32) : (h &&& ~~~1#u32).val = 2*(h.val/2) := by
  have rest : (~~~1#u32 : Std.U32).val = 2^32 - 1 - 1 := rfl
  rw [UScalar.val_and,rest]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.sub_sub,Nat.testBit_two_pow_sub_succ (by decide)]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ (2*(h.val/2)),show 2*(h.val/2)/2 = h.val/2 by omega,← Nat.testBit_succ]
    by_cases small : i + 1 < 32
    · simp [small,Nat.testBit_succ]
    · have : h.val.testBit (i+1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.hBounds (Nat.pow_le_pow_right (by decide) (by simpa using small)))
      simp [this]

/-- A step of the loop fails, or it takes one more symbol. -/
theorem stepped {buckets first : Std.U32} {count filters bo co : Std.Usize} {old : List Std.U8} {hashes : List Std.U32} {k : Std.Usize}
    {table : Slice Std.U8} {filter : alloc.vec.Vec Std.U64} {previous : Option Std.U32}
    (some_ : buckets.val ≠ 0) (pow : ∃ n, filters.val = 2^n) (small : first.val+count.val ≤ 2^32) (co_ : co.val = bo.val+4*buckets.val)
    (was : Done inst f buckets first count filters bo co old hashes k table filter previous) (more : k.val < count.val) :
    Gives (write_gnu_table_loop0.body inst buckets 64#u32 first count f 8#usize filters bo co ⟨k,count⟩ table filter previous) fun r =>
      (∃ e t, r = done (core.result.Result.Err e,t)) ∨ ∃ (h : Std.U32) (k' : Std.Usize) (t : Slice Std.U8) (filter' : alloc.vec.Vec Std.U64)
        (previous' : Option Std.U32), r = cont (⟨k',count⟩,t,filter',previous') ∧
          Done inst f buckets first count filters bo co old (hashes ++ [h]) k' t filter' previous' := by
  obtain ⟨k',k_,next⟩ := LoopRounds.number k count more
  unfold write_gnu_table_loop0.body
  simp only [next,bind_ok,uncurry]
  refine Gives.step fun res called => ?_
  cases res with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine Gives.step fun r back => Gives.ret (.inl ?_)
    obtain ⟨v,_,back⟩ := PartialLoop.bound back
    obtain rfl : core.result.Result.Err v = r := by simpa using back
    exact ⟨_,_,rfl⟩
  | Ok h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain ⟨bucket,run,bucket_⟩ := left_over h buckets some_
    simp only [run,bind_ok]
    refine Gives.step fun late asked => ?_
    split
    · refine Gives.step fun a _ => Gives.step fun e _ => Gives.ret (.inl ⟨_,_,rfl⟩)
    rename_i early
    -- The bucket does not come before that of the last symbol.
    have order : ∀ last, (hashes.map UScalar.val).getLast? = some last → last % buckets.val ≤ h.val % buckets.val := by
      intro last is
      have p := was.previous
      rw [is] at p
      obtain ⟨q,rfl,q_⟩ := Option.map_eq_some_iff.mp p
      have : late = decide (q > bucket) := by
        simp only [core.option.Option.is_some_and,write_gnu_table.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at asked
        simpa using asked.symm
      rw [this] at early
      have : ¬ q.val > bucket.val := by simpa using early
      rw [← bucket_]; dsimp only at q_; omega
    have k32 : (UScalar.cast .U32 k : Std.U32).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (show k.val < 2^32 by omega)
    have wide := table.property
    have sized := was.size
    have inside : h.val % buckets.val < buckets.val := Nat.mod_lt _ (Nat.pos_of_ne_zero some_)
    have n_ : (hashes.map UScalar.val).length = k.val := by rw [List.length_map,was.place]
    refine Gives.step fun fresh asked' => ?_
    have fresh_ : fresh = true ↔ ∀ last, (hashes.map UScalar.val).getLast? = some last → last % buckets.val ≠ h.val % buckets.val := by
      have p := was.previous
      simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq] at asked'
      simp only [core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq] at asked'
      cases previous with
      | none =>
        obtain rfl : true = fresh := by simpa using asked'
        have none_ : (hashes.map UScalar.val).getLast? = none := by simpa using p.symm
        simp [none_]
      | some q =>
        obtain ⟨last,is,q_⟩ := Option.map_eq_some_iff.mp p.symm
        have : fresh = !decide (q.val = bucket.val) := by
          have := asked'.symm
          simpa [core.cmp.PartialEqU32,← UScalar.eq_equiv] using this
        rw [this]
        simp only [is,Option.some.injEq,forall_eq',q_,← bucket_,ne_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    refine Gives.step fun mid middle => ?_
    obtain ⟨t1,it⟩ := mid
    have mid_ : it = ⟨k',count⟩ ∧ t1.val.length = table.val.length ∧ (∀ j < bo.val, t1.val[j]? = old[j]?) ∧
        Starts buckets.val first.val (hashes.map UScalar.val ++ [h.val]) (fun b => word t1.val (bo.val+4*b)) ∧
        (∀ n, n+1 < k.val → word t1.val (co.val+4*n) = word table.val (co.val+4*n)) ∧
        (∀ n last, n+1 = k.val → (hashes.map UScalar.val).getLast? = some last →
          (last % buckets.val ≠ h.val % buckets.val → word t1.val (co.val+4*n) = word table.val (co.val+4*n) + 1) ∧
          (last % buckets.val = h.val % buckets.val → word t1.val (co.val+4*n) = word table.val (co.val+4*n))) := by
      by_cases new : fresh = true
      case neg =>
        simp only [new,Bool.false_eq_true,ite_false] at middle
        obtain ⟨rfl,rfl⟩ : t1 = table ∧ it = ⟨k',count⟩ := by simpa [eq_comm] using middle
        obtain ⟨last,is,same⟩ : ∃ last, (hashes.map UScalar.val).getLast? = some last ∧ last % buckets.val = h.val % buckets.val := by
          simpa using mt fresh_.mpr new
        refine ⟨rfl,rfl,was.head,starts_same was.starts is same,fun _ _ => rfl,fun n last' _ is' => ⟨fun no => ?_,fun _ => rfl⟩⟩
        rw [is] at is'; cases is'; exact absurd same no
      simp only [new,ite_true] at middle
      obtain ⟨i2,a2,b2,v2⟩ := Straight.timesSize 4#usize (UScalar.cast .Usize bucket) (by rw [to_size,bucket_]; simp; omega)
      obtain ⟨i3,a3,b3,v3⟩ := Straight.plusSize bo i2 (by rw [v2,to_size,bucket_]; simp; omega)
      obtain ⟨i5,a5,b5,v5⟩ := Straight.plus32 first (UScalar.cast .U32 k) (by rw [k32]; scalar_tac)
      have at3 : i3.val = bo.val+4*(h.val % buckets.val) := by rw [v3,v2,to_size,bucket_]; rfl
      -- The table after the mark on the last symbol.
      have marked : ∃ t0 : Slice Std.U8, put32 t0 i3 i5 = ok t1 ∧ it = ⟨k',count⟩ ∧ t0.val.length = table.val.length ∧
          (∀ j < co.val, t0.val[j]? = table.val[j]?) ∧
          (∀ n, n+1 < k.val → word t0.val (co.val+4*n) = word table.val (co.val+4*n)) ∧
          (∀ n, n+1 = k.val → word t0.val (co.val+4*n) = word table.val (co.val+4*n) + 1) := by
        by_cases zero : k.val = 0
        · have : (k != 0#usize) = false := by simp [bne,UScalar.eq_equiv,zero]
          simp only [this,Bool.false_eq_true,ite_false,bind_ok,lift,a2,b2,a3,b3,a5,b5] at middle
          obtain ⟨t,put,rest⟩ := PartialLoop.bound middle
          obtain ⟨rfl,rfl⟩ : t = t1 ∧ (⟨k',count⟩ : core.ops.range.Range Std.Usize) = it := by simpa using rest
          exact ⟨table,put,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun n e => by omega⟩
        · have : (k != 0#usize) = true := by simp [bne,UScalar.eq_equiv,zero]
          obtain ⟨j1,c1,d1,w1⟩ := Straight.minusSize k 1#usize (by simp; omega)
          obtain ⟨j2,c2,d2,w2⟩ := Straight.timesSize j1 4#usize (by rw [w1]; simp; omega)
          obtain ⟨j3,c3,d3,w3⟩ := Straight.plusSize co j2 (by rw [w2,w1]; simp; omega)
          have at_ : j3.val = co.val+4*(k.val-1) := by rw [w3,w2,w1]; simp; omega
          obtain ⟨x,t0,got,is,set_,are⟩ := mark_set table j3 (by omega)
          simp only [this,ite_true,bind_ok,lift,a2,b2,a3,b3,a5,b5,c1,d1,c2,d2,c3,d3,got,set_] at middle
          obtain ⟨t,put,rest⟩ := PartialLoop.bound middle
          obtain ⟨rfl,rfl⟩ : t = t1 ∧ (⟨k',count⟩ : core.ops.range.Range Std.Usize) = it := by simpa using rest
          refine ⟨t0,put,rfl,by rw [are,List.length_set],fun j lt => ?_,fun n lt => ?_,fun n e => ?_⟩
          · rw [are,List.getElem?_set_ne (by omega)]
          · rw [are]; exact word_unmarked _ _ _ _ (by omega)
          · have e' : co.val+4*n = j3.val := by omega
            rw [are,e']
            refine word_marked _ _ _ is ?_
            obtain ⟨g,here⟩ : ∃ g, (hashes.map UScalar.val)[n]? = some g := ⟨_,List.getElem?_eq_getElem (by omega)⟩
            have low := (was.chained n g here).2
            simp only [false_and,or_false] at low
            have no : ¬ Ends buckets.val (hashes.map UScalar.val) n := by
              rintro ⟨_,_,_,past,_⟩
              rw [List.getElem?_eq_none (by omega)] at past; cases past
            have := mt low.mp no
            rw [e'] at this
            omega
      obtain ⟨t0,put,rfl,size0,head0,rest0,mark0⟩ := marked
      obtain ⟨r,put',are⟩ := put32_set t0 i3 i5 (by omega)
      rw [put] at put'
      obtain rfl : t1 = r := by simpa using put'
      have four := LeFields.set_length t0.val i3.val i5
      have room : i3.val+4 ≤ t0.val.length := by omega
      have later : ∀ g ∈ hashes.map UScalar.val, g % buckets.val < h.val % buckets.val := by
        intro g mem
        obtain ⟨last,is⟩ : ∃ last, (hashes.map UScalar.val).getLast? = some last := by
          cases e : (hashes.map UScalar.val).getLast? with
          | none => rw [List.getLast?_eq_none_iff] at e; rw [e] at mem; cases mem
          | some last => exact ⟨last,rfl⟩
        have le := order last is
        have ne := fresh_.mp new last is
        have : g % buckets.val ≤ last % buckets.val := by
          obtain ⟨init,e⟩ := List.getLast?_eq_some_iff.mp is
          have o := was.ordered
          rw [e] at mem
          unfold Ordered at o
          rw [e,List.pairwise_append] at o
          rcases List.mem_append.mp mem with m | m
          · exact o.2.2 g m last (by simp)
          · obtain rfl : g = last := by simpa using m
            exact Nat.le_refl _
        omega
      refine ⟨rfl,by rw [are,four,size0],fun j lt => ?_,?_,fun n lt => ?_,fun n last e is => ⟨fun _ => ?_,fun same => absurd same (fresh_.mp new last is)⟩⟩
      · rw [are,LeFields.set_other _ _ _ _ room (by omega),head0 j (by omega),was.head j lt]
      · refine starts_new was.starts later ?_ fun b ne lt => ?_
        · rw [are,← at3,LeFields.word_self _ _ _ room,v5,k32,n_]
        · rw [are,LeFields.word_other _ _ _ _ room (by omega)]
          unfold word
          congr 1
          apply List.ext_getElem?
          intro i
          simp only [List.getElem?_take,List.getElem?_drop]
          split_ifs with small'
          · exact head0 _ (by omega)
          · rfl
      · rw [are,LeFields.word_other _ _ _ _ room (by omega),rest0 n lt]
      · rw [are,LeFields.word_other _ _ _ _ room (by omega),mark0 n e]
    obtain ⟨rfl,size1,head1,starts1,rest1,mark1⟩ := mid_
    obtain ⟨e,pow⟩ := pow
    have wide_ : 0 < 2^e := Nat.two_pow_pos e
    obtain ⟨i1,a1,v1⟩ := divided h 64#u32 (by decide)
    obtain ⟨i3,a3,b3,v3⟩ := Straight.minusSize filters 1#usize (by simp; omega)
    obtain ⟨i4,a4,v4⟩ := left_over h 64#u32 (by decide)
    obtain ⟨i5,a5,b5,v5⟩ := bit (k := i4) (by rw [v4]; exact Nat.mod_lt _ (by decide))
    have s26 : bald_elf_hash.GNU_HASH_SHIFT2 = 26#u32 := by unfold bald_elf_hash.GNU_HASH_SHIFT2; rfl
    have a8 := Straight.shrBy h 26#u32 (by decide)
    have b8 := Straight.shrU32By h 26#u32 (by decide)
    obtain ⟨i9,a9,v9⟩ := left_over ⟨h.bv >>> (26#u32 : Std.U32).val⟩ 64#u32 (by decide)
    obtain ⟨i10,a10,b10,v10⟩ := bit (k := i9) (by rw [v9]; exact Nat.mod_lt _ (by decide))
    obtain ⟨i13,a13,b13,v13⟩ := Straight.timesSize k 4#usize (by simp; omega)
    obtain ⟨i14,a14,b14,v14⟩ := Straight.plusSize co i13 (by rw [v13]; simp; omega)
    have at14 : i14.val = co.val+4*k.val := by rw [v14,v13]; simp; omega
    have word_ : ((UScalar.cast .Usize i1 : Std.Usize) &&& i3).val = h.val/64 % filters.val := by
      have one : (1#usize : Std.Usize).val = 1 := rfl
      rw [masked _ _ (k := e) (by omega),to_size,v1,show i3.val+1 = filters.val by omega]; rfl
    simp only [s26,a1,a3,b3,a4,a5,b5,a8,b8,a9,a10,b10,a13,b13,a14,b14,lift,bind_ok]
    refine Gives.step fun ⟨x,back⟩ got => ?_
    obtain ⟨there,back_⟩ := PartialLoop.got_mut _ got
    dsimp only at there back_ ⊢
    refine Gives.step fun ⟨y,back'⟩ got => ?_
    obtain ⟨there',back_'⟩ := PartialLoop.got_mut _ got
    dsimp only at there' back_' ⊢
    have in_filter := (List.getElem?_eq_some_iff.mp there).1
    rw [back_,List.getElem?_set_self in_filter] at there'
    obtain rfl : x ||| i5 = y := by simpa using there'
    obtain ⟨t2,put,are⟩ := put32_set t1 i14 (h &&& ~~~1#u32) (by omega)
    rw [show bald_binary_read.endian.ByteOrder.put_at.default _ _ _ t1 i14 (h &&& ~~~1#u32) = ok t2 from put]
    simp only [bind_ok]
    refine Gives.ret (Or.inr ⟨h,k',t2,_,some bucket,rfl,?_⟩)
    have room : i14.val+4 ≤ t1.val.length := by omega
    have filter_ : (back' (x ||| i5 ||| i10)).val = filter.val.set (h.val/64 % filters.val) (x ||| i5 ||| i10) := by
      rw [back_',back_,List.set_set,word_]
    have shifted : i9.val = h.val/2^26 % 64 := by
      rw [v9]
      change (h.bv >>> 26).toNat % 64 = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    have or_ (i : Nat) : (x ||| i5 ||| i10).val.testBit i = (x.val.testBit i || i5.val.testBit i || i10.val.testBit i) := by
      rw [UScalar.val_or,UScalar.val_or,Nat.testBit_or,Nat.testBit_or]
    rw [word_] at there in_filter
    have more_ : (hashes ++ [h]).map UScalar.val = hashes.map UScalar.val ++ [h.val] := by simp
    constructor
    · rw [k_,was.place]; simp
    · intro i g is
      by_cases old_ : i.val < hashes.length
      · rw [List.getElem?_append_left old_] at is; exact was.known i g is
      · have lt := (List.getElem?_eq_some_iff.mp is).1
        have e : i = k := UScalar.eq_of_val_eq (by have := was.place; simp at lt; omega)
        subst e
        have : h = g := by rw [was.place] at is; simpa using is
        exact this ▸ called
    · rw [are,LeFields.set_length]; omega
    · intro j lt
      rw [are,LeFields.set_other _ _ _ _ room (by omega)]; exact head1 j lt
    · rw [more_]
      intro b lt
      have := starts1 b lt
      dsimp only at this ⊢
      rw [are,LeFields.word_other _ _ _ _ room (by omega)]
      exact this
    · rw [more_]
      refine chained_more was.chained ?_ (fun n lt => ?_) (fun n last e is => ?_)
      · rw [are,n_,← at14,LeFields.word_self _ _ _ room,cleared]
      · rw [n_] at lt
        rw [are,LeFields.word_other _ _ _ _ room (by omega)]; exact rest1 n lt
      · rw [n_] at e
        rw [are,LeFields.word_other _ _ _ _ room (by omega)]; exact mark1 n last e is
    · rw [more_]
      unfold Ordered
      rw [List.pairwise_append]
      refine ⟨was.ordered,by simp,fun a mem b mem' => ?_⟩
      obtain rfl : b = h.val := by simpa using mem'
      obtain ⟨last,is⟩ : ∃ last, (hashes.map UScalar.val).getLast? = some last := by
        cases e : (hashes.map UScalar.val).getLast? with
        | none => rw [List.getLast?_eq_none_iff] at e; rw [e] at mem; cases mem
        | some last => exact ⟨last,rfl⟩
      obtain ⟨init,e⟩ := List.getLast?_eq_some_iff.mp is
      have o := was.ordered
      rw [e] at mem
      unfold Ordered at o
      rw [e,List.pairwise_append] at o
      rcases List.mem_append.mp mem with m | m
      · exact Nat.le_trans (o.2.2 a m last (by simp)) (order last is)
      · obtain rfl : a = last := by simpa using m
        exact order _ is
    · rw [more_]; simp [bucket_]
    · rw [filter_,List.length_set]; exact was.words
    · intro g mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨w,at_,one,two⟩ := was.bits g mem
        by_cases same : h.val/64 % filters.val = g.val/64 % filters.val
        · rw [← same,there] at at_
          obtain rfl : x = w := by simpa using at_
          refine ⟨x ||| i5 ||| i10,by rw [filter_,← same,List.getElem?_set_self in_filter],?_,?_⟩
          · rw [or_,one]; rfl
          · rw [or_,two]; rfl
        · exact ⟨w,by rw [filter_,List.getElem?_set_ne same]; exact at_,one,two⟩
      · obtain rfl : g = h := by simpa using mem
        refine ⟨x ||| i5 ||| i10,by rw [filter_,List.getElem?_set_self in_filter],?_,?_⟩ <;> rw [or_]
        · rw [v5,v4]; simp
        · rw [v10,shifted]; simp

/-! # The filter, and the whole table -/

/-- The eight-byte word at byte `k`. -/
def long (l : List Std.U8) (k : Nat) : Nat := Stub.unsigned ((l.drop k).take 8)

theorem long_same {a b : List Std.U8} {k : Nat} (same : ∀ j, k ≤ j → j < k+8 → a[j]? = b[j]?) : long a k = long b k := by
  unfold long
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split_ifs with h
  · exact same _ (by omega) (by omega)
  · rfl

theorem word_same {a b : List Std.U8} {k : Nat} (same : ∀ j, k ≤ j → j < k+4 → a[j]? = b[j]?) : word a k = word b k := by
  unfold word
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split_ifs with h
  · exact same _ (by omega) (by omega)
  · rfl

/-- The filter goes behind the first 16 bytes. -/
theorem copied (words : Slice Std.U64) (table : Slice Std.U8) (room : 16+8*words.val.length ≤ table.val.length) :
    Gives (write_gnu_table_loop0_loop0 ⟨⟨words,0⟩,0#usize⟩ table 8#usize) fun t => t.val.length = table.val.length ∧
      (∀ j, j < 16 ∨ 16+8*words.val.length ≤ j → t.val[j]? = table.val[j]?) ∧
      ∀ (n : Nat) (w : Std.U64), words.val[n]? = some w → long t.val (16+8*n) = w.val := by
  have wide := table.property
  unfold write_gnu_table_loop0_loop0
  refine Gives.loops (fun q => ∃ (n : Nat) (m : Std.Usize), q.1 = ⟨⟨words,n⟩,m⟩ ∧ m.val = n ∧ n ≤ words.val.length ∧ q.2.val.length = table.val.length ∧
      (∀ j, j < 16 ∨ 16+8*n ≤ j → q.2.val[j]? = table.val[j]?) ∧
      ∀ (i : Nat) (w : Std.U64), i < n → words.val[i]? = some w → long q.2.val (16+8*i) = w.val) ?_
    ⟨0,0#usize,rfl,rfl,Nat.zero_le _,rfl,fun _ _ => rfl,fun i w lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨it,t⟩ ⟨n,m,rfl,m_,le,size,out,done_⟩
  dsimp only at size out done_ ⊢
  unfold write_gnu_table_loop0_loop0.body
  cases rest : words.val.drop n with
  | nil =>
    have := LoopRounds.noItem words n rest
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,bind_ok,uncurry]
    have all_ : n = words.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    subst all_
    exact Gives.ret ⟨size,out,fun i w at_ => done_ i w (List.getElem?_eq_some_iff.mp at_).1 at_⟩
  | cons w ws =>
    have := LoopRounds.item words n w ws rest
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,bind_ok,uncurry]
    have here : words.val[n]? = some w := by
      have := congrArg (·[0]?) rest
      simpa using this
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨m',a0,b0,v0⟩ := Straight.plusSize m 1#usize (by simp; omega)
    obtain ⟨i1,a1,b1,v1⟩ := Straight.timesSize m 8#usize (by simp; omega)
    obtain ⟨i2,a2,b2,v2⟩ := Straight.plusSize 16#usize i1 (by simp [v1]; omega)
    have at_ : i2.val = 16+8*n := by rw [v2,v1,m_]; simp; omega
    have eight : (core.num.U64.to_le_bytes w).to_slice.val.length = 8 := by simp [Array.to_slice]
    have value_ : Stub.unsigned (core.num.U64.to_le_bytes w).to_slice.val = w.val := by
      simpa [Array.to_slice] using LeFields.value64 w
    obtain ⟨i3,p,back,r,a3,b3,cut,copy,put,are⟩ := LeFields.store t (core.num.U64.to_le_bytes w).to_slice i2 8#usize (by rw [eight]; rfl) (by simp; omega)
    have whole : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (core.num.U64.to_le_bytes w)
        { «end» := 8#usize } = ok (core.num.U64.to_le_bytes w).to_slice := by
      change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 8#usize } (core.num.U64.to_le_bytes w).to_slice = _
      have le : (8#usize : Std.Usize) ≤ (core.num.U64.to_le_bytes w).to_slice.length := by
        change 8 ≤ (core.num.U64.to_le_bytes w).to_slice.val.length; omega
      simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index,le,ite_true]
      refine congrArg ok (Slice.ext _ _ ?_)
      simp [List.slice]
    simp only [a0,b0,uncurry,a1,b1,a2,b2,a3,b3,cut,whole,lift,bind_ok]
    change Gives (core.slice.Slice.copy_from_slice core.marker.CopyU8 p (core.num.U64.to_le_bytes w).to_slice >>= _) _
    refine Gives.step fun _ q => ?_
    obtain rfl : _ = _ := by simpa [copy] using q
    generalize (core.num.U64.to_le_bytes w).to_slice = data at *
    have split_ : r.val = t.val.take i2.val ++ data.val ++ t.val.drop (i2.val+8) := by
      have fits : min data.val.length (t.val.length - i2.val) = 8 := by omega
      rw [are]; simp only [List.setSlice!,fits]
      rw [List.take_of_length_le (l := data.val) (by omega)]
    have length_ : r.val.length = t.val.length := by rw [split_]; simp; omega
    have other (j : Nat) (apart : j < i2.val ∨ i2.val+8 ≤ j) : r.val[j]? = t.val[j]? := by
      rw [split_]
      rcases apart with a | a
      · rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
        congr 1; simp; omega
    refine Gives.ret ⟨n+1,m',rfl,by rw [v0,m_]; rfl,lt,?_,fun j apart => ?_,fun i w' small at' => ?_⟩
    · rw [put,length_,size]
    · rw [put,other j (by omega)]; exact out j (by omega)
    · rw [put]
      by_cases e : i = n
      · subst e
        rw [here] at at'
        obtain rfl : w = w' := by simpa using at'
        rw [← value_,long,split_,List.append_assoc,← at_,List.drop_append_of_le_length (by simp; omega),List.drop_eq_nil_of_le (by simp),
          List.nil_append,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
      · rw [long_same fun j lo hi => other j (by omega)]
        exact done_ i w' (by omega) at'

/-- What the finished table says. `hashes` are those of the symbols from `first` on. -/
structure Filled (buckets first filters count : Nat) (hashes : List Nat) (table : List Std.U8) : Prop where
  size : table.length = 16+8*filters+4*buckets+4*count
  symbols : hashes.length = count
  buckets_ : word table 0 = buckets
  first_ : word table 4 = first
  filters_ : word table 8 = filters
  shift : word table 12 = 26
  ordered : Ordered buckets hashes
  starts : Starts buckets first hashes fun b => word table (16+8*filters+4*b)
  chained : Chained buckets hashes True fun n => word table (16+8*filters+4*buckets+4*n)
  /-- The filter lets each name pass. -/
  bits : ∀ h ∈ hashes, (long table (16+8*(h/64 % filters))).testBit (h%64) ∧ (long table (16+8*(h/64 % filters))).testBit (h/2^26 % 64)

/-- The end of the loop marks the last symbol and writes the filter. -/
theorem closed {buckets first : Std.U32} {count filters bo co : Std.Usize} {old : List Std.U8} {hashes : List Std.U32} {k : Std.Usize}
    {table : Slice Std.U8} {filter : alloc.vec.Vec Std.U64} {previous : Option Std.U32} (filters_ : 0 < filters.val)
    (bo_ : bo.val = 16+8*filters.val) (co_ : co.val = bo.val+4*buckets.val)
    (header : word old 0 = buckets.val ∧ word old 4 = first.val ∧ word old 8 = filters.val ∧ word old 12 = 26)
    (was : Done inst f buckets first count filters bo co old hashes k table filter previous) (end_ : k.val = count.val) :
    Gives (write_gnu_table_loop0.body inst buckets 64#u32 first count f 8#usize filters bo co ⟨k,count⟩ table filter previous) fun r =>
      ∃ t, r = done (core.result.Result.Ok (),t) ∧ Filled buckets.val first.val filters.val count.val (hashes.map UScalar.val) t.val := by
  have next := LoopRounds.noNumber k count (by omega)
  have wide := table.property
  have sized := was.size
  have n_ : (hashes.map UScalar.val).length = count.val := by rw [List.length_map,← was.place,end_]
  unfold write_gnu_table_loop0.body
  simp only [next,bind_ok,uncurry]
  refine Gives.step fun t0 marked => ?_
  have t0_ : t0.val.length = table.val.length ∧ (∀ j < co.val, t0.val[j]? = table.val[j]?) ∧
      Chained buckets.val (hashes.map UScalar.val) True fun n => word t0.val (co.val+4*n) := by
    by_cases zero : count.val = 0
    · have : (count != 0#usize) = false := by simp [bne,UScalar.eq_equiv,zero]
      simp only [this,Bool.false_eq_true,ite_false] at marked
      obtain rfl : table = t0 := by simpa using marked
      refine ⟨rfl,fun _ _ => rfl,fun n h is => ?_⟩
      have := (List.getElem?_eq_some_iff.mp is).1
      omega
    · have : (count != 0#usize) = true := by simp [bne,UScalar.eq_equiv,zero]
      obtain ⟨j1,c1,d1,w1⟩ := Straight.minusSize count 1#usize (by simp; omega)
      obtain ⟨j2,c2,d2,w2⟩ := Straight.timesSize j1 4#usize (by rw [w1]; simp; omega)
      obtain ⟨j3,c3,d3,w3⟩ := Straight.plusSize co j2 (by rw [w2,w1]; simp; omega)
      have at_ : j3.val = co.val+4*(count.val-1) := by rw [w3,w2,w1]; simp; omega
      obtain ⟨x,r,got,is,set_,are⟩ := mark_set table j3 (by omega)
      simp only [this,ite_true,bind_ok,lift,c1,d1,c2,d2,c3,d3,got,set_] at marked
      obtain rfl : r = t0 := by simpa using marked
      refine ⟨by rw [are,List.length_set],fun j lt => by rw [are,List.getElem?_set_ne (by omega)],?_⟩
      refine chained_closed was.chained (fun n lt => ?_) (fun n e => ?_)
      · rw [are]; exact word_unmarked _ _ _ _ (by omega)
      · have e' : co.val+4*n = j3.val := by omega
        rw [are,e']
        refine word_marked _ _ _ is ?_
        obtain ⟨g,here⟩ : ∃ g, (hashes.map UScalar.val)[n]? = some g := ⟨_,List.getElem?_eq_getElem (by omega)⟩
        have low := (was.chained n g here).2
        simp only [false_and,or_false] at low
        have no : ¬ Ends buckets.val (hashes.map UScalar.val) n := by
          rintro ⟨_,_,_,past,_⟩
          rw [List.getElem?_eq_none (by omega)] at past; cases past
        have := mt low.mp no
        rw [e'] at this
        omega
  obtain ⟨size0,same0,chained0⟩ := t0_
  refine Gives.step fun it start => Gives.step fun it' start' => ?_
  obtain rfl : (⟨filter.deref,0⟩ : core.slice.iter.Iter Std.U64) = it := by simpa [core.slice.Slice.iter] using start
  obtain rfl : (⟨⟨filter.deref,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64)) = it' := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using start'
  have deref_ : filter.deref.val = filter.val := by simp [alloc.vec.Vec.deref]
  have long_ : filter.deref.val.length = filters.val := by rw [deref_]; exact was.words
  refine Gives.step fun t ran => Gives.ret ⟨t,rfl,?_⟩
  obtain ⟨size1,same1,words⟩ := copied filter.deref t0 (by rw [long_]; omega) t ran
  rw [long_] at same1
  have low (j : Nat) (h : j < 16) : t.val[j]? = old[j]? := by
    rw [same1 j (.inl h),same0 j (by omega),was.head j (by omega)]
  obtain ⟨h0,h4,h8,h12⟩ := header
  constructor
  · omega
  · exact n_
  · rw [← h0]; exact word_same fun j _ _ => low j (by omega)
  · rw [← h4]; exact word_same fun j _ _ => low j (by omega)
  · rw [← h8]; exact word_same fun j _ _ => low j (by omega)
  · rw [← h12]; exact word_same fun j _ _ => low j (by omega)
  · exact was.ordered
  · intro b lt
    have := was.starts b lt
    dsimp only at this ⊢
    rw [← bo_,word_same (b := table.val) fun j lo hi => by rw [same1 j (.inr (by omega)),same0 j (by omega)]]
    exact this
  · intro n h is
    have := chained0 n h is
    dsimp only at this ⊢
    rw [← bo_,← co_,word_same (b := t0.val) fun j lo hi => same1 j (.inr (by omega))]
    exact this
  · intro h mem
    obtain ⟨g,mem',rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,at_,one,two⟩ := was.bits g mem'
    rw [words _ w (by rw [deref_]; exact at_)]
    exact ⟨one,two⟩

/-- If the function succeeds, the bytes are a table for the hashes that it asked for, whatever the section held before. -/
theorem filled (shape : bald_elf_hash.GnuHashShape) (first : Std.U32) (count : Std.Usize) (table : Slice Std.U8)
    (some_ : shape.nbucket.val ≠ 0) (pow : ∃ n, shape.mask_words.val = 2^n) (small : first.val+count.val ≤ 2^32)
    (size : table.val.length = 16+8*shape.mask_words.val+4*shape.nbucket.val+4*count.val) :
    Gives (write_gnu_table inst table shape 64#u32 first count f) fun r => ∀ u, r.1 = core.result.Result.Ok u →
      ∃ hashes : List Std.U32, (∀ (i : Std.Usize) h, hashes[i.val]? = some h → inst.call f i = ok (.Ok h)) ∧
        Filled shape.nbucket.val first.val shape.mask_words.val count.val (hashes.map UScalar.val) r.2.val := by
  have wide := table.property
  obtain ⟨e,pow⟩ := pow
  have some' : 0 < 2^e := Nat.two_pow_pos e
  obtain ⟨i,a0,v0⟩ := divided 64#u32 8#u32 (by decide)
  have word_ : (UScalar.cast .Usize i : Std.Usize) = 8#usize := UScalar.eq_of_val_eq (by rw [to_size,v0]; rfl)
  obtain ⟨i1,a1,b1,v1⟩ := Straight.timesSize 8#usize (UScalar.cast .Usize shape.mask_words) (by rw [to_size]; simp; omega)
  obtain ⟨bo,a2,b2,v2⟩ := Straight.plusSize 16#usize i1 (by rw [v1,to_size]; simp; omega)
  obtain ⟨i3,a3,b3,v3⟩ := Straight.timesSize 4#usize (UScalar.cast .Usize shape.nbucket) (by rw [to_size]; simp; omega)
  rw [to_size] at v1 v3
  have bo_ : bo.val = 16+8*shape.mask_words.val := by rw [v2,v1]; rfl
  obtain ⟨co,a4,b4,v4⟩ := Straight.plusSize bo i3 (by rw [v3]; simp; omega)
  have co_ : co.val = bo.val+4*shape.nbucket.val := by rw [v4,v3]; rfl
  obtain ⟨t1,p1,s1⟩ := put32_set table 0#usize shape.nbucket (by simp; omega)
  have l1 := LeFields.set_length table.val 0 shape.nbucket
  obtain ⟨t2,p2,s2⟩ := put32_set t1 4#usize first (by rw [s1]; simp; omega)
  obtain ⟨t3,p3,s3⟩ := put32_set t2 8#usize shape.mask_words (by rw [s2,LeFields.set_length,s1]; simp; omega)
  obtain ⟨t4,p4,s4⟩ := put32_set t3 12#usize 26#u32 (by rw [s3,LeFields.set_length,s2,LeFields.set_length,s1]; simp; omega)
  have s26 : bald_elf_hash.GNU_HASH_SHIFT2 = 26#u32 := by unfold bald_elf_hash.GNU_HASH_SHIFT2; rfl
  unfold write_gnu_table
  simp only [a0,word_,a1,b1,a2,b2,a3,b3,a4,b4,lift,bind_ok,s26]
  change Gives (put32 table 0#usize shape.nbucket >>= fun t1 => put32 t1 4#usize first >>= fun t2 => put32 t2 8#usize shape.mask_words >>= fun t3 =>
    put32 t3 12#usize 26#u32 >>= _) _
  refine Gives.step fun _ q1 => ?_
  obtain rfl : t1 = _ := by simpa [p1] using q1
  refine Gives.step fun _ q2 => ?_
  obtain rfl : t2 = _ := by simpa [p2] using q2
  refine Gives.step fun _ q3 => ?_
  obtain rfl : t3 = _ := by simpa [p3] using q3
  refine Gives.step fun _ q4 => ?_
  obtain rfl : t4 = _ := by simpa [p4] using q4
  have l4 : t4.val.length = table.val.length := by simp only [s4,s3,s2,s1,LeFields.set_length]
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨bo,co⟩ t4 (by change bo.val ≤ co.val; omega) (by change co.val ≤ t4.val.length; omega))
  have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) t4 {start := bo, «end» := co} = ok (a,back) := cut
  have len : a.val.length = co.val-bo.val := len
  simp only [cut,bind_ok,uncurry]
  obtain ⟨z,cleared_,-,zeros⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 a 0#u8 (by simp [core.clone.CloneU8]))
  obtain ⟨filter,made,filter_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 (UScalar.cast .Usize shape.mask_words) rfl)
  simp only [cleared_,made,bind_ok]
  have start_ : (back z).val = t4.val.setSlice! bo.val z.val := by rw [put,Slice.setSlice!_val]
  have mw_ := to_size shape.mask_words
  have zl : z.val.length = 4*shape.nbucket.val := by
    rw [zeros,List.length_replicate]; change a.val.length = _; omega
  have whole : (back z).val = t4.val.take bo.val ++ z.val ++ t4.val.drop co.val := by
    have fits : min z.val.length (t4.val.length - bo.val) = 4*shape.nbucket.val := by omega
    rw [start_]; simp only [List.setSlice!,fits]
    rw [List.take_of_length_le (l := z.val) (by omega),show bo.val+4*shape.nbucket.val = co.val by omega]
  have size5 : (back z).val.length = table.val.length := by rw [whole]; simp; omega
  have low (j : Nat) (h : j < bo.val) : (back z).val[j]? = t4.val[j]? := by
    rw [whole,List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt h]
  have empty : ∀ b < shape.nbucket.val, word (back z).val (bo.val+4*b) = 0 := by
    intro b lt
    have : ((back z).val.drop (bo.val+4*b)).take 4 = List.replicate 4 0#u8 := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take]
      split_ifs with small'
      · rw [List.getElem?_drop,whole,List.append_assoc,List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp; omega),zeros]
        simp only [List.getElem?_replicate,small',ite_true]
        rw [ite_eq_left]
        change _ < a.val.length
        simp; omega
      · simp [List.getElem?_replicate,small']
    rw [word,this]; rfl
  have header : word (back z).val 0 = shape.nbucket.val ∧ word (back z).val 4 = first.val ∧ word (back z).val 8 = shape.mask_words.val ∧
      word (back z).val 12 = 26 := by
    have r1 : 0+4 ≤ table.val.length := by omega
    have r2 : 4+4 ≤ t1.val.length := by rw [s1,LeFields.set_length]; omega
    have r3 : 8+4 ≤ t2.val.length := by rw [s2,LeFields.set_length,s1,LeFields.set_length]; omega
    have r4 : 12+4 ≤ t3.val.length := by rw [s3,LeFields.set_length,s2,LeFields.set_length,s1,LeFields.set_length]; omega
    have s1 : t1.val = LeFields.set table.val 0 shape.nbucket := s1
    have s2 : t2.val = LeFields.set t1.val 4 first := s2
    have s3 : t3.val = LeFields.set t2.val 8 shape.mask_words := s3
    have s4 : t4.val = LeFields.set t3.val 12 26#u32 := s4
    refine ⟨?_,?_,?_,?_⟩ <;> rw [word_same (b := t4.val) fun j lo hi => low j (by omega),s4]
    · rw [LeFields.word_other _ _ _ _ r4 (by omega),s3,LeFields.word_other _ _ _ _ r3 (by omega),s2,LeFields.word_other _ _ _ _ r2 (by omega),s1,
        LeFields.word_self _ _ _ r1]
    · rw [LeFields.word_other _ _ _ _ r4 (by omega),s3,LeFields.word_other _ _ _ _ r3 (by omega),s2,LeFields.word_self _ _ _ r2]
    · rw [LeFields.word_other _ _ _ _ r4 (by omega),s3,LeFields.word_self _ _ _ r3]
    · rw [LeFields.word_self _ _ _ r4]; rfl
  unfold write_gnu_table_loop0
  refine Gives.loops (fun q => ∃ (hashes : List Std.U32) (k : Std.Usize), q.1 = ⟨k,count⟩ ∧ k.val ≤ count.val ∧
      Done inst f shape.nbucket first count (UScalar.cast .Usize shape.mask_words) bo co (back z).val hashes k q.2.1 q.2.2.1 q.2.2.2) ?_ ?_
  · rintro ⟨it,t,g,p⟩ ⟨hashes,k,rfl,le,was⟩
    dsimp only at was ⊢
    by_cases more : k.val < count.val
    · refine Gives.imp (stepped inst f some_ ⟨e,by rw [mw_,pow]⟩ small co_ was more) fun r h => ?_
      rcases h with ⟨er,t',rfl⟩ | ⟨h,k',t',g',p',rfl,now⟩
      · intro u no; cases no
      · refine ⟨_,k',rfl,?_,now⟩
        have := now.place
        have := was.place
        simp at *; omega
    · refine Gives.imp (closed inst f (by rw [mw_]; omega) (by rw [mw_]; exact bo_) co_ (by rw [mw_]; exact header) was (by omega)) fun r h => ?_
      obtain ⟨t',rfl,done_⟩ := h
      intro u _
      exact ⟨hashes,was.known,by rw [mw_] at done_; exact done_⟩
  · refine ⟨[],0#usize,rfl,Nat.zero_le _,?_⟩
    constructor
    · rfl
    · intro i h is; simp at is
    · dsimp only; omega
    · exact fun _ _ => rfl
    · exact starts_nil _ _ _ empty
    · intro n h is; simp at is
    · exact List.Pairwise.nil
    · rfl
    · exact filter_.2
    · intro h mem; cases mem

#print axioms filled

end GnuTable
