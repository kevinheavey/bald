import PeIncrUnwinds
import Straight
import ScanOn

/-! The exception records that an incremental link reads from the old image: those of all functions that start in a range,
from a table of any size. The image is any function from file offsets to words. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_incr_unwinds
open bald_pe_incr_place.place (Unwind)
namespace UnwindRows
set_option linter.unusedSimpArgs false

variable {I : Type} [Foreign I]

/-- The word at an address of the image, through the output section that holds it. -/
def wordAt (get : Nat → Option Std.U32) (outputs : List (Std.U64 × Std.U64 × Std.U64)) (rva : Nat) : Option Std.U32 :=
  (outputs.find? fun o => decide (o.1.val ≤ rva ∧ rva < o.1.val + o.2.2.val)).bind fun o =>
    if o.2.1.val + (rva - o.1.val) ≤ Std.Usize.max then get (o.2.1.val + (rva - o.1.val)) else none

/-- A record. On ARM64 the low two bits mark packed data, which is all there is, and bit 20 of the unwind data a handler.
On x64 the upper five bits of the first byte are flags, for handlers and chained data. -/
def decode (get : Nat → Option Std.U32) (outputs : List (Std.U64 × Std.U64 × Std.U64)) (arm64 : Bool) (row : Std.U32 × Std.U32) : Option Unwind :=
  let begin_ := core.convert.num.FromU64U32.from row.1
  let data := core.convert.num.FromU64U32.from row.2
  if arm64 ∧ row.2.val % 4 ≠ 0 then some ⟨begin_,none,true⟩
  else (wordAt get outputs row.2.val).map fun w => ⟨begin_,some data,if arm64 then !w.val.testBit 20 else decide (w.val / 8 % 32 = 0)⟩

/-- No section wraps, in memory or in the file. -/
def Placed (outputs : List (Std.U64 × Std.U64 × Std.U64)) : Prop :=
  ∀ o ∈ outputs, o.1.val + o.2.2.val ≤ Std.U64.max ∧ o.2.1.val + o.2.2.val ≤ Std.U64.max

private theorem viewed {T : Type} (l : alloc.vec.Vec T) : l.deref.val = l.val := by simp [alloc.vec.Vec.deref]

theorem word_exact (r : Records) (get : Nat → Option Std.U32) (reads : ∀ x, bald_pe_incr_image.image.Image.read_u32 r.image x = ok (get x.val))
    (placed : Placed r.outputs.val) (rva : Std.U64) : Records.word r rva = ok (wordAt get r.outputs.val rva.val) := by
  obtain ⟨j,find⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter _)
    Records.word.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1TupleU64U64U64Bool rva
    (fun o => decide (o.1.val ≤ rva.val ∧ rva.val < o.1.val + o.2.2.val)) (IteratorStream.slice r.outputs.deref) (by
      rintro ⟨base,file,raw⟩ ho
      rw [viewed] at ho
      obtain ⟨e,add,wrap,ev⟩ := Straight.plus64 base raw (placed _ ho).1
      dsimp only [Records.word.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1TupleU64U64U64Bool]
      unfold Records.word.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1TupleU64U64U64Bool.call_mut
      simp only [uncurry,add,wrap,lift,bind_ok,ScanOn.within,ev])
  rw [viewed] at find
  unfold Records.word wordAt
  simp only [core.slice.Slice.iter,core.slice.iter.IteratorSliceIter.find,find,bind_ok,bind_tc_ok,uncurry]
  cases h : r.outputs.val.find? (fun o => decide (o.1.val ≤ rva.val ∧ rva.val < o.1.val + o.2.2.val)) with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some o =>
    obtain ⟨base,file,raw⟩ := o
    have inside := List.find?_some h
    simp only [decide_eq_true_eq] at inside
    have room := (placed _ (List.mem_of_find?_eq_some h)).2
    simp only at room
    obtain ⟨d,sub,wsub,dv⟩ := Straight.minus64 rva base inside.1
    obtain ⟨f,add,wadd,fv⟩ := Straight.plus64 file d (by omega)
    simp only [core.option.Try.branch,bind_ok,bind_tc_ok,uncurry,sub,wsub,add,wadd,lift,Option.bind]
    rw [← dv,← fv]
    unfold core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from core.num.tryFromUScalar
    have top : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits]
    rw [top]
    by_cases k : f.val ≤ Std.Usize.max
    · have cv : (UScalar.cast .Usize f).val = f.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have := Nat.two_pow_pos UScalarTy.Usize.numBits
        simp only [Std.Usize.max,Std.Usize.numBits] at k; omega
      simp [k,core.result.Result.ok,reads,cv]
    · simp [k,core.result.Result.ok,core.option.FromResidual.from_residual]

/-- A mask of `n` bits from bit `k` on keeps that field. -/
private theorem field (x n k : Nat) : x &&& (2 ^ n - 1) * 2 ^ k = x / 2 ^ k % 2 ^ n * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_mul_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases a : k ≤ i
  · rw [show i - k + k = i by omega]
    by_cases b : i - k < n <;> simp [a,b]
  · simp [a]

private theorem clear (w m : Std.U32) (v : Nat) (is : w.val &&& m.val = v) : (w &&& m = 0#u32) = (v = 0) := by
  rw [← is]
  exact propext (UScalar.eq_equiv _ _)

theorem record_exact (r : Records) (get : Nat → Option Std.U32) (reads : ∀ x, bald_pe_incr_image.image.Image.read_u32 r.image x = ok (get x.val))
    (placed : Placed r.outputs.val) (row : Std.U32 × Std.U32) :
    Records.record r (core.convert.num.FromU64U32.from row.1) row.2 = ok (decode get r.outputs.val r.arm64 row) := by
  obtain ⟨a,b⟩ := row
  have bv : (core.convert.num.FromU64U32.from b).val = b.val := core.convert.num.FromU64U32.from_val_eq b
  have low : (b &&& 3#u32 != 0#u32) = decide (b.val % 4 ≠ 0) := by
    have h := clear b 3#u32 (b.val % 4) (Nat.and_two_pow_sub_one_eq_mod b.val 2)
    by_cases k : b.val % 4 = 0
    · rw [bne_eq_false_iff_eq.mpr (h ▸ k)]; simp [k]
    · rw [bne_iff_ne.mpr (fun e => k (h ▸ e))]; simp [k]
  have flags : ∀ w : Std.U32, decide (w &&& 248#u32 = 0#u32) = decide (w.val / 8 % 32 = 0) := by
    intro w
    apply decide_eq_decide.mpr
    rw [clear w 248#u32 (w.val / 8 % 32 * 8) (field w.val 5 3)]
    omega
  have mask : (1#u32 <<< 20#i32 : Result Std.U32) = ok 1048576#u32 :=
    (Straight.shl _ _ (by decide)).trans (congrArg ok (by decide +kernel))
  have mask' : Std.U32.wrapping_shl 1#u32 (IScalar.hcast .U32 20#i32) = 1048576#u32 := by decide +kernel
  have handler : ∀ w : Std.U32, decide (w &&& 1048576#u32 = 0#u32) = !w.val.testBit 20 := by
    intro w
    have h := clear w 1048576#u32 (w.val / 2 ^ 20 % 2 * 2 ^ 20) (field w.val 1 20)
    have t : w.val.testBit 20 = decide (w.val / 2 ^ 20 % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq]
    rw [t]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    rw [h]; omega
  unfold Records.record decode
  simp only [word_exact r get reads placed,bv,low,lift,bind_ok,bind_tc_ok,mask,mask']
  cases r.arm64 <;> by_cases h : b.val % 4 = 0 <;> cases wordAt get r.outputs.val b.val <;>
    simp [h,core.option.Try.branch,core.option.FromResidual.from_residual,flags,handler]

/-- Row `i` of the table is there, with its first and last word. -/
def Table (get : Nat → Option Std.U32) (at_ size : Nat) (rows : List (Std.U32 × Std.U32)) : Prop :=
  ∀ i (h : i < rows.length), get (at_ + i * size) = some rows[i].1 ∧ get (at_ + i * size + size - 4) = some rows[i].2

private theorem begin_exact (r : Records) (get : Nat → Option Std.U32) (reads : ∀ x, bald_pe_incr_image.image.Image.read_u32 r.image x = ok (get x.val))
    (at_ size i : Std.Usize) (fits : at_.val + i.val * size.val ≤ Std.Usize.max) :
    Records.begin r at_ size i = ok ((get (at_.val + i.val * size.val)).map core.convert.num.FromU64U32.from) := by
  obtain ⟨m,mul,wmul,mv⟩ := Straight.timesSize i size (by omega)
  obtain ⟨n,add,wadd,nv⟩ := Straight.plusSize at_ m (by omega)
  unfold Records.begin
  simp only [mul,wmul,add,wadd,lift,bind_ok,bind_tc_ok,reads,nv,mv]
  cases get (at_.val + i.val * size.val) <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual]

/-- The binary search stops at the first row that does not start before `start`. -/
private theorem first_exact (r : Records) (get : Nat → Option Std.U32) (reads : ∀ x, bald_pe_incr_image.image.Image.read_u32 r.image x = ok (get x.val))
    (at_ size : Std.Usize) (rows : List (Std.U32 × Std.U32)) (table : Table get at_.val size.val rows) (fits : at_.val + rows.length * size.val ≤ Std.Usize.max)
    (small : rows.length * 2 ≤ Std.Usize.max) (sorted : rows.Pairwise (·.1.val ≤ ·.1.val)) (start : Std.U64) (n : Nat) : ∀ low high : Std.Usize, high.val - low.val = n → low.val ≤ high.val → high.val ≤ rows.length →
      (∀ i (h : i < rows.length), i < low.val → rows[i].1.val < start.val) → (∀ i (h : i < rows.length), high.val ≤ i → start.val ≤ rows[i].1.val) →
      ∃ k : Std.Usize, Records.first_loop r r.arm64 r.table r.outputs at_ size start low high = ok (some k) ∧ k.val ≤ rows.length ∧
        (∀ i (h : i < rows.length), i < k.val → rows[i].1.val < start.val) ∧ (∀ i (h : i < rows.length), k.val ≤ i → start.val ≤ rows[i].1.val) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro low high left le top below above
    unfold Records.first_loop
    rw [loop.eq_def]
    by_cases lt : low.val < high.val
    swap
    · refine ⟨low,?_,by omega,below,fun i h k => above i h (by omega)⟩
      simp only [Records.first_loop.body,show ¬ low < high from lt,ite_false,bind_ok,bind_tc_ok]
    obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize low high (by omega)
    obtain ⟨mid,div,dv⟩ := UScalar.div_spec m (y := 2#usize) (by simp)
    have dv : mid.val = m.val / 2 := by simpa using dv
    have here : mid.val < rows.length := by omega
    have row : at_.val + mid.val * size.val ≤ Std.Usize.max := by
      have := Nat.mul_le_mul_right size.val (Nat.le_of_lt here); omega
    have read := begin_exact r get reads at_ size mid row
    rw [(table mid.val here).1] at read
    have bv : (core.convert.num.FromU64U32.from rows[mid.val].1).val = rows[mid.val].1.val := core.convert.num.FromU64U32.from_val_eq _
    have div' : m / 2#usize = ok mid := div
    have order : ∀ i j (hi : i < rows.length) (hj : j < rows.length), i ≤ j → rows[i].1.val ≤ rows[j].1.val := by
      intro i j hi hj le
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact Nat.le_refl _
      · exact List.pairwise_iff_getElem.mp sorted i j hi hj lt
    have less : (core.convert.num.FromU64U32.from rows[mid.val].1 < start) = (rows[mid.val].1.val < start.val) := by rw [← bv]; rfl
    by_cases h : rows[mid.val].1.val < start.val
    · obtain ⟨next,inc,winc,nv⟩ := Straight.plusSize mid 1#usize (by change mid.val + 1 ≤ _; omega)
      have nv : next.val = mid.val + 1 := nv
      obtain ⟨k,run,rest⟩ := ih (high.val - next.val) (by omega) next high rfl (by omega) top
        (fun i hi k => Nat.lt_of_le_of_lt (order i mid.val hi here (by omega)) h) above
      refine ⟨k,?_,rest⟩
      have step : Records.first_loop.body r r.arm64 r.table r.outputs at_ size start low high = ok (.cont (next,high)) := by
        simp only [Records.first_loop.body,show low < high from lt,ite_true,add,wadd,div',lift,bind_ok,bind_tc_ok,read,Option.map_some,core.option.Try.branch,
          less,h,inc,winc]
      simp only [step,bind_ok]
      exact run
    · obtain ⟨k,run,rest⟩ := ih (mid.val - low.val) (by omega) low mid rfl (by omega) (by omega) below
        (fun i hi k => by have := order mid.val i here hi k; omega)
      refine ⟨k,?_,rest⟩
      have step : Records.first_loop.body r r.arm64 r.table r.outputs at_ size start low high = ok (.cont (low,mid)) := by
        simp only [Records.first_loop.body,show low < high from lt,ite_true,add,wadd,div',lift,bind_ok,bind_tc_ok,read,Option.map_some,core.option.Try.branch,
          less,h,ite_false]
      simp only [step,bind_ok]
      exact run

/-- From a row on, the loop decodes the rows that start before `stop`. -/
private theorem rest_exact (r : Records) (get : Nat → Option Std.U32) (reads : ∀ x, bald_pe_incr_image.image.Image.read_u32 r.image x = ok (get x.val))
    (placed : Placed r.outputs.val) (at_ used size count : Std.Usize) (own : r.table = some (at_,used)) (four : 4 ≤ size.val)
    (rows : List (Std.U32 × Std.U32)) (len : rows.length = count.val) (table : Table get at_.val size.val rows)
    (fits : at_.val + rows.length * size.val ≤ Std.Usize.max) (stop : Std.U64) (n : Nat) : ∀ (i : Std.Usize) (acc : alloc.vec.Vec Unwind),
      count.val - i.val = n → acc.val.length ≤ i.val → i.val ≤ count.val →
      ∃ v, Records.within_loop r ⟨i,count⟩ r.arm64 at_ used r.outputs stop at_ size acc = ok v ∧
        v.map (·.val) = (((rows.drop i.val).takeWhile fun x => decide (x.1.val < stop.val)).mapM (decode get r.outputs.val r.arm64)).map (acc.val ++ ·) := by
  have self_ : ({r with arm64 := r.arm64,table := some (at_,used),outputs := r.outputs} : Records) = r := by rw [← own]
  induction n with
  | zero =>
    intro i acc left _ le
    refine ⟨some acc,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    obtain ⟨⟨o,j⟩,next,h1,_⟩ := Straight.result (core.iter.range.IteratorRange.next_UScalar_none_spec (cloneInst := core.clone.CloneUsize)
      (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ _ => rfl) ⟨i,count⟩ (by change count.val ≤ i.val; omega))
    have h1 : o = none := h1
    subst h1
    have step : Records.within_loop.body r r.arm64 at_ used r.outputs stop at_ size ⟨i,count⟩ acc = ok (.done (some acc)) := by
      unfold Records.within_loop.body
      refine (Straight.pass next _).trans ?_
      rfl
    unfold Records.within_loop
    rw [loop.eq_def]
    simp only [step,bind_ok]
  | succ n ih =>
    intro i acc left short le
    have lt : i.val < rows.length := by omega
    have top : count.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨⟨o,j⟩,next,h1,h2,h3⟩ := Straight.result (core.iter.range.IteratorRange.next_UScalar_some_spec (cloneInst := core.clone.CloneUsize)
      (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ => rfl) (fun _ _ => rfl) ⟨i,count⟩ (by change i.val < count.val; omega))
    have h1 : o = some i := h1
    subst h1
    obtain ⟨m,e⟩ := j
    have h2 : m.val = i.val + 1 := h2
    have h3 : e = count := h3
    subst h3
    have row : at_.val + i.val * size.val + size.val ≤ Std.Usize.max := by
      have := Nat.mul_le_mul_right size.val lt
      rw [Nat.succ_mul] at this; omega
    have read := begin_exact r get reads at_ size i (by omega)
    rw [(table i.val lt).1] at read
    have bv : (core.convert.num.FromU64U32.from rows[i.val].1).val = rows[i.val].1.val := core.convert.num.FromU64U32.from_val_eq _
    have more : (core.convert.num.FromU64U32.from rows[i.val].1 ≥ stop) = (stop.val ≤ rows[i.val].1.val) := by rw [← bv]; rfl
    rw [List.drop_eq_getElem_cons lt]
    unfold Records.within_loop
    rw [loop.eq_def]
    by_cases h : stop.val ≤ rows[i.val].1.val
    · refine ⟨some acc,?_,by rw [List.takeWhile_cons_of_neg (by simpa using h)]; simp⟩
      have step : Records.within_loop.body r r.arm64 at_ used r.outputs stop at_ size ⟨i,e⟩ acc = ok (.done (some acc)) := by
        unfold Records.within_loop.body
        refine (Straight.pass next _).trans ?_
        simp only [uncurry,self_,read,bind_ok,bind_tc_ok,Option.map_some,core.option.Try.branch,more,h,ite_true]
      simp only [step,bind_ok]
    obtain ⟨a,r1,w1,v1⟩ := Straight.timesSize i size (by omega)
    obtain ⟨b,r2,w2,v2⟩ := Straight.plusSize at_ a (by omega)
    obtain ⟨c,r3,w3,v3⟩ := Straight.plusSize b size (by omega)
    obtain ⟨d,r4,w4,v4⟩ := Straight.minusSize c 4#usize (by change 4 ≤ c.val; omega)
    have v4 : d.val = c.val - 4 := v4
    have last := reads d
    rw [show d.val = at_.val + i.val * size.val + size.val - 4 by omega,(table i.val lt).2] at last
    rw [List.takeWhile_cons_of_pos (by simpa using h),List.mapM_cons]
    have decoded := record_exact r get reads placed rows[i.val]
    cases k : decode get r.outputs.val r.arm64 rows[i.val] with
    | none =>
      rw [k] at decoded
      refine ⟨none,?_,by simp⟩
      have step : Records.within_loop.body r r.arm64 at_ used r.outputs stop at_ size ⟨i,e⟩ acc = ok (.done none) := by
        unfold Records.within_loop.body
        refine (Straight.pass next _).trans ?_
        simp only [uncurry,self_,read,lift,bind_ok,bind_tc_ok,Option.map_some,core.option.Try.branch,more,h,ite_false,r1,w1,r2,w2,r3,w3,r4,w4,last,decoded,
          core.option.FromResidual.from_residual]
      simp only [step,bind_ok]
    | some u =>
      rw [k] at decoded
      obtain ⟨acc',push,av⟩ := Straight.result (alloc.vec.Vec.push_spec acc u (by omega))
      obtain ⟨v,run,are⟩ := ih m acc' (by omega) (by rw [av,List.length_append]; simp; omega) (by omega)
      refine ⟨v,?_,?_⟩
      · have step : Records.within_loop.body r r.arm64 at_ used r.outputs stop at_ size ⟨i,e⟩ acc = ok (.cont (⟨m,e⟩,acc')) := by
          unfold Records.within_loop.body
          refine (Straight.pass next _).trans ?_
          simp only [uncurry,self_,read,lift,bind_ok,bind_tc_ok,Option.map_some,core.option.Try.branch,more,h,ite_false,r1,w1,r2,w2,r3,w3,r4,w4,last,decoded,push]
        simp only [step,bind_ok]
        exact run
      · rw [are,h2,av]
        cases ((rows.drop (i.val+1)).takeWhile fun x => decide (x.1.val < stop.val)).mapM (decode get r.outputs.val r.arm64) <;> simp

theorem within_exact (r : Records) (get : Nat → Option Std.U32) (reads : ∀ x, bald_pe_incr_image.image.Image.read_u32 r.image x = ok (get x.val))
    (placed : Placed r.outputs.val) (at_ used : Std.Usize) (own : r.table = some (at_,used)) (inside : at_.val + used.val ≤ Std.Usize.max)
    (rows : List (Std.U32 × Std.U32)) (size : Nat) (width : size = if r.arm64 then 8 else 12) (len : rows.length = used.val / size)
    (table : Table get at_.val size rows) (sorted : rows.Pairwise (·.1.val ≤ ·.1.val)) (start stop : Std.U64) :
    ∃ v, Records.within r start stop = ok v ∧
      v.map (·.val) = (rows.filter fun x => decide (start.val ≤ x.1.val ∧ x.1.val < stop.val)).mapM (decode get r.outputs.val r.arm64) := by
  obtain ⟨w,pick,wv⟩ : ∃ w : Std.Usize, (if r.arm64 then ok 8#usize else ok 12#usize : Result Std.Usize) = ok w ∧ w.val = size := by
    cases h : r.arm64 <;> rw [h] at width
    · exact ⟨12#usize,rfl,by rw [width]; simp⟩
    · exact ⟨8#usize,rfl,by rw [width]; simp⟩
  have wide : 8 ≤ size := by rw [width]; split <;> omega
  subst wv
  obtain ⟨count,div,cv⟩ := UScalar.div_spec used (y := w) (by omega)
  have cv : count.val = used.val / w.val := by simpa using cv
  have div : used / w = ok count := div
  have bytes : rows.length * w.val ≤ used.val := by rw [len]; exact Nat.div_mul_le_self ..
  have many : rows.length * 2 ≤ rows.length * w.val := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨k,run,kl,below,above⟩ := first_exact r get reads at_ w rows table (by omega) (by omega) sorted start _ 0#usize count rfl (Nat.zero_le _) (by omega)
    (fun i _ h => by have : (0#usize : Std.Usize).val = 0 := rfl; omega) (fun i h j => by omega)
  obtain ⟨v,run',are⟩ := rest_exact r get reads placed at_ used w count own (by omega) rows (by omega) table (by omega) stop _ k (alloc.vec.Vec.new _) rfl
    (Nat.zero_le _) (by omega)
  refine ⟨v,?_,?_⟩
  · unfold Records.within
    simp only [own,uncurry,pick,div,bind_ok,bind_tc_ok,Records.first]
    rw [own] at run
    simp only [run,bind_ok,bind_tc_ok,core.option.Try.branch]
    exact run'
  · rw [are]
    have same : (rows.drop k.val).takeWhile (fun x => decide (x.1.val < stop.val)) = rows.filter fun x => decide (start.val ≤ x.1.val ∧ x.1.val < stop.val) := by
      conv_rhs => rw [← List.take_append_drop k.val rows]
      rw [List.filter_append]
      have low : (rows.take k.val).filter (fun x => decide (start.val ≤ x.1.val ∧ x.1.val < stop.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
        rw [List.length_take] at hi
        have := below i (by omega) (by omega)
        rw [List.getElem_take]; simp; omega
      rw [low,List.nil_append]
      have high : ∀ x ∈ rows.drop k.val, start.val ≤ x.1.val := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        exact above _ (by omega) (by omega)
      have order := sorted.sublist (List.drop_sublist k.val rows)
      generalize rows.drop k.val = l at high order
      induction l with
      | nil => rfl
      | cons x l ih =>
        obtain ⟨first,later⟩ := List.pairwise_cons.mp order
        have hx := high x (by simp)
        by_cases h : x.1.val < stop.val
        · rw [List.takeWhile_cons_of_pos (by simpa using h),List.filter_cons_of_pos (by simp [hx,h]),ih (fun y hy => high y (by simp [hy])) later]
        · rw [List.takeWhile_cons_of_neg (by simpa using h),eq_comm,List.filter_eq_nil_iff]
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simp [h]
          · have := first y hy; simp; omega
    rw [same]
    have empty : (alloc.vec.Vec.new Unwind).val = [] := rfl
    rw [empty]
    cases (rows.filter fun x => decide (start.val ≤ x.1.val ∧ x.1.val < stop.val)).mapM (decode get r.outputs.val r.arm64) <;> simp

/-- An image without a table has no records. -/
theorem none_exact (r : Records) (own : r.table = none) (start stop : Std.U64) :
    ∃ v, Records.within r start stop = ok (some v) ∧ v.val = [] := by
  unfold Records.within
  rw [own]
  exact ⟨_,rfl,rfl⟩

#print axioms within_exact
#print axioms none_exact
end UnwindRows
