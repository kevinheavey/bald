import ElfReplaceState
import Straight

/-! The list of archive members at the end of a saved state. A state without a list differs from one with an empty list,
and a reader gets back exactly the keys that were written. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_state
open bald_elf_replace_state_words (Reader)
set_option linter.unusedSimpArgs false

/-- A length in eight little-endian bytes. -/
def word (n : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes n).val

def wide (n : Std.Usize) : Std.U64 := UScalar.cast .U64 n

/-- A key after its length. -/
def record (key : Slice Std.U8) : List Std.U8 := word (wide key.len) ++ key.val

/-- The number of keys, then each of them. -/
def trailer (keys : Slice (Slice Std.U8)) : List Std.U8 := word (wide keys.len) ++ keys.val.flatMap record

private theorem slice_word (n : Std.U64) : (core.num.U64.to_le_bytes n).to_slice.val = word n := by
  simp [word,Array.to_slice]

private theorem word_length (n : Std.U64) : (word n).length = 8 := by simp [word]

private theorem from_nat (a : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).bv.toNat = (BitVec.fromLEBytes (List.map U8.bv a.val)).toNat := rfl

private theorem from_word (a : Std.Array Std.U8 8#usize) : word (core.num.U64.from_le_bytes a) = a.val := by
  have len : a.val.length = 8 := by simp
  simp only [word,core.num.U64.to_le_bytes]
  apply List.ext_getElem
  · simp
  intro i hi hj
  apply UScalar.eq_of_val_eq
  simp only [Array.from_val,List.getElem_map]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < 8
  · refine (show _ = _ from BitVec.toLEBytes_getElem_testBit (core.num.U64.from_le_bytes a).bv i j (by simp; omega)
      ⟨small,by show 8 * i + j < 64; omega⟩).trans ?_
    have at_ : (8 * i + j) / 8 = i := by omega
    have in_ : (8 * i + j) % 8 = j := by omega
    rw [BitVec.getElem_eq_testBit_toNat,from_nat,← BitVec.getElem_eq_testBit_toNat _ _ (by simp; omega),
      BitVec.fromLEBytes_getElem]
    simp [at_,in_]
    rfl
  · have big : ∀ x : Std.U8, x.val.testBit j = false := fun x =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ j)))
    rw [big,big]

private theorem read_word (a : Std.Array Std.U8 8#usize) (n : Std.U64) (h : a.val = word n) : core.num.U64.from_le_bytes a = n := by
  have bytes : List.map U8.bv a.val = n.bv.toLEBytes := by
    rw [h,word,core.num.U64.to_le_bytes,Array.from_val,List.map_map]
    exact List.map_id _
  apply UScalar.eq_of_val_eq
  change (core.num.U64.from_le_bytes a).bv.toNat = n.bv.toNat
  rw [from_nat,bytes,BitVec.fromLEBytes_toLEBytes (by decide),BitVec.toNat_cast]

private theorem wide_val (n : Std.Usize) : (wide n).val = n.val := by
  simp [wide]

private theorem split (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ a b, core.slice.Slice.split_at_checked s n = ok (some (a,b)) ∧ a.val = s.val.take n.val ∧ b.val = s.val.drop n.val := by
  obtain ⟨⟨a,b⟩,run,av,bv⟩ := Straight.result (core.slice.Slice.split_at.spec s n (by simpa using h))
  refine ⟨a,b,?_,bv.2.1,bv.2.2⟩
  simp only [core.slice.Slice.split_at_checked]
  rw [ite_eq_left (by simpa using h),run]
  simp only [bind_ok,bind_tc_ok]

private theorem short (s : Slice Std.U8) (n : Std.Usize) (h : ¬ n.val ≤ s.val.length) :
    core.slice.Slice.split_at_checked s n = ok none := by
  simp only [core.slice.Slice.split_at_checked]
  rw [ite_eq_right (by simpa using h)]

/-- Eight bytes are read as a word, and fewer are refused. -/
private theorem u64_exact (s : Reader) :
    Reader.u64 s = ok (none,s) ∧ s.val.length < 8 ∨ ∃ n r, Reader.u64 s = ok (some n,r) ∧ s.val = word n ++ r.val := by
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  by_cases h : 8 ≤ s.val.length
  · right
    obtain ⟨a,b,run,av,bv⟩ := split s 8#usize h
    rw [eight] at av bv
    have len : a.length = 8#usize := by simp [Slice.length,av]; omega
    refine ⟨core.num.U64.from_le_bytes (.from a.val len),b,?_,?_⟩
    · simp only [Reader.u64,run,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,_root_.dite_true,
        core.result.Result.ok,bind_ok,bind_tc_ok,lift,uncurry]
    · rw [from_word,Array.from_val,av,bv,List.take_append_drop]
  · left
    refine ⟨?_,by omega⟩
    simp only [Reader.u64,short s 8#usize h,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,uncurry]

private theorem word_injective {a b : Std.U64} (h : word a = word b) : a = b := by
  have x := read_word (core.num.U64.to_le_bytes a) b h
  have y := read_word (core.num.U64.to_le_bytes a) a rfl
  exact y.symm.trans x

private theorem u64_read (s : Reader) (n : Std.U64) (rest : List Std.U8) (h : s.val = word n ++ rest) :
    ∃ r, Reader.u64 s = ok (some n,r) ∧ r.val = rest := by
  rcases u64_exact s with ⟨_,few⟩ | ⟨m,r,run,eq⟩
  · rw [h,List.length_append,word_length] at few; omega
  · rw [h] at eq
    obtain ⟨a,b⟩ := List.append_inj eq (by rw [word_length,word_length])
    exact ⟨r,by rw [run,word_injective a],b.symm⟩

/-- The conversion of a length to a machine word: it fails only if the length does not fit. -/
private theorem narrow (n : Std.U64) :
    (∃ m : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from n = ok (.Ok m) ∧ n = wide m) ∨
      core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from n = ok (.Err ()) ∧ Std.Usize.max < n.val := by
  obtain ⟨r,run,good,bad⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  by_cases h : n.val ≤ Std.Usize.max
  · obtain ⟨m,rfl,mv⟩ := good h
    exact .inl ⟨m,run,UScalar.eq_of_val_eq (by rw [wide_val,mv])⟩
  · obtain rfl := bad (by omega)
    exact .inr ⟨run,by omega⟩

private theorem narrow_wide (m : Std.Usize) :
    core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from (wide m) = ok (.Ok m) := by
  rcases narrow (wide m) with ⟨k,run,eq⟩ | ⟨_,big⟩
  · have := congrArg UScalar.val eq
    rw [wide_val,wide_val] at this
    rw [run,UScalar.eq_of_val_eq this]
  · rw [wide_val] at big; have := m.hmax; scalar_tac

private theorem bytes_read (s : Reader) (key : Slice Std.U8) (rest : List Std.U8) (h : s.val = record key ++ rest) :
    ∃ r, Reader.bytes s = ok (some key,r) ∧ r.val = rest := by
  rw [record,List.append_assoc] at h
  obtain ⟨t,run,tv⟩ := u64_read s _ _ h
  have kl : key.len.val = key.val.length := by simp
  obtain ⟨a,b,cut,av,bv⟩ := split t key.len (by rw [tv,List.length_append,kl]; omega)
  rw [tv,kl] at av bv
  rw [List.take_left' rfl] at av
  rw [List.drop_left' rfl] at bv
  obtain rfl : a = key := (Slice.eq_iff _ _).mpr av
  refine ⟨b,?_,bv⟩
  simp only [Reader.bytes,run,narrow_wide,cut,core.option.Try.branch,core.result.Result.ok,bind_ok,bind_tc_ok,uncurry]

private theorem bytes_exact (s : Reader) :
    (∃ r, Reader.bytes s = ok (none,r)) ∨ ∃ key r, Reader.bytes s = ok (some key,r) ∧ s.val = record key ++ r.val := by
  rcases u64_exact s with ⟨run,_⟩ | ⟨n,t,run,eq⟩
  · exact .inl ⟨s,by simp only [Reader.bytes,run,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,
      bind_tc_ok,uncurry]⟩
  · rcases narrow n with ⟨m,conv,rfl⟩ | ⟨conv,_⟩
    · by_cases h : m.val ≤ t.val.length
      · obtain ⟨a,b,cut,av,bv⟩ := split t m h
        have same : a.len = m := UScalar.eq_of_val_eq (by simp [av]; omega)
        refine .inr ⟨a,b,?_,?_⟩
        · simp only [Reader.bytes,run,conv,cut,core.option.Try.branch,core.result.Result.ok,bind_ok,bind_tc_ok,uncurry]
        · rw [eq,record,same,List.append_assoc,av,bv,List.take_append_drop]
      · exact .inl ⟨t,by simp only [Reader.bytes,run,conv,short t m h,core.option.Try.branch,core.result.Result.ok,
          core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,uncurry]⟩
    · exact .inl ⟨t,by simp only [Reader.bytes,run,conv,core.option.Try.branch,core.result.Result.ok,
        core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,uncurry]⟩

private theorem eighth (r : Reader) : ∃ q : Std.Usize, Slice.len r / 8#usize = ok q ∧ q.val = r.val.length / 8 := by
  obtain ⟨q,run,qv⟩ := UScalar.div_spec (Slice.len r) (y := 8#usize) (by simp)
  exact ⟨q,run,by simpa using qv⟩

private theorem count_exact (s : Reader) :
    (∃ r, Reader.count s = ok (none,r)) ∨ ∃ n r, Reader.count s = ok (some n,r) ∧ s.val = word (wide n) ++ r.val := by
  rcases u64_exact s with ⟨run,_⟩ | ⟨n,t,run,eq⟩
  · exact .inl ⟨s,by simp only [Reader.count,run,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,
      bind_tc_ok,uncurry]⟩
  · rcases narrow n with ⟨m,conv,rfl⟩ | ⟨conv,_⟩
    · obtain ⟨q,div,_⟩ := eighth t
      have step : Reader.count s = ok (if m ≤ q then some m else none,t) := by
        simp only [Reader.count,run,conv,div,core.option.Try.branch,core.result.Result.ok,core.bool.Bool.then_some,bind_ok,
          bind_tc_ok,uncurry,decide_eq_true_eq]
      by_cases h : m ≤ q
      · exact .inr ⟨m,t,by rw [step,ite_eq_left h],eq⟩
      · exact .inl ⟨t,by rw [step,ite_eq_right h]⟩
    · exact .inl ⟨t,by simp only [Reader.count,run,conv,core.option.Try.branch,core.result.Result.ok,
        core.option.FromResidual.from_residual,bind_ok,bind_tc_ok,uncurry]⟩

private theorem count_read (s : Reader) (n : Std.Usize) (rest : List Std.U8) (h : s.val = word (wide n) ++ rest)
    (enough : 8 * n.val ≤ rest.length) : ∃ r, Reader.count s = ok (some n,r) ∧ r.val = rest := by
  obtain ⟨t,run,tv⟩ := u64_read s _ _ h
  obtain ⟨q,div,qv⟩ := eighth t
  have le : n ≤ q := by rw [UScalar.le_equiv,qv,tv]; omega
  refine ⟨t,?_,tv⟩
  simp only [Reader.count,run,narrow_wide,div,core.option.Try.branch,core.result.Result.ok,core.bool.Bool.then_some,bind_ok,
    bind_tc_ok,uncurry,decide_eq_true le,ite_true]

section Writing
variable {T W : Type} (asRef : core.convert.AsRef T (Slice Std.U8)) (write : core.ops.function.FnMut W (Slice Std.U8) Unit)
  (seen : W → List Std.U8)

private theorem write_loop (sink : ∀ w s, ∃ w', write.call_mut w s = ok ((),w') ∧ seen w' = seen w ++ s.val)
    (members : Slice T) (keys : List (Slice Std.U8)) :
    ∀ (i : Nat) (w : W), List.Forall₂ (fun m k => asRef.as_ref m = ok k) (members.val.drop i) keys →
      ∃ e, write_members_loop asRef write ⟨members,i⟩ w = ok e ∧ seen e = seen w ++ keys.flatMap record := by
  induction keys with
  | nil =>
    intro i w all
    have over : ¬ i < members.len.val := by
      have := List.drop_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp all)
      simpa using this
    refine ⟨w,?_,by simp⟩
    rw [write_members_loop,loop.eq_1]
    simp only [write_members_loop.body,core.slice.iter.IteratorSliceIter.next,dite_eq_right over,bind_ok,bind_tc_ok,uncurry]
  | cons key keys ih =>
    intro i w all
    have here : i < members.val.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at all
      cases all
    rw [List.drop_eq_getElem_cons here,List.forall₂_cons] at all
    obtain ⟨a,ra,av⟩ := sink w (core.num.U64.to_le_bytes (wide key.len)).to_slice
    obtain ⟨b,rb,bv⟩ := sink a key
    obtain ⟨e,run,ev⟩ := ih (i+1) b all.2
    refine ⟨e,?_,?_⟩
    · rw [← run,write_members_loop,write_members_loop,loop.eq_1]
      have here' : i < members.len.val := by simpa using here
      have look : members[i] = members.val[i] := rfl
      have first : asRef.as_ref members.val[i] = ok key := all.1
      simp only [wide] at ra
      simp only [write_members_loop.body,core.slice.iter.IteratorSliceIter.next,dite_eq_left here',look,first,ra,rb,lift,
        bind_ok,bind_tc_ok,uncurry]
    · rw [ev,bv,av,slice_word,List.flatMap_cons,record]
      simp only [List.append_assoc]

/-- An unknown list writes nothing. A known one, which may be empty, writes `trailer`. -/
theorem write_exact (sink : ∀ w s, ∃ w', write.call_mut w s = ok ((),w') ∧ seen w' = seen w ++ s.val) (w : W) :
    write_members asRef write none w = ok w ∧
      ∀ (members : Slice T) (keys : Slice (Slice Std.U8)),
        List.Forall₂ (fun m k => asRef.as_ref m = ok k) members.val keys.val →
          ∃ e, write_members asRef write (some members) w = ok e ∧ seen e = seen w ++ trailer keys := by
  refine ⟨rfl,fun members keys all => ?_⟩
  have same : members.len = keys.len := UScalar.eq_of_val_eq (by simpa using all.length_eq)
  obtain ⟨a,ra,av⟩ := sink w (core.num.U64.to_le_bytes (wide keys.len)).to_slice
  obtain ⟨e,run,ev⟩ := write_loop asRef write seen sink members keys.val 0 a (by simpa using all)
  refine ⟨e,?_,?_⟩
  · simp only [wide] at ra
    simp only [write_members,same,ra,run,lift,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
      bind_tc_ok,uncurry]
  · rw [ev,av,slice_word,trailer,List.append_assoc]
end Writing

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem onward (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

section Reading
variable {K : Type} (visit : core.ops.function.FnMut K (Slice Std.U8) (core.result.Result Unit bald_failure.Failure))

/-- The callback takes these keys in this order. -/
inductive Visits : List (Slice Std.U8) → K → K → Prop
  | done (k) : Visits [] k k
  | next {s l k k' e} (call : visit.call_mut k s = ok (.Ok (),k')) (rest : Visits l k' e) : Visits (s :: l) k e

private theorem read_loop {keys : List (Slice Std.U8)} {k e : K} (h : Visits visit keys k e) :
    ∀ (i n : Std.Usize) (r : Reader), i.val + keys.length = n.val → r.val = keys.flatMap record →
      read_members_loop visit ⟨i,n⟩ k r = ok (some true,e) := by
  induction h with
  | done k =>
    intro i n r len rv
    rw [read_members_loop,loop.eq_1]
    have empty : core.slice.Slice.is_empty r = ok true := by
      simp only [core.slice.Slice.is_empty,Slice.length,rv]; rfl
    simp only [read_members_loop.body,stop i n (by simp at len; omega),empty,core.bool.Bool.then_some,ite_true,bind_ok,
      bind_tc_ok,uncurry]
  | @next s l k k' e call _ ih =>
    intro i n r len rv
    rw [List.length_cons] at len
    obtain ⟨j,jv,step⟩ := onward i n (by omega)
    obtain ⟨t,run,tv⟩ := bytes_read r s (l.flatMap record) (by rw [rv,List.flatMap_cons])
    rw [← ih j n t (by omega) tv,read_members_loop,read_members_loop,loop.eq_1]
    simp only [read_members_loop.body,step,run,call,core.result.Result.ok,core.option.Try.branch,bind_ok,bind_tc_ok,uncurry]

private theorem loop_sound (total : ∀ k s, ∃ o k', visit.call_mut k s = ok (o,k')) (left : Nat) : ∀ (i n : Std.Usize) (k e : K) (r : Reader), i.val + left = n.val →
    read_members_loop visit ⟨i,n⟩ k r = ok (some true,e) →
      ∃ keys : List (Slice Std.U8), keys.length = left ∧ r.val = keys.flatMap record ∧ Visits visit keys k e := by
  induction left with
  | zero =>
    intro i n k e r len run
    rw [read_members_loop,loop.eq_1] at run
    simp only [read_members_loop.body,stop i n (by omega),core.slice.Slice.is_empty,core.bool.Bool.then_some,bind_ok,bind_tc_ok,
      uncurry,Result.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨a,rfl⟩ := run
    refine ⟨[],rfl,?_,.done _⟩
    by_cases h : r.length = 0
    · exact List.length_eq_zero_iff.mp h
    · simp [h] at a
  | succ left ih =>
    intro i n k e r len run
    obtain ⟨j,jv,step⟩ := onward i n (by omega)
    rw [read_members_loop,loop.eq_1] at run
    rcases bytes_exact r with ⟨t,bytes⟩ | ⟨key,t,bytes,tv⟩
    · simp [read_members_loop.body,step,bytes] at run
    · simp only [read_members_loop.body,step,bytes,core.option.Try.branch,bind_ok,bind_tc_ok,uncurry] at run
      obtain ⟨o,k',call⟩ := total k key
      cases o with
      | Err f =>
        simp [call,core.result.Result.ok] at run
      | Ok u =>
        simp only [call,core.result.Result.ok,core.option.Try.branch,bind_ok,bind_tc_ok,uncurry] at run
        obtain ⟨keys,kl,kv,rest⟩ := ih j n k' e t (by omega) (by rw [read_members_loop]; exact run)
        exact ⟨key :: keys,by rw [List.length_cons,kl],by rw [tv,kv,List.flatMap_cons],.next call rest⟩

/-- A reader gets back the keys that were written, in order, and says that the list is known. -/
theorem read_exact (s : Slice Std.U8) (k : K) :
    (s.val = [] → read_members visit s k = ok (some false,k)) ∧
      ∀ (keys : Slice (Slice Std.U8)) (e : K), s.val = trailer keys → Visits visit keys.val k e →
        read_members visit s k = ok (some true,e) := by
  constructor
  · intro none
    have empty : core.slice.Slice.is_empty s = ok true := by simp only [core.slice.Slice.is_empty,Slice.length,none]; rfl
    simp only [read_members,empty,bind_ok,bind_tc_ok,ite_true]
  · intro keys e sv all
    have empty : core.slice.Slice.is_empty s = ok false := by
      simp only [core.slice.Slice.is_empty,Slice.length,sv,trailer,List.length_append,word_length]
      simp
    have enough : ∀ l : List (Slice Std.U8), 8 * l.length ≤ (l.flatMap record).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,record,List.length_append,word_length]; omega
    obtain ⟨r,run,rv⟩ := count_read s keys.len _ sv (by simpa using enough keys.val)
    simp only [read_members,empty,run,core.option.Try.branch,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false]
    exact read_loop visit all 0#usize keys.len r (by simp) rv

/-- The reader accepts nothing but a written list, and it has then shown the callback every key. -/
theorem read_sound (total : ∀ k s, ∃ o k', visit.call_mut k s = ok (o,k')) (s : Slice Std.U8) (k e : K)
    (run : read_members visit s k = ok (some true,e)) :
    ∃ keys : Slice (Slice Std.U8), s.val = trailer keys ∧ Visits visit keys.val k e := by
  by_cases h : s.val = []
  · rw [(read_exact visit s k).1 h] at run
    simp at run
  · have full : core.slice.Slice.is_empty s = ok false := by
      simp only [core.slice.Slice.is_empty,Slice.length]
      simp [h]
    rcases count_exact s with ⟨t,count⟩ | ⟨n,t,count,tv⟩
    · simp [read_members,full,count,h] at run
    · simp only [read_members,full,count,core.option.Try.branch,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false] at run
      obtain ⟨keys,kl,kv,all⟩ := loop_sound visit total n.val 0#usize n k e t (by simp) run
      let list : Slice (Slice Std.U8) := .from keys (by rw [kl]; scalar_tac)
      have held : list.val = keys := by simp [list]
      have len : list.len = n := UScalar.eq_of_val_eq (by simp [held,kl])
      exact ⟨list,by rw [tv,trailer,len,held,kv],by rw [held]; exact all⟩
end Reading

#print axioms write_exact
#print axioms read_exact
#print axioms read_sound
end bald_elf_replace_state
