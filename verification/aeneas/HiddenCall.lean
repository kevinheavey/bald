import ElfIncrEndbr
import StubBytes

/-! GNU ld counts the calls to hidden symbols in a PIE. An edited relocation changes the count unless both rows call
hidden symbols that are the same or neither calls one. The answer holds for whatever the cache does not know. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_elf_incr_endbr transitions
namespace HiddenCall
set_option linter.unusedSimpArgs false

abbrev Binding := bald_elf_incr_endbr_codec.Binding

/-- The symbol that an ELF64 RELA row calls through the PLT. -/
def call (row : List Std.U8) : Option Nat :=
  if Stub.unsigned ((row.drop 8).take 4) = 4 then some (Stub.unsigned ((row.drop 12).take 4)) else none

private theorem part (row : Slice Std.U8) (k : Std.Usize) (fit : k.val + 4 ≤ row.val.length) :
    ∃ v, bald_binary_read.endian.ByteOrder.read.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError row k = ok (some v) ∧
      v.val = Stub.unsigned ((row.val.drop k.val).take 4) := by
  have mx := row.property
  obtain ⟨n,_,_,sum⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  change n.val = k.val + 4 at sum
  have add : Usize.checked_add k 4#usize = some n := by
    have spec := Std.Usize.checked_add_bv_spec k 4#usize
    cases h : Usize.checked_add k 4#usize with
    | none => rw [h] at spec; have : Std.Usize.max < k.val + 4 := spec; omega
    | some m => rw [h] at spec; have : m.val = k.val + 4 := spec.2.1; exact congrArg some (UScalar.eq_of_val_eq (by omega))
  obtain ⟨s,cut,sv⟩ := Stub.middle row k n (by omega) (by omega)
  rw [sum,Nat.add_sub_cancel_left] at sv
  have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) row ⟨k,n⟩ = ok (some s) := by
    have in_ : k ≤ n ∧ n ≤ row.length := ⟨by scalar_tac,by change n.val ≤ row.val.length; omega⟩
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index,in_,and_self,ite_true] at cut
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,in_,and_self,ite_true]
    simpa using cut
  obtain ⟨a,copy,av⟩ := Stub.four s (by rw [sv]; simp; omega)
  refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,av,sv]⟩
  simp only [bald_binary_read.endian.ByteOrder.read.default,bald_binary_read.endian.Endian.read,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,lift,bind_ok,bind_tc_ok,add,get,copy,core.option.Try.branch,
    core.convert.TryInto.Blanket.try_into,core.result.Result.ok,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]

/-- The cached fact about a symbol, if it has one. -/
private theorem known (member : bald_elf_incr_endbr_codec.Member) (i : Std.U32)
    (sorted : member.bindings.val.Pairwise fun a b => a.index.val < b.index.val) :
    ∃ o, hidden_call_changed.closure_2.Insts.CoreOpsFunctionFnTupleU32OptionBool.call member i = ok o ∧
      ((o = none ∧ ∀ b ∈ member.bindings.val, b.index ≠ i) ∨ ∃ b ∈ member.bindings.val, b.index = i ∧ o = some b.gnu_hidden) := by
  have mx := member.bindings.property
  have view : (alloc.vec.Vec.deref member.bindings).val = member.bindings.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  let cmp := core.slice.Slice.binary_search_by_key.compare
    hidden_call_changed.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared4BindingU32 core.cmp.OrdU32 i
  have step (b : Binding) : cmp.call_mut () b = ok (compare b.index.val i.val,()) := by
    simp [cmp,hidden_call_changed.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared4BindingU32.call_mut,core.cmp.OrdU32]
  generalize shape : member.bindings.val = l at sorted view mx
  let n := l.findIdx (fun b => decide (¬ b.index.val < i.val))
  have below : ∀ j (h : j < l.length), l[j].index.val < i.val ↔ j < n := by
    intro j h
    constructor
    · intro lt
      by_contra ge
      have nl : n < l.length := by omega
      have hit := List.findIdx_getElem (p := fun b : Binding => decide (¬ b.index.val < i.val)) (w := nl)
      have hit : ¬ l[n].index.val < i.val := of_decide_eq_true hit
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt ge) with more | e
      · have := List.pairwise_iff_getElem.mp sorted n j nl h more; omega
      · exact hit (by simpa only [e] using lt)
    · intro lt
      have := List.not_of_lt_findIdx lt
      simpa using this
  have within : n ≤ l.length := List.findIdx_le_length
  unfold hidden_call_changed.closure_2.Insts.CoreOpsFunctionFnTupleU32OptionBool.call core.slice.Slice.binary_search_by_key
  by_cases hit : ∃ h : n < l.length, l[n].index = i
  · obtain ⟨h,same⟩ := hit
    have order : core.slice.Slice.binary_search_by.ordered cmp (alloc.vec.Vec.deref member.bindings) () n (n + 1) := by
      intro j x
      rw [step]
      have x' : j < l.length := by rw [← view]; exact x
      have e : (alloc.vec.Vec.deref member.bindings).val[j] = l[j] := by simp only [view]
      rw [e]
      have key := below j x'
      by_cases c : j < n
      · rw [Nat.compare_eq_lt.mpr (key.mpr c),ite_eq_left c]
      · rw [ite_eq_right c]
        by_cases d : j < n + 1
        · have : j = n := by omega
          subst this
          rw [Nat.compare_eq_eq.mpr (by rw [same]),ite_eq_left d]
        · have := List.pairwise_iff_getElem.mp sorted n j h x' (by omega)
          rw [same] at this
          rw [Nat.compare_eq_gt.mpr this,ite_eq_right d]
    have run := core.slice.Slice.binary_search_by.eq cmp _ () n (n + 1) (Nat.le_succ n) (by rw [view]; omega) order
    have item : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Binding) member.bindings
        (Usize.ofNatCore n (by scalar_tac)) = ok l[n] := by
      have e : member.bindings.val[n]? = some l[n] := by rw [shape]; exact List.getElem?_eq_getElem h
      simp [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize,e]
      rw [show member.bindings.slice.val[n]? = some l[n] from e]
    refine ⟨some l[n].gnu_hidden,?_,.inr ⟨l[n],List.getElem_mem h,same,rfl⟩⟩
    refine (Straight.pass run _).trans ?_
    simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_succ_self,ite_true,core.result.Result.ok,core.option.Try.branch,
      Nat.add_sub_cancel,item,bind_ok,bind_tc_ok]
  · have order : core.slice.Slice.binary_search_by.ordered cmp (alloc.vec.Vec.deref member.bindings) () n n := by
      intro j x
      rw [step]
      have x' : j < l.length := by rw [← view]; exact x
      have e : (alloc.vec.Vec.deref member.bindings).val[j] = l[j] := by simp only [view]
      rw [e]
      have key := below j x'
      by_cases c : j < n
      · rw [Nat.compare_eq_lt.mpr (key.mpr c),ite_eq_left c]
      · rw [ite_eq_right c,ite_eq_right c]
        have ge := mt key.mp c
        have ne : l[j].index.val ≠ i.val := by
          intro same
          have lt : ¬ n < j := fun lt => by
            have := List.pairwise_iff_getElem.mp sorted n j (by omega) x' lt
            exact absurd ((below n (by omega)).mp (by omega)) (by omega)
          have : j = n := by omega
          subst this
          exact hit ⟨x',UScalar.eq_of_val_eq same⟩
        rw [Nat.compare_eq_gt.mpr (by omega)]
    have run := core.slice.Slice.binary_search_by.eq cmp _ () n n (Nat.le_refl n) (by rw [view]; omega) order
    refine ⟨none,?_,.inl ⟨rfl,fun b mem same => ?_⟩⟩
    · refine (Straight.pass run _).trans ?_
      simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_irrefl,ite_false,core.result.Result.ok,core.option.Try.branch,
        core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    · obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp mem
      have key := below j h
      have : ¬ j < n := fun c => by have := key.mpr c; rw [same] at this; omega
      have more : n < j ∨ j = n := by omega
      rcases more with more | rfl
      · have := List.pairwise_iff_getElem.mp sorted n j (by omega) h more
        rw [same] at this
        exact absurd ((below n (by omega)).mp this) (by omega)
      · exact hit ⟨h,same⟩

/-- An answer is right for any visibility that agrees with the cache. There is one whenever the call stays the same or the
cache knows both symbols. -/
theorem changed_exact (member : bald_elf_incr_endbr_codec.Member) (old new : Slice Std.U8)
    (sorted : member.bindings.val.Pairwise fun a b => a.index.val < b.index.val)
    (oldRow : 16 ≤ old.val.length) (newRow : 16 ≤ new.val.length) :
    ∃ r, transitions.hidden_call_changed member old new = ok r ∧
      (∀ changed, r = some changed → ∀ hidden : Nat → Bool, (∀ b ∈ member.bindings.val, hidden b.index.val = b.gnu_hidden) →
        changed = decide ((call old.val).filter hidden ≠ (call new.val).filter hidden)) ∧
      ((call old.val = call new.val ∨ ∀ s, call old.val = some s ∨ call new.val = some s → ∃ b ∈ member.bindings.val, b.index.val = s) →
        r.isSome) := by
  obtain ⟨a,readA,va⟩ := part old 12#usize (by change 12 + 4 ≤ _; omega)
  obtain ⟨b,readB,vb⟩ := part new 12#usize (by change 12 + 4 ≤ _; omega)
  obtain ⟨k,readK,vk⟩ := part old 8#usize (by change 8 + 4 ≤ _; omega)
  obtain ⟨l,readL,vl⟩ := part new 8#usize (by change 8 + 4 ≤ _; omega)
  change a.val = Stub.unsigned ((old.val.drop 12).take 4) at va
  change b.val = Stub.unsigned ((new.val.drop 12).take 4) at vb
  change k.val = Stub.unsigned ((old.val.drop 8).take 4) at vk
  change l.val = Stub.unsigned ((new.val.drop 8).take 4) at vl
  have plt (x : Std.U32) : x = bald_elf_types.R_X86_64_PLT32 ↔ x.val = 4 := by
    rw [bald_elf_types.R_X86_64_PLT32]; exact UScalar.eq_equiv _ _
  have before : call old.val = if k = bald_elf_types.R_X86_64_PLT32 then some a.val else none := by
    simp only [call,← va,← vk,plt]
  have after : call new.val = if l = bald_elf_types.R_X86_64_PLT32 then some b.val else none := by
    simp only [call,← vb,← vl,plt]
  have facts (x : Std.U32) : ∃ o, hidden_call_changed.closure_2.Insts.CoreOpsFunctionFnTupleU32OptionBool.call member x = ok o ∧
      (∀ v, o = some v → ∀ hidden : Nat → Bool, (∀ b ∈ member.bindings.val, hidden b.index.val = b.gnu_hidden) → hidden x.val = v) ∧
      (o = none → ¬ ∃ b ∈ member.bindings.val, b.index.val = x.val) := by
    obtain ⟨o,run,⟨rfl,none_⟩ | ⟨c,mem,same,rfl⟩⟩ := known member x sorted
    · exact ⟨none,run,by simp,fun _ ⟨c,mem,e⟩ => none_ c mem (UScalar.eq_of_val_eq e)⟩
    · refine ⟨_,run,fun v e hidden all => ?_,by simp⟩
      cases e; rw [← same]; exact all c mem
  obtain ⟨p,findA,visA,noneA⟩ := facts a
  obtain ⟨q,findB,visB,noneB⟩ := facts b
  rw [before,after]
  simp only [transitions.hidden_call_changed,hidden_call_changed.closure_1.Insts.CoreOpsFunctionFnTupleShared3SliceU8OptionU32.call,
    hidden_call_changed.closure.Insts.CoreOpsFunctionFnTupleShared3SliceU8OptionU32.call,readA,readB,readK,readL,
    core.option.Try.branch,bind_ok,bind_tc_ok,findA,findB]
  by_cases oldCall : k = bald_elf_types.R_X86_64_PLT32 <;> by_cases newCall : l = bald_elf_types.R_X86_64_PLT32
  · by_cases same : a = b
    · subst same
      simp only [oldCall,newCall,ite_true]
      exact ⟨_,rfl,by simp,by simp⟩
    · have apart : a.val ≠ b.val := fun e => same (UScalar.eq_of_val_eq e)
      simp only [oldCall,newCall,same,ite_true,ite_false]
      cases p with
      | none =>
        simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
        exact ⟨_,rfl,by simp,fun h => absurd (h.resolve_left (by simpa using apart) a.val (.inl rfl)) (noneA rfl)⟩
      | some u =>
        have seenA := visA u rfl
        cases u with
        | true =>
          simp only [ite_true,bind_ok,bind_tc_ok]
          refine ⟨_,rfl,fun c e hidden all => ?_,by simp⟩
          cases e
          have ha := seenA hidden all
          cases hb : hidden b.val <;> simp [Option.filter,ha,hb,apart]
        | false =>
          simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
          cases q with
          | none =>
            simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
            exact ⟨_,rfl,by simp,fun h => absurd (h.resolve_left (by simpa using apart) b.val (.inr rfl)) (noneB rfl)⟩
          | some v =>
            simp only [bind_ok,bind_tc_ok]
            refine ⟨_,rfl,fun c e hidden all => ?_,by simp⟩
            cases e
            have ha := seenA hidden all
            have hb := visB v rfl hidden all
            cases v <;> simp [Option.filter,ha,hb]
  · have odd : (True = False) = False := by simp
    simp only [oldCall,newCall,odd,ite_true,ite_false]
    cases p with
    | none =>
      simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,by simp,fun h => absurd (h.resolve_left (by simp) a.val (.inl rfl)) (noneA rfl)⟩
    | some u =>
      have seen := visA u rfl
      cases u with
      | true =>
        simp only [ite_true,bind_ok,bind_tc_ok]
        refine ⟨_,rfl,fun c e hidden all => ?_,by simp⟩
        cases e
        simp [Option.filter,seen hidden all]
      | false =>
        simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
        refine ⟨_,rfl,fun c e hidden all => ?_,by simp⟩
        cases e
        simp [Option.filter,seen hidden all]
  · have odd : (False = True) = False := by simp
    simp only [oldCall,newCall,odd,ite_true,ite_false]
    cases q with
    | none =>
      simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,by simp,fun h => absurd (h.resolve_left (by simp) b.val (.inr rfl)) (noneB rfl)⟩
    | some u =>
      have seen := visB u rfl
      cases u with
      | true =>
        simp only [ite_true,bind_ok,bind_tc_ok]
        refine ⟨_,rfl,fun c e hidden all => ?_,by simp⟩
        cases e
        simp [Option.filter,seen hidden all]
      | false =>
        simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
        refine ⟨_,rfl,fun c e hidden all => ?_,by simp⟩
        cases e
        simp [Option.filter,seen hidden all]
  · simp only [oldCall,newCall,ite_false]
    exact ⟨_,rfl,by simp,by simp⟩

#print axioms changed_exact
end HiddenCall
