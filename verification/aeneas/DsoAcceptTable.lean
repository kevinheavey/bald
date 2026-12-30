import DsoAccept
import DsoHashTable
import DsoSymtab
import RangeSteps
import HashedNames
import ParLaws

set_option linter.unusedSimpArgs false

/-! Bald accepts the symbol table of a library, and decides whether its hash table can be used. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
namespace bald_dynamic

theorem Reads.of {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) : IteratorStream.Reads it.next i xs := by
  induction h with
  | nil stop => exact .nil stop
  | cons step _ ih => exact .cons step ih

/-- Asking whether some element passes a test returns if the test does. -/
theorem any_gives {I T P : Type} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool) (p : P) {i : I} {xs : List T} (read : it.Yields i xs)
    (each : ∀ x ∈ xs, ∃ b, pred.call_mut p x = ok (b,p)) : ∃ b j, Iterator.any.default it pred i p = ok (b,j) := by
  classical
  let keep : T → Bool := fun x => if h : ∃ b, pred.call_mut p x = ok (b,p) then h.choose else false
  obtain ⟨j,run⟩ := IteratorStream.findOn it pred p keep (Reads.of read) (fun x mem => by
    have h := each x mem
    show _ = ok (dite _ _ _,p)
    rw [dite_eq_left h]; exact h.choose_spec)
  exact ⟨(xs.find? keep).isSome,j,by simp [Iterator.any.default,run]⟩

/-- A range of numbers gives those below its end. -/
theorem range_yields (n : Std.Usize) : ∀ i : Std.Usize, ∃ xs, (IteratorRange core.iter.range.StepUsize).Yields ⟨i,n⟩ xs ∧ ∀ x ∈ xs, i.val ≤ x.val ∧ x.val < n.val := by
  intro i
  induction h : n.val - i.val using Nat.strongRecOn generalizing i with
  | _ k ih =>
    by_cases more : i.val < n.val
    · obtain ⟨j,j_,step⟩ := RangeSteps.advance i n more
      obtain ⟨xs,yields,inside⟩ := ih _ (by omega) j rfl
      refine ⟨i :: xs,.cons step yields,fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have := inside x mem; omega
    · exact ⟨[],.nil (RangeSteps.stop i n more),by simp⟩

namespace bald_dso_gnu_hash
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The calls outside of the translation that the symbol table and its hash table need. -/
structure TableCalls (σ : Type) [Foreign σ] [Calls σ] : Prop where
  /-- `Take::count` gives a count, of at most as many as it takes, for the two iterators over a chain of the table: from a place on, and back from it. -/
  forward : ∀ t, ∃ n, core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.count (σ := σ)
    (core.iter.traits.iterator.IteratorTakeWhile (core.iter.traits.iterator.IteratorSliceIter Std.U32)
      GnuHash.crowded.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2U32Bool) t = ok n ∧ n.val ≤ t.n.val
  back : ∀ t, ∃ n, core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.count (σ := σ)
    (core.iter.traits.iterator.IteratorTakeWhile (core.iter.traits.iterator.IteratorRev
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U32))
      GnuHash.crowded.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2U32Bool) t = ok n ∧ n.val ≤ t.n.val
  /-- The setting that turns the hash tables off can be read. -/
  trusted : ∃ b, tables_trusted (σ := σ) = ok b
  wide : ∀ s, ∃ r, bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U64.Insts.BytemuckPodPod) s = ok r
  narrow : ∀ s, ∃ r, bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) s = ok r

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem crowded_gives (calls : TableCalls σ) (g : GnuHash) : ∃ b, g.crowded (σ := σ) = ok b := by
  obtain ⟨xs,yields,offsets⟩ := RangeSteps.stepped GnuHash.crowded.LONG 0#usize (Slice.len g.chains) (by simp [GnuHash.crowded.LONG]) (by simp)
  have below := RangeSteps.below offsets
  obtain ⟨b,j,run⟩ := any_gives _ (GnuHash.crowded.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool (σ := σ)) (g.chains,()) yields (fun x mem => by
    have at_ : x ≤ g.chains.length := by have := below x mem; simp at this ⊢; omega
    have small : GnuHash.crowded.LONG.val = 64 := by simp [GnuHash.crowded.LONG]
    have gives : Gives (GnuHash.crowded.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut (σ := σ) (g.chains,()) x) fun r => r.2 = (g.chains,()) := by
      unfold GnuHash.crowded.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
      simp only [uncurry,core.slice.Slice.split_at]
      rw [dite_eq_left at_]
      refine .next (.value (P := fun _ => True) trivial) fun p _ _ => ?_
      refine .next (.value (P := fun _ => True) trivial) fun p _ _ => ?_
      refine .next (.value (P := fun _ => True) trivial) fun p _ _ => ?_
      refine .next (.value (P := fun t => t.n = GnuHash.crowded.LONG) rfl) fun t _ t_ => ?_
      refine .next (calls.forward _) fun n _ n_ => ?_
      split
      · refine .next (.value (P := fun _ => True) trivial) fun p _ _ => ?_
        refine .next (.value (P := fun _ => True) trivial) fun p _ _ => ?_
        refine .next (.value (P := fun _ => True) trivial) fun p _ _ => ?_
        refine .next (.value (P := fun t => t.n = GnuHash.crowded.LONG) rfl) fun t' _ t_' => ?_
        refine .next (calls.back _) fun m _ m_ => ?_
        rw [t_,small] at n_
        rw [t_',small] at m_
        obtain ⟨z,add1,add2,_⟩ := Straight.plusSize n m (by scalar_tac)
        simp only [add1,add2,lift,Std.bind_ok]
        exact .value rfl
      · exact .value rfl
    obtain ⟨⟨b,c⟩,run,rfl⟩ := gives
    exact ⟨b,run⟩)
  refine ⟨b,?_⟩
  unfold GnuHash.crowded
  have step : Iterator.step_by.trait_default (IteratorRange core.iter.range.StepUsize) ⟨0#usize,Slice.len g.chains⟩ GnuHash.crowded.LONG =
      ok ⟨⟨0#usize,Slice.len g.chains⟩,GnuHash.crowded.LONG⟩ := by
    simp [Iterator.step_by.trait_default,Iterator.step_by.default,GnuHash.crowded.LONG]
  simp only [step,Std.bind_ok,run,uncurry]

theorem visible_gives (l : Lookup) (i : Std.Usize) : ∃ o, l.visible i = ok o := by
  have eligible (s : bald_elf_abi.Sym) : ∃ b, l.eligible i s = ok b := by
    obtain ⟨b,run,_⟩ := HashedNames.binding_exact s
    unfold Lookup.eligible
    simp only [run,bald_elf_abi.Sym.sym_type,bald_elf_abi.Sym.is_undef,lift,Std.bind_ok]
    repeat' split
    all_goals first | exact ⟨_,rfl⟩ | (simp only [Std.bind_ok]; repeat' split; all_goals exact ⟨_,rfl⟩)
  unfold Lookup.visible
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,Std.bind_ok]
  cases l.syms[i]? with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual]⟩
  | some s =>
    simp only [core.option.Try.branch,Std.bind_ok]
    split
    · exact ⟨_,rfl⟩
    obtain ⟨b,run⟩ := eligible s
    simp only [run,Std.bind_ok,lift]
    split
    · simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      split
      · rename_i le
        generalize l.strtab.drop (UScalar.cast .Usize s.st_name) = u
        have bound (o : Option Std.Usize) (h : ∀ x, o = some x → x.val ≤ u.val.length) : (core.option.Option.unwrap_or o (Slice.len u)).val ≤ u.val.length := by
          cases o with
          | none => simp [core.option.Option.unwrap_or]
          | some x => simpa [core.option.Option.unwrap_or] using h x rfl
        simp only [Std.bind_ok,memchr_1.memchr.memchr]
        obtain ⟨w,cut⟩ := bald_dso_tables.to_ (d := u) (z := core.option.Option.unwrap_or (if h : u.val.findIdx (· == 0#u8) < u.val.length then
          some (Usize.ofNatCore (u.val.findIdx (· == 0#u8)) (by have := h.le.trans u.property; scalar_tac)) else none) (Slice.len u))
          (bound _ fun x is => by
            split at is
            · cases is; simp; omega
            · cases is)
        simp only [cut,Std.bind_ok,core.slice.Slice.is_empty]
        unfold core.bool.Bool.then
        split
        · simp only [Lookup.visible.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1SliceU8U16.call_once,uncurry,HashedNames.versym_exact,Std.bind_ok]
          exact ⟨some (w,HashedNames.version l i.val),by simp⟩
        · exact ⟨_,rfl⟩
      · exact ⟨none,by simp [core.option.FromResidual.from_residual]⟩
    · exact ⟨_,rfl⟩

theorem word_gives (bytes : Slice Std.U8) (i : Std.Usize) (small : i.val < 4) :
    ∃ o, GnuHash.parse.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call bytes i = ok o := by
  obtain ⟨z,times1,times2,_⟩ := Straight.timesSize i 4#usize (by have := Usize.max_def; scalar_tac)
  have gives : Gives (GnuHash.parse.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call bytes i) fun _ => True := by
    unfold GnuHash.parse.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call bald_binary_read.endian.ByteOrder.read.default
      bald_binary_read.endian.Endian.read
    simp only [times1,times2,lift,Std.bind_ok]
    refine .maybe .nothing fun e plus_ => ?_
    refine .next (P := fun _ => True) ?_ fun o _ _ => .maybe .nothing fun s _ => ?_
    · simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
      split <;> exact .value trivial
    refine .next (P := fun _ => True) ?_ fun r _ _ => ?_
    · show Gives (core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s) _
      unfold core.array.TryFromArrayCopySlice.try_from
      split <;> exact ⟨_,rfl,trivial⟩
    refine .next (P := fun _ => True) (by cases r <;> exact ⟨_,rfl,trivial⟩) fun o _ _ => .maybe .nothing fun a _ => ?_
    simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
    cases bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false <;> (simp only [Std.bind_ok]; exact ⟨_,rfl,trivial⟩)
  exact ⟨_,gives.choose_spec.1⟩

theorem trusted_gives (calls : TableCalls σ) (syms strtab) (l : Lookup) (g : GnuHash) :
    ∃ b, Lookup.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once (σ := σ) (syms,l,strtab) g = ok b := by
  have gives : Gives (Lookup.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once (σ := σ) (syms,l,strtab) g) fun _ => True := by
    unfold Lookup.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once
    obtain ⟨b,trust⟩ := calls.trusted
    simp only [uncurry,trust,Std.bind_ok]
    split
    · simp only [GnuHash.impl.symoffset,lift,Std.bind_ok]
      obtain ⟨xs,yields,_⟩ := range_yields (core.cmp.impls.OrdUsize.min (UScalar.cast .Usize g.symoffset) (Slice.len syms)) 0#usize
      obtain ⟨c,j,run⟩ := any_gives _ Lookup.new.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool l yields (fun x _ => by
        obtain ⟨o,seen⟩ := visible_gives l x
        refine ⟨core.option.Option.is_some o,?_⟩
        show Lookup.new.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut l x = _
        unfold Lookup.new.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        simp only [seen,Std.bind_ok])
      simp only [run,Std.bind_ok,memchr_1.memchr.memchr,uncurry]
      cases c <;> exact ⟨_,rfl,trivial⟩
    · exact ⟨_,rfl,trivial⟩
  exact ⟨_,gives.choose_spec.1⟩

/-- The table can be used, or cannot, but the question has an answer. -/
theorem lookup_gives (calls : TableCalls σ) (syms strtab versym versions first machine hash) :
    ∃ l, Lookup.new (σ := σ) syms strtab versym versions first machine hash = ok l := by
  unfold Lookup.new
  cases hash with
  | none => exact ⟨_,by simp only [core.option.Option.filter,Std.bind_ok]; rfl⟩
  | some g =>
    obtain ⟨b,test⟩ := trusted_gives calls syms strtab ⟨syms,strtab,versym,versions,first,decide (machine = bald_elf_types.EM_SPARCV9),some g⟩ g
    exact ⟨_,by simp only [core.option.Option.filter,test,Std.bind_ok]; rfl⟩

private theorem kept_gives {i : Std.U32} : Gives (core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from i) fun r =>
    Gives (core.result.Result.ok r) fun o => ∀ x, o = some x → x.val = i.val := by
  obtain ⟨r,run,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from.step_spec i)
  cases r with
  | Ok x => exact ⟨_,run,_,rfl,fun y is => fits_ok run rfl is⟩
  | Err e => exact ⟨_,run,_,rfl,fun y is => nomatch is⟩

/-- Reading a hash table returns, whatever the bytes are. Without a good table there is none. -/
theorem parse_gives (calls : TableCalls σ) (bytes : Slice Std.U8) (symbols : Std.Usize) (elf32 : Bool) (few : symbols.val < 2^60)
    (wide : 2^63 ≤ Std.Usize.max) : ∃ o, GnuHash.parse (σ := σ) bytes symbols elf32 = ok o := by
  have words (i : Std.Usize) (small : i.val < 4) : Gives (GnuHash.parse.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call bytes i) fun _ => True :=
    (word_gives bytes i small).imp fun _ h => ⟨h,trivial⟩
  have start : (16#usize : Std.Usize).val = 16 := rfl
  have cut {a z : Std.Usize} (le : a.val ≤ z.val) (top : z.val ≤ bytes.val.length) :
      Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨a,z⟩) fun _ => True :=
    (bald_dso_tables.cuts le top).imp fun _ h => ⟨h,trivial⟩
  have keep {α ε : Type} (r : core.result.Result α ε) : Gives (core.result.Result.ok r) fun _ => True := by cases r <;> exact ⟨_,rfl,trivial⟩
  have gives : Gives (GnuHash.parse (σ := σ) bytes symbols elf32) fun _ => True := by
    unfold GnuHash.parse
    refine .next (words _ (by decide)) fun o _ _ => .maybe .nothing fun nbucket _ => ?_
    refine .next (words _ (by decide)) fun o _ _ => .maybe .nothing fun symoffset _ => ?_
    refine .next (words _ (by decide)) fun o _ _ => .maybe .nothing fun size_ _ => ?_
    refine .next (words _ (by decide)) fun o _ _ => .maybe .nothing fun shift _ => ?_
    refine .next kept_gives fun r _ kept => .next kept fun o _ size_' => .maybe .nothing fun size' is => ?_
    have size_' := size_' _ is
    refine .next (P := fun u => u.val ≤ 8) (by split <;> exact ⟨_,rfl,by decide⟩) fun unit _ unit_ => ?_
    refine .next ⟨_,rfl,trivial⟩ fun o times (_ : True) => .maybe .nothing fun span is => ?_
    have span_ := times_ok times is
    have b1 : size'.val < 2^32 := by rw [size_']; exact size_.hBounds
    have b2 : span.val < 2^36 := by rw [span_]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt b1) unit_) (by decide)
    obtain ⟨bloom_end,s1,s1',bloom_⟩ := Straight.plusSize 16#usize span (by omega)
    simp only [s1,s1',lift,Std.bind_ok]
    refine .next kept_gives fun r _ kept => .next kept fun o _ count_ => .maybe .nothing fun count is => ?_
    have count_ := count_ _ is
    have b3 : count.val < 2^32 := by rw [count_]; exact nbucket.hBounds
    refine .maybe .nothing fun span2 is => ?_
    have span2_ : span2.val = count.val * 4 := times_ok rfl is
    obtain ⟨buckets_end,s2,s2',buckets_⟩ := Straight.plusSize bloom_end span2 (by omega)
    simp only [s2,s2',lift,Std.bind_ok]
    refine .next kept_gives fun r _ kept => .next kept fun o _ skipped_ => .maybe .nothing fun skipped is => ?_
    refine .maybe .nothing fun rest is => ?_
    have rest_ := minus_ok rfl is
    refine .maybe .nothing fun span3 is => ?_
    have span3_ : span3.val = rest.val * 4 := times_ok rfl is
    obtain ⟨chains_end,s3,s3',chains_⟩ := Straight.plusSize buckets_end span3 (by omega)
    simp only [s3,s3',lift,Std.bind_ok]
    split
    · exact ⟨_,rfl,trivial⟩
    split
    · exact ⟨_,rfl,trivial⟩
    split
    · exact ⟨_,rfl,trivial⟩
    split
    · exact ⟨_,rfl,trivial⟩
    rename_i inside
    have inside : chains_end.val ≤ bytes.val.length := by
      have : ¬ (Slice.len bytes).val < chains_end.val := inside
      simpa using this
    have wides (s) : Gives _ fun _ => True := (calls.wide s).imp fun _ h => ⟨h,trivial⟩
    have narrows (s) : Gives _ fun _ => True := (calls.narrow s).imp fun _ h => ⟨h,trivial⟩
    split
    · refine .next (cut (by omega) (by omega)) fun s _ _ => .next (narrows s) fun r _ _ => .next (keep r) fun o _ _ => .maybe .nothing fun bloom _ => ?_
      refine .next (cut (by omega) (by omega)) fun s _ _ => .next (narrows s) fun r _ _ => .next (keep r) fun o _ _ => .maybe .nothing fun buckets _ => ?_
      refine .next (cut (by omega) (by omega)) fun s _ _ => .next (narrows s) fun r _ _ => .next (keep r) fun o _ _ => .maybe .nothing fun chains _ => ?_
      exact ⟨_,rfl,trivial⟩
    · refine .next (cut (by omega) (by omega)) fun s _ _ => .next (wides s) fun r _ _ => .next (keep r) fun o _ _ => .maybe .nothing fun bloom _ => ?_
      refine .next (cut (by omega) (by omega)) fun s _ _ => .next (narrows s) fun r _ _ => .next (keep r) fun o _ _ => .maybe .nothing fun buckets _ => ?_
      refine .next (cut (by omega) (by omega)) fun s _ _ => .next (narrows s) fun r _ _ => .next (keep r) fun o _ _ => .maybe .nothing fun chains _ => ?_
      exact ⟨_,rfl,trivial⟩
  exact ⟨_,gives.choose_spec.1⟩

#print axioms parse_gives
#print axioms crowded_gives
#print axioms visible_gives
#print axioms lookup_gives
end bald_dso_gnu_hash

namespace bald_dso_tables
open Stub (field unsigned)
open bald_elf_abi (Shdr)
open bald_dso_gnu_hash (TableCalls)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The symbol table that this section holds is whole. -/
structure Symbols_ (d : List Std.U8) (hs : List Shdr) (versions : Option Std.Usize) (x : Shdr) : Prop where
  stride : x.sh_entsize.val = 24
  whole : x.sh_size.val % 24 = 0
  aligned : x.sh_offset.val % 8 = 0
  fits : x.sh_offset.val + x.sh_size.val ≤ d.length
  info : x.sh_info.val ≤ x.sh_size.val / 24
  versions : ∀ n, versions = some n → n.val = x.sh_size.val / 24
  strings : ∃ t, hs[x.sh_link.val]? = some t ∧ Strings d t

theorem dynsym_accepts (host : Host σ) (layout : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf) (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True)
    (calls : TableCalls σ) {d : Slice Std.U8} (at_ : CastsAt σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 8 d.val)
    (byte : CastsAt σ U8.Insts.BytemuckPodPod 1 1 d.val) {nm : Str} {eh} {hs : Slice Shdr} {x : Shdr} {versions} (table : Symbols_ d.val hs.val versions x)
    (hashes : ∀ h ∈ hs.val, h.sh_type.val = 0x6ffffff6 → h.sh_offset.val + h.sh_size.val ≤ d.val.length)
    {lld : Bool} (starts : lld = true → x.sh_info.val ≠ 0) :
    Accepts (dynsym (σ := σ) nm d eh hs x versions lld) fun t => t.strtab.val.length ≤ max 1 d.val.length := by
  obtain ⟨t,link,strings⟩ := table.strings
  have fits := table.fits
  have whole := table.whole
  have most := d.property
  obtain ⟨size,size_run⟩ := at_.size
  have size_ := layout.size _ size_run
  have entry : (UScalar.cast .U64 size : Std.U64).val = 24 := by rw [widened64,size_]
  have stride : x.sh_entsize = UScalar.cast .U64 size := UScalar.eq_of_val_eq (by rw [table.stride,entry])
  obtain ⟨q,quot,q_⟩ := quotient x.sh_size (UScalar.cast .U64 size) (by omega)
  rw [entry] at q_
  obtain ⟨n,wide,n_⟩ := host.whole q
  have same_ : core.option.Option.is_some_and dynsym.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool versions n = ok false := by
    cases is : versions with
    | none => rfl
    | some k =>
      have : k = n := UScalar.eq_of_val_eq (by rw [table.versions k is]; omega)
      subst this
      show dynsym.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once k k = ok false
      unfold dynsym.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
      simp
  have info : ¬ UScalar.cast .Usize x.sh_info > n := by
    intro h; have h : n.val < (UScalar.cast .Usize x.sh_info : Std.Usize).val := h
    rw [widened] at h; have := table.info; omega
  obtain ⟨rows,cast,_⟩ := casts host layout at_ (off := x.sh_offset) (count := n) (what := toStr "dynsym") table.aligned (by omega)
  obtain ⟨text,linked,_⟩ := links host (names := (nm,toStr "dynsym",toStr "dynstr")) link strings.kind strings.fits
  obtain ⟨t',link',_,_,text_⟩ := linked_ok host linked
  rw [link] at link'; cases link'
  obtain ⟨names,valid,_⟩ := bounds (nm := nm) (what := toStr ".dynstr") (strings.bounded text_)
  obtain ⟨i,it,iter,found⟩ := kind_finds hs (kind := bald_elf_types.SHT_GNU_HASH)
    (inst := dynsym.closure_3.Insts.CoreOpsFunctionFnMutTupleShared5Shared4ShdrBool) (f := ()) (fun a => rfl)
  have piece : Gives (core.option.Option.and_then (dynsym.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared4ShdrOptionShared5SliceU8 (σ := σ))
      (hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_HASH)) d) fun _ => True := by
    cases is : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_HASH) with
    | none => exact ⟨_,rfl,trivial⟩
    | some h =>
      have inside := hashes h (List.mem_of_find?_eq_some is) (by
        have := List.find?_some is
        rw [of_decide_eq_true this]; simp [bald_elf_types.SHT_GNU_HASH])
      obtain ⟨k,wide,k_⟩ := host.whole h.sh_size
      obtain ⟨u,run,_⟩ := casts host raw byte (off := h.sh_offset) (count := k) (what := toStr "") (Nat.mod_one _) (by omega)
      refine ⟨some u,?_,trivial⟩
      show dynsym.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared4ShdrOptionShared5SliceU8.call_once (σ := σ) d h = _
      unfold dynsym.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared4ShdrOptionShared5SliceU8.call_once
      simp only [wide,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,run]
  have few : n.val < 2^60 ∧ 2^63 ≤ Std.Usize.max := by
    have : Std.Usize.max = 2^64-1 := by simp [Usize.max,Usize.numBits_def,UScalarTy.numBits,host.wide]
    rw [this] at most ⊢; omega
  have read (o : Option (Slice Std.U8)) : Gives (core.option.Option.and_then
      (dynsym.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8OptionGnuHash (σ := σ)) o (eh,n)) fun _ => True := by
    cases o with
    | none => exact ⟨_,rfl,trivial⟩
    | some b =>
      obtain ⟨y,ident,_⟩ := Straight.result (Array.index_usize_spec eh.e_ident bald_elf_types.EI_WIDENED_ELF32 (by simp [bald_elf_types.EI_WIDENED_ELF32]))
      obtain ⟨g,run⟩ := bald_dso_gnu_hash.parse_gives calls b n (decide (y = bald_elf_types.ELFCLASS32)) few.1 few.2
      refine ⟨g,?_,trivial⟩
      show dynsym.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8OptionGnuHash.call_once (σ := σ) (eh,n) b = _
      unfold dynsym.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8OptionGnuHash.call_once
      simp only [uncurry,ident,Std.bind_ok,run]
  have kept (o : Option bald_dso_gnu_hash.GnuHash) : Gives (core.option.Option.filter
      (dynsym.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool (σ := σ)) o ()) fun _ => True := by
    cases o with
    | none => exact ⟨_,rfl,trivial⟩
    | some g =>
      obtain ⟨b,run⟩ := bald_dso_gnu_hash.crowded_gives calls g
      have : dynsym.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once (σ := σ) () g = ok (decide ¬ b = true) := by
        unfold dynsym.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once
        simp only [run,Std.bind_ok]
      exact ⟨_,by simp only [core.option.Option.filter,this,Std.bind_ok]; rfl,trivial⟩
  have long : names.val.length ≤ max 1 d.val.length := by
    rcases validated valid with h | ⟨_,h⟩
    · rw [h,text_]; simp only [field,List.length_take,List.length_drop]; omega
    · rw [h]; exact Nat.le_max_left 1 _
  unfold dynsym
  simp only [size_run,lift,Std.bind_ok,stride,bne_self_eq_false,Bool.false_eq_true,ite_false,multiple x.sh_size (UScalar.cast .U64 size) (by rw [entry]; exact whole),
    ite_true,quot,wide,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,same_,info,cast,
    core.result.Result.Insts.AnyhowContext.with_context,linked,valid,iter,found,uncurry]
  -- LLD also refuses a table without a local symbol.
  have first : lld = true → ¬ x.sh_info = 0#u32 := fun yes h => starts yes (by rw [h]; rfl)
  cases lld
  on_goal 2 => simp only [first rfl,ite_false,ite_true]
  all_goals exact Gives.also piece fun o1 _ _ => Gives.also (read o1) fun o2 _ _ => Gives.also (kept o2) fun g _ _ => .value long

#print axioms dynsym_accepts
end bald_dso_tables
end bald_dynamic
