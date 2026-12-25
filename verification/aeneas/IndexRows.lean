import ElfReplaceIndex
import StubBytes

/-! The rows which `indexed` records from an ELF64 symbol table. -/
open Aeneas Aeneas.Std Result bald_elf_replace_index
set_option linter.unusedSimpArgs false
namespace IndexRows
open Stub

/-- The little-endian number in `n` bytes at `k`. -/
def field (row : List Std.U8) (k n : Nat) : Nat := unsigned ((row.drop k).take n)

/-- The name at `k`, which ends before the first zero. -/
def text (names : List Std.U8) (k : Nat) : Option (List Std.U8) :=
  let rest := names.drop k
  if rest.findIdx (· == 0#u8) < rest.length then some (rest.take (rest.findIdx (· == 0#u8))) else none

structure Row where
  index : Nat
  term : List Std.U8
  defined : Bool
  weak : Bool

/-- What row `i` of the table contributes: nothing if it is local or has no name. -/
def entry (rows names : List Std.U8) (i : Nat) : Option Row :=
  let row := rows.drop (24 * i)
  let binding := field row 4 1 / 16
  if binding = 0 then none
  else (text names (field row 0 4)).map fun term => ⟨i,term,decide (field row 6 2 ≠ 0),decide (binding = 2)⟩

private theorem part (d : Slice Std.U8) (i n : Std.Usize) (fit : i.val + n.val ≤ d.val.length) :
    ∃ j, ∃ v : Slice Std.U8, Usize.checked_add i n = some j ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨i,j⟩ = ok (some v) ∧
      v.val = (d.val.drop i.val).take n.val := by
  have mx := d.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none => rw [h] at add; simp at add; omega
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    refine ⟨j,.from (d.val.slice i.val j.val) (by scalar_tac),rfl,?_,by simp [List.slice,eq]⟩
    have le : i ≤ j ∧ j ≤ d.length := ⟨by change i.val ≤ j.val; omega,by change j.val ≤ d.val.length; omega⟩
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,le,and_self,ite_true]

private theorem word16 (a : Std.Array Std.U8 2#usize) : (core.num.U16.from_le_bytes a).val = unsigned a.val := by
  rw [← little]
  exact BitVec.toNat_cast (by simp) (BitVec.fromLEBytes (a.val.map Std.U8.bv))

private theorem at16 (d : Slice Std.U8) (i : Std.Usize) (fit : i.val + 2 ≤ d.val.length) :
    ∃ v, bald_elf_replace_elf.u16_at d i = ok (some v) ∧ v.val = field d.val i.val 2 := by
  obtain ⟨j,v,add,got,val⟩ := part d i 2#usize fit
  have len : v.length = (2#usize : Std.Usize).val := by rw [Slice.length,val]; simp; omega
  have more : 2 ≤ d.val.length - i.val := by omega
  simp [bald_elf_replace_elf.u16_at,lift,add,got,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,more,
    core.result.Result.ok,word16,val,field]

private theorem at32 (d : Slice Std.U8) (i : Std.Usize) (fit : i.val + 4 ≤ d.val.length) :
    ∃ v, bald_elf_replace_elf.u32_at d i = ok (some v) ∧ v.val = field d.val i.val 4 := by
  obtain ⟨j,v,add,got,val⟩ := part d i 4#usize fit
  have len : v.length = (4#usize : Std.Usize).val := by rw [Slice.length,val]; simp; omega
  have more : 4 ≤ d.val.length - i.val := by omega
  simp [bald_elf_replace_elf.u32_at,lift,add,got,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,more,
    core.result.Result.ok,word32,val,field]

private theorem at64 (d : Slice Std.U8) (i : Std.Usize) (fit : i.val + 8 ≤ d.val.length) :
    ∃ v, bald_elf_replace_elf.u64_at d i = ok (some v) := by
  obtain ⟨j,v,add,got,val⟩ := part d i 8#usize fit
  have len : v.length = (8#usize : Std.Usize).val := by rw [Slice.length,val]; simp; omega
  have more : 8 ≤ d.val.length - i.val := by omega
  simp [bald_elf_replace_elf.u64_at,lift,add,got,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,more,
    core.result.Result.ok]

private theorem at8 (d : Slice Std.U8) (i : Std.Usize) (fit : i.val < d.val.length) :
    ∃ v, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) d i = ok (some v) ∧ v.val = field d.val i.val 1 := by
  refine ⟨d.val[i.val],?_,?_⟩
  · simp [core.slice.Slice.get,core.slice.index.Usize.get,fit]
  · rw [field,List.drop_eq_getElem_cons fit]
    rw [List.take_succ_cons,List.take_zero]
    rfl

private theorem widen (x : Std.U16) : (core.convert.num.FromU32U16.from x).val = x.val := by
  change (x.bv.setWidth 32).toNat = x.bv.toNat
  exact BitVec.toNat_setWidth_of_le (by decide)

theorem read (d : Slice Std.U8) (at_ : Std.Usize) (fit : at_.val + 24 ≤ d.val.length) :
    ∃ s, bald_elf_replace_elf.Symbol.read d at_ = ok (some s) ∧ s.name.val = field d.val at_.val 4 ∧
      s.info.val = field d.val (at_.val + 4) 1 ∧ s.shndx.val = field d.val (at_.val + 6) 2 := by
  have mx := d.property
  have room (n : Std.Usize) (h : n.val ≤ 24) := Straight.plusSize at_ n (by omega)
  obtain ⟨a4,p4,w4,v4⟩ := room 4#usize (by decide)
  obtain ⟨a5,p5,w5,v5⟩ := room 5#usize (by decide)
  obtain ⟨a6,p6,w6,v6⟩ := room 6#usize (by decide)
  obtain ⟨a8,p8,w8,v8⟩ := room 8#usize (by decide)
  obtain ⟨a16,p16,w16,v16⟩ := room 16#usize (by decide)
  change a4.val = at_.val + 4 at v4
  change a5.val = at_.val + 5 at v5
  change a6.val = at_.val + 6 at v6
  change a8.val = at_.val + 8 at v8
  change a16.val = at_.val + 16 at v16
  obtain ⟨n,rn,vn⟩ := at32 d at_ (by omega)
  obtain ⟨f,rf,vf⟩ := at8 d a4 (by omega)
  obtain ⟨o,ro,vo⟩ := at8 d a5 (by omega)
  obtain ⟨x,rx,vx⟩ := at16 d a6 (by omega)
  obtain ⟨y,ry⟩ := at64 d a8 (by omega)
  obtain ⟨z,rz⟩ := at64 d a16 (by omega)
  refine ⟨⟨n,f,o,core.convert.num.FromU32U16.from x,y,z⟩,?_,vn,by rw [← v4]; exact vf,?_⟩
  · simp only [bald_elf_replace_elf.Symbol.read,lift,bind_ok,core.option.Try.branch,p4,w4,p5,w5,p6,w6,p8,w8,p16,w16,
      rn,rf,ro,rx,ry,rz]
  · rw [← v6,← vx]
    exact widen x

theorem string (names : Slice Std.U8) (k : Std.U32) :
    ∃ o, bald_elf_replace_elf.string names k = ok o ∧ o.map (fun s => s.val) = text names.val k.val := by
  have mx := names.property
  by_cases room : k.val ≤ names.val.length
  · by_cases found : (names.val.drop k.val).findIdx (· == 0#u8) < (names.val.drop k.val).length
    · have limit := found
      rw [List.length_drop] at limit
      refine ⟨some (.from ((names.val.drop k.val).take ((names.val.drop k.val).findIdx (· == 0#u8))) (by simp; omega)),?_,by
        simp only [text,found,ite_true,Option.map_some]; simp⟩
      simp only [bald_elf_replace_elf.string,core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from,
        bind_ok,core.result.Result.ok,core.option.Try.branch,core.slice.Slice.get,
        core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      simp [-List.findIdx_lt_length,room,Slice.length,Slice.drop,memchr_1.memchr.memchr,limit,
        core.slice.index.SliceIndexRangeToUsizeSlice.index,List.slice,limit.le]
    · have limit := found
      rw [List.length_drop] at limit
      refine ⟨none,?_,by simp only [text,found,ite_false,Option.map_none]⟩
      simp only [bald_elf_replace_elf.string,core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from,
        bind_ok,core.result.Result.ok,core.option.Try.branch,core.slice.Slice.get,
        core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      simp [-List.findIdx_lt_length,room,Slice.length,Slice.drop,memchr_1.memchr.memchr,limit,
        core.option.FromResidual.from_residual]
  · refine ⟨none,?_,by simp [text,List.drop_eq_nil_iff.mpr (by omega : names.val.length ≤ k.val)]⟩
    simp only [bald_elf_replace_elf.string,core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from,
      bind_ok,core.result.Result.ok,core.option.Try.branch,core.slice.Slice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    simp [room,Slice.length,core.option.FromResidual.from_residual]

/-- A recorded symbol and the row it describes. Its index leads back to the name. -/
structure Matches [Foreign σ] (t : Symbols) (g : Global) (r : Row) : Prop where
  hash : ∃ s : Slice Std.U8, s.val = r.term ∧ name_hash s = ok g.hash
  symbol : g.symbol.val = r.index
  defined : g.defined = r.defined
  weak : g.weak = r.weak
  found : ∃ s : Slice Std.U8, s.val = r.term ∧ Global.name g t.symtab t.strtab = ok (some s)

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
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

private theorem bound (s : bald_elf_replace_elf.Symbol) :
    ∃ b, bald_elf_replace_elf.Symbol.binding s = ok b ∧ b.val = s.info.val / 16 := by
  refine ⟨⟨s.info.bv >>> 4⟩,?_,by change (s.info.bv >>> 4).toNat = _; simp [Nat.shiftRight_eq_div_pow]⟩
  exact Straight.shr s.info 4#i32 (by decide)

/-- The hint reads at most the first two pieces of a name, and each piece has a first byte. -/
private theorem hinted (k : Nat) (it : core.iter.adapters.take.Take (core.slice.iter.Chunks Std.U8)) (left : it.n.val = k) :
    prefetch_name_loop it = ok () := by
  induction k generalizing it with
  | zero =>
    have none_ : it.n = 0#usize := by apply UScalar.eq_of_val_eq; simpa using left
    rw [prefetch_name_loop,loop.eq_def]
    simp [prefetch_name_loop.body,core.iter.adapters.take.IteratorTake.next,none_]
  | succ k ih =>
    have some_ : ¬ it.n.val = 0 := by omega
    obtain ⟨m,less,vm⟩ := Straight.result (Std.Usize.sub_spec (x := it.n) (y := 1#usize) (by simp; omega))
    have left' : m.val = k := by simp at vm; omega
    rw [prefetch_name_loop,loop.eq_def]
    by_cases rest : it.iter.rest.val = []
    · have turned : prefetch_name_loop.body it = ok (.done ()) := by
        simp only [prefetch_name_loop.body,core.iter.adapters.take.IteratorTake.next,some_,ite_false,less,bind_ok,
          core.slice.iter.IteratorChunks.next,rest,List.isEmpty_nil,ite_true,uncurry]
      simp only [turned,bind_ok]
    · have wide := it.iter.positive
      have long := List.length_pos_of_ne_nil rest
      have turned : ∃ c, prefetch_name_loop.body it = ok (.cont ⟨c,m⟩) := by
        simp only [prefetch_name_loop.body,core.iter.adapters.take.IteratorTake.next,some_,ite_false,less,bind_ok,
          core.slice.iter.IteratorChunks.next,List.isEmpty_iff,rest,uncurry]
        exact ⟨_,by simp [Slice.index_usize,bald_parallel_write.prefetch_read,wide,long]; rfl⟩
      obtain ⟨c,turned⟩ := turned
      simp only [turned,bind_ok]
      exact ih ⟨c,m⟩ left'

/-- The hint for a later name returns. The offset of that symbol must fit, as it does for every slice in Rust. -/
private theorem hint (rows names : Slice Std.U8) (i : Std.Usize) (fit : (i.val + 12) * 24 ≤ Std.Usize.max) :
    prefetch_name rows names i = ok () := by
  have size : bald_elf_replace_elf.SYMBOL_SIZE.val = 24 := by simp [global_simps]
  have ahead : prefetch_name.AHEAD.val = 12 := by simp [global_simps]
  obtain ⟨p,rp,wp,vp⟩ := Straight.plusSize i prefetch_name.AHEAD (by rw [ahead]; omega)
  obtain ⟨q,rq,wq,vq⟩ := Straight.timesSize p bald_elf_replace_elf.SYMBOL_SIZE (by rw [size,vp,ahead]; exact fit)
  have got (d : Slice Std.U8) (r) : ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) d r = ok o := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    split <;> exact ⟨_,rfl⟩
  have first (d : Slice Std.U8) : ∃ o, core.slice.Slice.first_chunk 4#usize d = ok o := by
    unfold core.slice.Slice.first_chunk
    split <;> exact ⟨_,rfl⟩
  have last (o : Option (Slice Std.U8)) :
      (match o with
        | none => ok ()
        | some start => do
          let c ← core.slice.Slice.chunks start 32#usize
          let iter ← core.iter.traits.iterator.Iterator.take.trait_default (core.iter.traits.iterator.IteratorChunks Std.U8) c 2#usize
          prefetch_name_loop iter) = ok () := by
    cases o with
    | none => rfl
    | some start =>
      simp only [core.slice.Slice.chunks,core.iter.traits.iterator.Iterator.take.trait_default,
        core.iter.traits.iterator.Iterator.take.default]
      simp [hinted _ _ rfl]
  obtain ⟨o,ro⟩ := got rows ⟨q⟩
  have named : ∃ a, core.option.Option.and_then
      prefetch_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8OptionShared3ArrayU84 o () = ok a := by
    cases o with
    | none => exact ⟨none,rfl⟩
    | some row => exact first row
  obtain ⟨a,ra⟩ := named
  have found : ∃ b, core.option.Option.and_then
      prefetch_name.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ArrayU84OptionShared3SliceU8 a names = ok b := by
    cases a with
    | none => exact ⟨none,rfl⟩
    | some a =>
      simp only [core.option.Option.and_then,lift,bind_ok,
        prefetch_name.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ArrayU84OptionShared3SliceU8.call_once]
      exact got names _
  obtain ⟨b,rb⟩ := found
  simp only [prefetch_name,lift,rp,wp,rq,wq,bind_ok,ro,ra,rb]
  exact last b

/-- The loop as `indexed` calls it. -/
private abbrev step_ [Foreign σ] := globals_loop.body indexed.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8U32OptionU64
private abbrev run_ [Foreign σ] := globals_loop indexed.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8U32OptionU64

/-- The hash of a name in the string table. -/
private theorem hashed [Foreign σ] (hashes : ∀ s, ∃ h, name_hash s = ok h) (names : Slice Std.U8) (k : Std.U32)
    (o : Option (Slice Std.U8)) (ro : bald_elf_replace_elf.string names k = ok o) :
    match o with
    | none => indexed.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8U32OptionU64.call () (names,k) = ok none
    | some s => ∃ h, name_hash s = ok h ∧
        indexed.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8U32OptionU64.call () (names,k) = ok (some h) := by
  cases o with
  | none => simp [indexed.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8U32OptionU64.call,ro,core.option.Option.map]
  | some s =>
    obtain ⟨h,rh⟩ := hashes s
    exact ⟨h,rh,by simp [indexed.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8U32OptionU64.call,ro,core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8U64.call_once,rh]⟩

/-- One turn records the row's entry, if it has one. -/
private theorem turn [Foreign σ] (hashes : ∀ s, ∃ h, name_hash s = ok h) (t : Symbols) (i hi : Std.Usize)
    (more : i.val < hi.val) (inside : hi.val * 24 ≤ t.symtab.val.length) (narrow : hi.val ≤ 2^32)
    (ahead : t.symtab.val.length + 264 ≤ Std.Usize.max) (found : alloc.vec.Vec Global) (room : found.val.length < Std.Usize.max) :
    ∃ j : Std.Usize, ∃ next : alloc.vec.Vec Global, j.val = i.val + 1 ∧
      step_ t () ⟨i,hi⟩ found = ok (.cont (⟨j,hi⟩,next)) ∧
      match entry t.symtab.val t.strtab.val i.val with
      | none => next = found
      | some r => ∃ g, next.val = found.val ++ [g] ∧ Matches t g r := by
  have size : bald_elf_replace_elf.SYMBOL_SIZE.val = 24 := by simp [global_simps]
  have mx := t.symtab.property
  obtain ⟨j,vj,next⟩ := advance i hi more
  obtain ⟨p,rp,wp,vp⟩ := Straight.timesSize i bald_elf_replace_elf.SYMBOL_SIZE (by rw [size]; omega)
  rw [size] at vp
  obtain ⟨s,rs,vn,vi,vx⟩ := read t.symtab p (by omega)
  obtain ⟨b,rb,vb⟩ := bound s
  obtain ⟨o,ro,vo⟩ := string t.strtab s.name
  have at_ (k n : Nat) : field (t.symtab.val.drop (24 * i.val)) k n = field t.symtab.val (p.val + k) n := by
    rw [field,field,List.drop_drop,vp,Nat.mul_comm]
  have local_ : b = bald_elf_types.STB_LOCAL ↔ b.val = 0 := by
    rw [UScalar.eq_equiv]; simp [global_simps]
  have weak_ : b = bald_elf_types.STB_WEAK ↔ b.val = 2 := by
    rw [UScalar.eq_equiv]; simp [global_simps]
  simp only [step_,globals_loop.body,next,hint _ _ i (by omega : (i.val + 12) * 24 ≤ Std.Usize.max),bind_ok,uncurry,lift,rp,wp,rs,core.option.Try.branch,rb,entry,at_,← vi,← vb,Nat.add_zero,← vn,← vo,← vx]
  by_cases none_ : b.val = 0
  · refine ⟨j,found,vj,?_,?_⟩
    · simp only [local_.mpr none_,ite_true]
    · simp only [none_,ite_true]
  have called := hashed hashes t.strtab s.name o ro
  simp only [none_,mt local_.mp none_,ite_false]
  cases o with
  | none =>
    simp only [called,bind_ok]
    exact ⟨j,found,vj,rfl,rfl⟩
  | some s' =>
    obtain ⟨h,rh,called⟩ := called
    have cast : (UScalar.cast .U32 i).val = i.val :=
      (UScalar.cast_val_eq .U32 i).trans (Nat.mod_eq_of_lt (by change i.val < 2^32; omega))
    have back : UScalar.cast .Usize (UScalar.cast .U32 i) = i := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq,cast]
      exact Nat.mod_eq_of_lt i.bv.isLt
    obtain ⟨v,rv,vv⟩ := Straight.result (alloc.vec.Vec.push_spec found
      (⟨h,UScalar.cast .U32 i,s.shndx != core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF,
        decide (b = bald_elf_types.STB_WEAK)⟩ : Global) room)
    refine ⟨j,v,vj,by simp only [called,rv,bind_ok],_,vv,⟨s',rfl,rh⟩,cast,?_,by simp only [weak_],s',rfl,?_⟩
    · have undef : s.shndx = core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF ↔ s.shndx.val = 0 := by
        rw [UScalar.eq_equiv,widen]; simp [global_simps]
      by_cases z : s.shndx.val = 0
      · simp [undef.mpr z,z,widen,global_simps]
      · have ne := mt undef.mp z
        simp [ne,z]
    · simp only [Global.name,lift,bind_ok,back,rp,wp,rs,core.option.Try.branch,ro]

private theorem loops [Foreign σ] (hashes : ∀ s, ∃ h, name_hash s = ok h) (t : Symbols) (n : Nat) (i hi : Std.Usize)
    (left : i.val + n = hi.val) (inside : hi.val * 24 ≤ t.symtab.val.length) (narrow : hi.val ≤ 2^32)
    (ahead : t.symtab.val.length + 264 ≤ Std.Usize.max) (found : alloc.vec.Vec Global) (seen : found.val.length ≤ i.val) :
    ∃ v : alloc.vec.Vec Global, ∃ gs, run_ t ⟨i,hi⟩ () found = ok (some v) ∧ v.val = found.val ++ gs ∧
      List.Forall₂ (Matches t) gs ((List.range' i.val n).filterMap (entry t.symtab.val t.strtab.val)) := by
  have mx := t.symtab.property
  induction n generalizing i found with
  | zero =>
    refine ⟨found,[],?_,by simp,by simp⟩
    rw [run_,globals_loop,loop.eq_def]
    simp only [globals_loop.body,stop i hi (by omega),bind_ok,uncurry]
  | succ n ih =>
    obtain ⟨j,next,vj,step,made⟩ := turn hashes t i hi (by omega) inside narrow ahead found (by omega)
    rw [List.range'_succ,List.filterMap_cons]
    have again : run_ t ⟨i,hi⟩ () found = run_ t ⟨j,hi⟩ () next := by
      rw [run_,globals_loop,loop.eq_def]
      simp only [step,bind_ok]
      rfl
    rw [again]
    cases e : entry t.symtab.val t.strtab.val i.val with
    | none =>
      rw [e] at made
      subst made
      obtain ⟨v,gs,run,all,rows⟩ := ih j (by omega) next (by omega)
      exact ⟨v,gs,run,all,by rw [vj] at rows; exact rows⟩
    | some r =>
      rw [e] at made
      obtain ⟨g,grown,fits⟩ := made
      obtain ⟨v,gs,run,all,rows⟩ := ih j (by omega) next (by rw [grown,List.length_append]; simp; omega)
      exact ⟨v,g :: gs,run,by rw [all,grown,List.append_assoc]; rfl,.cons fits (by rw [vj] at rows; exact rows)⟩

/-- `indexed` reads every whole row from the first global on, and records the named
non-local ones once each and in order. Their indices recover the hashed names. The hint
for a later name computes an offset past the table's end, so the table must end that far
below the largest `usize`: a slice in Rust has at most half of it. -/
theorem recorded [Foreign σ] (hashes : ∀ s, ∃ h, name_hash s = ok h) (t : Symbols)
    (narrow : t.symtab.val.length / 24 ≤ 2^32) (ahead : t.symtab.val.length + 264 ≤ Std.Usize.max) :
    let count := t.symtab.val.length / 24
    let first := min t.first_global.val count
    ∃ v : alloc.vec.Vec Global, indexed t = ok (some v) ∧
      List.Forall₂ (Matches t) v.val
        ((List.range' first (count - first)).filterMap (entry t.symtab.val t.strtab.val)) := by
  intro count first
  have size : bald_elf_replace_elf.SYMBOL_SIZE.val = 24 := by simp [global_simps]
  obtain ⟨c,rc,vc⟩ := Straight.result (Std.Usize.div_spec (Slice.len t.symtab) (y := bald_elf_replace_elf.SYMBOL_SIZE)
    (by rw [size]; decide))
  rw [size,Slice.len_val] at vc
  change c.val = count at vc
  have low : (core.cmp.impls.OrdUsize.min t.first_global c).val = first := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  obtain ⟨v,gs,run,all,rows⟩ := loops hashes t (count - first) (core.cmp.impls.OrdUsize.min t.first_global c) c
    (by omega) (by omega) (by omega) ahead (alloc.vec.Vec.new Global) (by simp)
  refine ⟨v,?_,?_⟩
  · simp only [indexed,globals,rc,bind_ok,lift]
    exact run
  · rw [low] at rows
    rw [show v.val = gs by simpa using all]
    exact rows

#print axioms recorded

end IndexRows
