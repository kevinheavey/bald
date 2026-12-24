import NameLookup

/-! The key of a symbol name can always be computed, however long the name is: the hash stays inside the name and its keys, and
the rounds for names over 8 KiB end. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_name
namespace NameTotal
open NameLookup
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem of_total {α : Type} {m : Result α} (h : ∃ x, m = ok x) : m ⦃ _ => True ⦄ := by
  obtain ⟨x,run⟩ := h
  rw [run]; simp

/-- A loop returns a value with a property if each step keeps an invariant and lowers a number. -/
theorem loops {α β : Type} {body : α → Result (ControlFlow α β)} {P : β → Prop} (Inv : α → Prop) (left : α → Nat)
    (goes : ∀ x, Inv x → body x ⦃ r => match r with | .cont y => Inv y ∧ left y < left x | .done z => P z ⦄) :
    ∀ x, Inv x → loop body x ⦃ P ⦄ := by
  intro x
  induction h : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro inv
    obtain ⟨r,run,is⟩ := Straight.result (goes x inv)
    rw [loop,run]
    cases r with
    | cont y => simpa using ih _ (h ▸ is.2) y rfl is.1
    | done y => simpa using is

/-! Without overflow checks, sums and products wrap. They have the same values if they fit. -/

@[local step]
theorem plus_ (x y : Std.Usize) (h : x.val + y.val ≤ Std.Usize.max) : lift (Std.Usize.wrapping_add x y) ⦃ z => z.val = x.val + y.val ⦄ := by
  obtain ⟨z,_,wrap,is⟩ := Straight.plusSize x y h
  rw [lift,wrap]; simpa using is

@[local step]
theorem minus_ (x y : Std.Usize) (h : y.val ≤ x.val) : lift (Std.Usize.wrapping_sub x y) ⦃ z => z.val = x.val - y.val ⦄ := by
  obtain ⟨z,_,wrap,is⟩ := Straight.minusSize x y h
  rw [lift,wrap]; simpa using is

@[local step]
theorem times_ (x y : Std.Usize) (h : x.val * y.val ≤ Std.Usize.max) : lift (Std.Usize.wrapping_mul x y) ⦃ z => z.val = x.val * y.val ⦄ := by
  obtain ⟨z,_,wrap,is⟩ := Straight.timesSize x y h
  rw [lift,wrap]; simpa using is

@[local step]
theorem next_ (x y : Std.U64) (h : x.val + y.val ≤ Std.U64.max) : lift (Std.U64.wrapping_add x y) ⦃ z => z.val = x.val + y.val ⦄ := by
  obtain ⟨z,_,wrap,is⟩ := Straight.plus64 x y h
  rw [lift,wrap]; simpa using is

private theorem little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
  unfold bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN; rfl

@[local step]
theorem reads64 (s : Slice Std.U8) (i : Std.Usize) (h : i.val+8 ≤ s.val.length) :
    bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError s i ⦃ _ => True ⦄ := by
  refine of_total ?_
  obtain ⟨e,add,wrap,ee⟩ := Straight.plusSize i 8#usize (by have := s.property; scalar_tac)
  have ee : e.val = i.val+8 := by simpa using ee
  obtain ⟨r,cut,val⟩ := Stub.middle s i e (by omega) (by omega)
  obtain ⟨a,copy,_⟩ := Stub.array (n := 8#usize) r (by rw [val,ee]; simp; omega)
  refine ⟨core.num.U64.from_le_bytes a,?_⟩
  unfold bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError,U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,
    core.slice.index.Slice.index,core.convert.TryInto.Blanket.try_into,Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,add,wrap,lift,cut,copy,
    bind_ok,bind_tc_ok]
  rw [little]; rfl

@[local step]
theorem partial_ (s : Slice Std.U8) (k : Std.Usize) (below : k.val < s.val.length) (near : s.val.length < k.val + 8) :
    load_partial_word s k ⦃ _ => True ⦄ := of_total (partial_total s k below near)

@[local step]
theorem chunked {T : Type} (n : Std.Usize) (s : Slice T) (pos : 0 < n.val) :
    core.slice.Slice.as_chunks n s ⦃ a b => a.val.length = s.val.length / n.val ∧ b.val.length = s.val.length % n.val ⦄ := by
  unfold core.slice.Slice.as_chunks
  simp only [show ¬n.val = 0 by omega,ite_false]
  simp only [Std.WP.spec_ok]
  refine ⟨by simp,?_⟩
  simp only [List.length_drop,Slice.from_val]
  have := Nat.div_add_mod s.val.length n.val
  have : s.val.length / n.val * n.val = n.val * (s.val.length / n.val) := Nat.mul_comm _ _
  omega

@[local step]
theorem pair_ (block : Array Std.U8 16#usize) (key : Array Std.U64 2#usize) : nh_chunk.pair block key ⦃ _ => True ⦄ := by
  unfold nh_chunk.pair
  step*

@[local step]
theorem push_ (w : Std.U64) (wi : Std.Usize) (pending : Option Std.U64) (acc : Std.U128) (keys : NameHashKeys) (inside : wi.val < 1026) :
    nh_push w wi pending acc keys ⦃ wi' _ _ => wi'.val = wi.val+1 ⦄ := by
  unfold nh_push core.option.Option.take
  cases pending <;> step*

/-- One step over two slices together. -/
theorem zipped {A B : Type} (z : core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter A)
      (core.iter.traits.iterator.IteratorSliceIter B) z ⦃ o z' => o = none ∨
        z.fst.i < z.fst.slice.val.length ∧ z'.fst.slice = z.fst.slice ∧ z'.fst.i = z.fst.i+1 ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [core.slice.iter.IteratorSliceIter.next]
  by_cases a : z.fst.i < z.fst.slice.val.length
  · by_cases b : z.snd.i < z.snd.slice.val.length
    · simp [a,b]
    · simp [a,b]
  · simp [a]

@[local step]
theorem groups_ {it} {a b : Std.U128} : nh_chunk_loop0 it a b ⦃ _ _ => True ⦄ := by
  unfold nh_chunk_loop0
  refine loops (P := fun _ => True) (fun _ => True) (fun x => x.1.fst.slice.val.length - x.1.fst.i) ?_ _ trivial
  rintro ⟨it,a,b⟩ -
  dsimp only
  unfold nh_chunk_loop0.body
  obtain ⟨⟨o,it'⟩,run,is⟩ := Straight.result (zipped it)
  rw [run]
  cases o with
  | none => simp
  | some p =>
    obtain ⟨p,k⟩ := p
    have is := is.resolve_left nofun
    step*

@[local step]
theorem rest_ {it} {a : Std.U128} : nh_chunk_loop1 it a ⦃ _ => True ⦄ := by
  unfold nh_chunk_loop1
  refine loops (P := fun _ => True) (fun _ => True) (fun x => x.1.fst.slice.val.length - x.1.fst.i) ?_ _ trivial
  rintro ⟨it,a⟩ -
  dsimp only
  unfold nh_chunk_loop1.body
  obtain ⟨⟨o,it'⟩,run,is⟩ := Straight.result (zipped it)
  rw [run]
  cases o with
  | none => simp
  | some p =>
    obtain ⟨p,k⟩ := p
    have is := is.resolve_left nofun
    step*

@[local step]
theorem iter_ {T : Type} (s : Slice T) : core.slice.Slice.iter s ⦃ _ => True ⦄ := by
  unfold core.slice.Slice.iter; simp

@[local step]
theorem zip_ {A B : Type} (it : core.slice.iter.Iter A) (s : Slice B) :
    core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter A)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B) it s ⦃ _ => True ⦄ := by
  unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default
  simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]

@[local step]
theorem chunk_ (whole : Slice Std.U8) (keys : NameHashKeys) (tag : Std.U64) (few : whole.val.length ≤ 8192) : nh_chunk whole keys tag ⦃ _ => True ⦄ := by
  have words : NH_CHUNK_WORDS.val = 1024 := by simp [NH_CHUNK_WORDS]
  unfold nh_chunk
  step*
  refine Std.WP.spec_bind (Pₘ := fun r => r.2.1.val = whole.val.length / 8) ?_ ?_
  · cases o with
    | none =>
      have : tail.val.length < 8 := by
        by_contra no
        obtain ⟨_,no,_⟩ := o_post (by omega)
        cases no
      simp only [Std.WP.spec_ok]
      simp only [Slice.len_val,Slice.length] at wi_post
      omega
    | some word =>
      have : 8 ≤ tail.val.length := by
        by_contra no
        cases o_post1 (by omega)
      simp only [Slice.len_val,Slice.length] at wi_post
      step*
  rintro ⟨acc3,wi1,pending⟩ at_
  dsimp only at at_ ⊢
  step*
  have some_ : (remainder != 0#usize) = true → 0 < remainder.val := fun yes => Nat.pos_of_ne_zero fun zero =>
    (bne_iff_ne.mp yes) ((UScalar.eq_equiv _ _).mpr zero)
  refine Std.WP.spec_bind (Pₘ := fun r => r.2.1.val ≤ 1024) ?_ ?_
  · step*
    all_goals
      have := some_ (by assumption)
      simp only [Slice.len_val,Slice.length] at *
      omega
  rintro ⟨acc4,wi2,pending1⟩ few'
  dsimp only at few' ⊢
  step*

/-- One more chunk of at most `width` bytes. -/
theorem next_chunk {T : Type} (it : core.slice.iter.Chunks T) : core.slice.iter.IteratorChunks.next it ⦃ o it' =>
    match o with
    | none => True
    | some c => c.val.length ≤ it.width.val ∧ 0 < it.rest.val.length ∧ it'.rest.val.length = it.rest.val.length - it.width.val ∧ it'.width = it.width ⦄ := by
  unfold core.slice.iter.IteratorChunks.next
  split
  · simp
  · rename_i some_
    have : 0 < it.rest.val.length := by
      rw [List.length_pos_iff]
      simpa using some_
    simp [this]

theorem digests_loop {it : core.slice.iter.Chunks Std.U8} {keys tag out} {most : Nat} (width : it.width.val = 8192) (fits : most ≤ Std.Usize.max)
    (room : out.val.length + 16*((it.rest.val.length+8191)/8192) ≤ most) :
    name_confirm.digests_loop it keys tag out ⦃ out => out.val.length ≤ most ⦄ := by
  unfold name_confirm.digests_loop
  refine loops (P := fun out : alloc.vec.Vec Std.U8 => out.val.length ≤ most) (fun x : core.slice.iter.Chunks Std.U8 × alloc.vec.Vec Std.U8 => x.1.width.val = 8192 ∧ x.2.val.length + 16*((x.1.rest.val.length+8191)/8192) ≤ most)
    (fun x => x.1.rest.val.length) ?_ (it,out) ⟨width,room⟩
  rintro ⟨it,out⟩ ⟨width,room⟩
  dsimp only at width room ⊢
  unfold name_confirm.digests_loop.body
  obtain ⟨⟨o,it'⟩,run,is⟩ := Straight.result (next_chunk it)
  rw [run]
  cases o with
  | none => simpa using by omega
  | some c =>
    obtain ⟨small,some_,less,same_⟩ := is
    step*
    have grown : out1.val.length = out.val.length+16 := by
      rw [out1_post,List.length_append,s_post]
      simp
    refine ⟨by rw [same_]; exact width,?_,?_⟩ <;> omega

/-- The digests of a long name take sixteen bytes for each 8 KiB. -/
@[local step]
theorem digests_ (s : Slice Std.U8) (keys : NameHashKeys) (tag : Std.U64) (long : 8192 < s.val.length) :
    name_confirm.digests s keys tag ⦃ out => out.val.length < s.val.length ⦄ := by
  have words : NH_CHUNK_WORDS.val = 1024 := by simp [NH_CHUNK_WORDS]
  have size := s.property
  have count : s.val.length ⌈/⌉ 8192 = (s.val.length+8191)/8192 := by
    rw [Nat.ceilDiv_eq_add_pred_div]; rfl
  unfold name_confirm.digests name_confirm.CHUNK
  step*
  · simp only [Slice.len_val,Slice.length] at i2_post
    have wide : i1.val = 8192 := by omega
    rw [wide] at i2_post
    refine Std.WP.spec_mono (digests_loop (most := 16*((s.val.length+8191)/8192)) (by rw [i1_post]; omega) (by omega) ?_) ?_
    · rw [s_post]; simp [alloc.vec.Vec.with_capacity]
    · intro out few
      omega

/-- Rounds over the digests end at most 8 KiB. -/
@[local step]
theorem rounds_ {n : Std.Usize} {keys : NameHashKeys} {len level : Std.U64} {cur : alloc.vec.Vec Std.U8} (cut : n.val = 8192)
    (room : level.val + cur.val.length ≤ Std.U64.max) : name_confirm_loop n keys len cur level ⦃ out _ => out.val.length ≤ 8192 ⦄ := by
  unfold name_confirm_loop
  refine loops (P := fun r : alloc.vec.Vec Std.U8 × Std.U64 => r.1.val.length ≤ 8192)
    (fun x : alloc.vec.Vec Std.U8 × Std.U64 => x.2.val + x.1.val.length ≤ Std.U64.max) (fun x => x.1.val.length) ?_ (cur,level) room
  rintro ⟨cur,level⟩ room
  dsimp only at room ⊢
  unfold name_confirm_loop.body
  have test : ¬cur.len ≤ n → 8192 < cur.val.length := fun no => by
    have : ¬cur.len.val ≤ n.val := no
    simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at this
    omega
  step*
  · have : ¬cur.len ≤ n := by assumption
    simpa [alloc.vec.Vec.deref] using test this
  · have : cur1.val.length < cur.val.length := by simpa [alloc.vec.Vec.deref] using cur1_post
    exact ⟨by omega,this⟩

@[local step]
theorem short_ (keys : NameHashKeys) (s : Slice Std.U8) (few : s.len.val < 16) : short_confirm keys s ⦃ _ => True ⦄ :=
  of_total (confirm_total keys s (by simpa using few))

@[local step]
theorem confirm_ (keys : NameHashKeys) (s : Slice Std.U8) : name_confirm keys s ⦃ _ => True ⦄ := by
  have words : NH_CHUNK_WORDS.val = 1024 := by simp [NH_CHUNK_WORDS]
  have size := s.property
  unfold name_confirm name_confirm.CHUNK
  step*
  · have wide : Std.Usize.max ≤ Std.U64.max := by
      simp only [Std.Usize.max,Std.Usize.numBits_def]
      rcases System.Platform.numBits_eq with h | h <;> simp [h,Std.U64.max,Std.U64.numBits]
    show 1 + cur.val.length ≤ Std.U64.max
    omega
  · simpa [alloc.vec.Vec.deref] using cur1_post

@[local step]
theorem widened (x : Std.U64) : (lift (core.convert.num.FromU128U64.from x)) ⦃ y => y.val < 2^64 ⦄ := by
  simp only [lift,Std.WP.spec_ok]
  have small : x.bv.toNat < 2^64 := x.bv.isLt
  change (x.bv.setWidth 128).toNat < 2^64
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) small

@[local step]
theorem product (x y : Std.U128) (a : x.val < 2^64) (b : y.val < 2^64) : x * y ⦃ _ => True ⦄ := by
  have : x.val * y.val ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨z,run,_⟩ := Straight.result (UScalar.mul_spec (x := x) (y := y) (by
    refine this.trans ?_
    simp [UScalar.max,Std.U128.max,Std.U128.numBits]))
  rw [run]; simp

@[local step]
theorem word_ (words : Slice (Array Std.U8 8#usize)) (keys : NameHashKeys) (i : Std.Usize) (inside : i.val < words.val.length) (few : i.val < 1026) :
    name_key.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call (words,keys) i ⦃ _ => True ⦄ := by
  unfold name_key.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
  step*

@[local step]
theorem fours_ {words : Slice (Array Std.U8 8#usize)} {wi} {keys : NameHashKeys} {a b} (few : words.val.length ≤ 1024) (start : wi.val ≤ words.val.length) :
    name_key_loop words wi keys a b ⦃ wi' _ _ => wi'.val ≤ words.val.length ∧ words.val.length < wi'.val + 4 ⦄ := by
  unfold name_key_loop
  refine loops (P := fun r : Std.Usize × Std.U128 × Std.U128 => r.1.val ≤ words.val.length ∧ words.val.length < r.1.val + 4)
    (fun x : Std.Usize × Std.U128 × Std.U128 => x.1.val ≤ words.val.length) (fun x => words.val.length - x.1.val) ?_ (wi,a,b) start
  rintro ⟨wi,a,b⟩ inside
  dsimp only at inside ⊢
  unfold name_key_loop.body
  step*

@[local step]
theorem route_ (s : Slice Std.U8) : name_route_hash s ⦃ _ => True ⦄ := of_total (route_total s)

theorem key_ (keys : NameHashKeys) (s : Slice Std.U8) : name_key keys s ⦃ _ => True ⦄ := by
  have words : NH_CHUNK_WORDS.val = 1024 := by simp [NH_CHUNK_WORDS]
  unfold name_key
  step*
  have len : s.len.val = s.val.length := by simp [Slice.length]
  have whole : s.val.length ≤ 8192 := by
    have : s.len.val ≤ i.val := by assumption
    omega
  refine Std.WP.spec_bind (Pₘ := fun r => r.1.val ≤ words.val.length ∧ words.val.length < r.1.val + 2) ?_ ?_
  · step*
  rintro ⟨wi1,acc2⟩ ⟨at_,near⟩
  dsimp only at at_ near ⊢
  refine Std.WP.spec_bind (Pₘ := fun r => r.1.val = words.val.length) ?_ ?_
  · step*
  rintro ⟨wi2,acc3,pending⟩ end_
  dsimp only at end_ ⊢
  step*
  refine Std.WP.spec_bind (Pₘ := fun r => r.1.val ≤ 1024) ?_ ?_
  · step*
  rintro ⟨wi3,acc4,pending1⟩ few
  dsimp only at few ⊢
  step*
  refine Std.WP.spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => ?_
  · step*
  step*

/-- A name of a string table has the bytes before its NUL. Its key is the one of these bytes, and it always has one. -/
theorem lookup_total (keys : NameHashKeys) (t : Slice Std.U8) (offset : Std.U32) :
    ∃ (found : Slice Std.U8) (route confirm : Std.U64), c_str_hash2 keys t offset = ok (found,route,confirm) ∧
      found.val = cString (t.val.drop offset.val) ∧ ∃ n, name_key keys found = ok (n,route,confirm) := by
  obtain ⟨found,bytes,run⟩ := lookup_exact keys t offset
  obtain ⟨⟨n,route,confirm⟩,key,_⟩ := Straight.result (key_ keys found)
  exact ⟨found,route,confirm,by rw [run,key]; simp,bytes,n,key⟩

#print axioms lookup_total
end NameTotal
