import ElfReplaceDynsym
import PartialLoop
import Straight
import YieldLoop

/-! The `.gnu.hash` table that a relink makes for its exports: the loader finds each of them by its hash. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym
open PartialLoop (Gives)
open YieldLoop (ordered numbered_at flatMap extended_by filled same_value)
namespace HashTable
-- Arithmetic has different functions with and without overflow checks.
set_option linter.unusedSimpArgs false

def words (ws : List Std.U32) : List Std.U8 := ws.flatMap fun w => (core.num.U32.to_le_bytes w).val
def longs (ws : List Std.U64) : List Std.U8 := ws.flatMap fun w => (core.num.U64.to_le_bytes w).val

/-- Entry `n` of the chains: the hash without its lowest bit, which says whether the bucket ends here. -/
def Ends (buckets : Std.U32) (hashes : List Std.U32) (n : Nat) : Prop :=
  ∀ next, hashes[n+1]? = some next → ∀ here, hashes[n]? = some here → next.val % buckets.val ≠ here.val % buckets.val

/-- The three parts of a table for the hashes so far. -/
structure Parts (s : hash.Shape) (hashes before : List Std.U32) (filter : List Std.U64) (buckets chain : List Std.U32) : Prop where
  words : filter.length = s.filter_words.val
  /-- The two bits of each hash are in the filter. -/
  bits : ∀ h ∈ before, ∃ w, filter[h.val / 64 % s.filter_words.val]? = some w ∧
    w.val.testBit (h.val % 64) ∧ w.val.testBit (h.val / 2^s.shift.val % 64)
  count : buckets.length = s.buckets.val
  /-- A bucket has the number of the first symbol that belongs in it, or 0. -/
  starts : ∀ b x, buckets[b]? = some x → (x.val = 0 ∧ ∀ h ∈ before, h.val % s.buckets.val ≠ b) ∨
    ∃ m h, x.val = s.first.val + m ∧ before[m]? = some h ∧ h.val % s.buckets.val = b ∧
      ∀ k < m, ∀ h, before[k]? = some h → h.val % s.buckets.val ≠ b
  /-- Each symbol has its hash, and the lowest bit is 1 exactly at the end of its bucket. -/
  chains : chain.length = before.length ∧ ∀ n h, before[n]? = some h → ∃ x, chain[n]? = some x ∧
    x.val / 2 = h.val / 2 ∧ (x.val % 2 = 1 ↔ Ends s.buckets hashes n)

/-! # One more hash -/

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

private theorem link (h : Std.U32) (last : Bool) : ((h &&& ~~~1#u32) ||| core.convert.num.FromU32Bool.from last).val =
    2 * (h.val / 2) + last.toNat := by
  have one : (core.convert.num.FromU32Bool.from last).val = last.toNat := by cases last <;> rfl
  have rest : (~~~1#u32 : Std.U32).val = 2^32 - 1 - 1 := rfl
  rw [UScalar.val_or,UScalar.val_and,one,rest]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_and,Nat.sub_sub,Nat.testBit_two_pow_sub_succ (by decide)]
  cases i with
  | zero => cases last <;> simp [Nat.testBit_zero]
  | succ i =>
    have low : last.toNat.testBit (i+1) = false := by
      rw [Nat.testBit_succ]; cases last <;> simp
    have top : (2 * (h.val / 2) + last.toNat) / 2 = h.val / 2 := by
      have := Bool.toNat_le last; omega
    rw [low,Nat.testBit_succ (2 * (h.val / 2) + last.toNat),top,← Nat.testBit_succ]
    by_cases small : i + 1 < 32
    · simp [small,Nat.testBit_succ]
    · have : h.val.testBit (i+1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.hBounds (Nat.pow_le_pow_right (by decide) (by simpa using small)))
      simp [this]

private theorem divided (x y : Std.U32) (nz : y.val ≠ 0) : ∃ z, x / y = ok z ∧ z.val = x.val / y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (U32.div_spec x (y := y) nz)
  exact ⟨z,run,by simpa using is⟩

private theorem left_over (x y : Std.U32) (nz : y.val ≠ 0) : ∃ z, x % y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (U32.rem_spec x (y := y) nz)
  exact ⟨z,run,by simpa using is⟩

private theorem to_size (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds ?_)
  scalar_tac

private theorem linked {s : hash.Shape} {hashes : Slice Std.U32} {before rest : List (Std.Usize × Std.U32)} {n : Std.Usize}
    {h : Std.U32} (are : (before ++ (n,h) :: rest).map (·.2) = hashes.val) (n_ : n.val = before.length)
    (pow : ∃ k, s.filter_words.val = 2^k) (some_ : s.buckets.val ≠ 0) (first : s.first.val ≠ 0)
    (small : s.first.val + hashes.val.length ≤ 2^32) (shift : s.shift.val < 32) (it it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32))
    (next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) it =
      ok (some (n,h),it')) (filter : alloc.vec.Vec Std.U64) (buckets chain : alloc.vec.Vec Std.U32)
    (was : Parts s hashes.val (before.map (·.2)) filter.val buckets.val chain.val) :
    Gives (hash.Shape.build_loop0.body s.buckets s.first s.filter_words s.shift hashes it filter buckets chain) fun r =>
      ∃ f b c, r = cont (it',f,b,c) ∧ Parts s hashes.val ((before ++ [(n,h)]).map (·.2)) f.val b.val c.val := by
  have here : hashes.val[n.val]? = some h := by rw [← are,n_]; simp
  have lt : n.val < hashes.val.length := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨k,pow⟩ := pow
  have wide : 0 < 2^k := Nat.two_pow_pos k
  unfold hash.Shape.build_loop0.body
  obtain ⟨i4,r4,v4⟩ := divided h 64#u32 (by decide)
  obtain ⟨i7,a7,b7,v7⟩ := Straight.minusSize filter.len 1#usize (by have := was.words; simp; omega)
  obtain ⟨i8,r8,v8⟩ := left_over h 64#u32 (by decide)
  obtain ⟨i9,r9,s9,v9⟩ := bit (k := i8) (by rw [v8]; exact Nat.mod_lt _ (by decide))
  have r10 := Straight.shrBy h s.shift shift
  have s10 := Straight.shrU32By h s.shift shift
  obtain ⟨i11,r11,v11⟩ := left_over ⟨h.bv >>> s.shift.val⟩ 64#u32 (by decide)
  obtain ⟨i12,r12,s12,v12⟩ := bit (k := i11) (by rw [v11]; exact Nat.mod_lt _ (by decide))
  obtain ⟨i16,r16,v16⟩ := left_over h s.buckets some_
  have n32 : (UScalar.cast .U32 n : Std.U32).val = n.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (show n.val < 2^32 by omega)
  obtain ⟨y,a19,b19,y_⟩ := Straight.plus32 s.first (UScalar.cast .U32 n) (by rw [n32]; scalar_tac)
  simp only [next,bind_ok,uncurry,a19,b19,r4,lift,a7,b7,r8,r9,s9,r10,s10,r11,r12,s12,r16]
  refine Gives.step fun ⟨old,back⟩ got => ?_
  obtain ⟨there,back_⟩ := PartialLoop.got_mut _ got
  dsimp only at there back_ ⊢
  refine Gives.step fun start got => ?_
  have start_ := PartialLoop.got _ got
  rw [show ((filter.len).val - (1#usize : Std.Usize).val) = filter.val.length - 1 by simp] at v7
  have word_ : ((UScalar.cast .Usize i4 : Std.Usize) &&& i7).val = h.val / 64 % s.filter_words.val := by
    rw [masked _ _ (k := k) (by rw [v7,was.words,pow]; omega),to_size,v4,v7,was.words,pow]
    congr 1; omega
  have bucket_ : (UScalar.cast .Usize i16 : Std.Usize).val = h.val % s.buckets.val := by rw [to_size,v16]
  refine Gives.step fun pair made => ?_
  have both : pair.1.val = filter.val.set (h.val / 64 % s.filter_words.val) (old ||| (i9 ||| i12)) ∧
      ((start.val = 0 ∧ ∃ x : Std.U32, x.val = s.first.val + n.val ∧ pair.2.val = buckets.val.set (h.val % s.buckets.val) x) ∨
        (start.val ≠ 0 ∧ pair.2 = buckets)) := by
    split at made
    · rename_i zero
      obtain ⟨⟨_,put⟩,got,made⟩ := PartialLoop.bound made
      obtain ⟨_,put_⟩ := PartialLoop.got_mut _ got
      obtain rfl := same_value made
      refine ⟨by rw [← word_]; exact back_ _,.inl ⟨by rw [zero]; rfl,y,by rw [y_,n32],?_⟩⟩
      rw [← bucket_]; exact put_ _
    · rename_i more
      obtain rfl := same_value made
      exact ⟨by rw [← word_]; exact back_ _,.inr ⟨fun z => more (UScalar.eq_of_val_eq z),rfl⟩⟩
  obtain ⟨f,b⟩ := pair
  obtain ⟨f_,b_⟩ := both
  dsimp only at f_ b_
  obtain ⟨i18,a18,b18,v18⟩ := Straight.plusSize n 1#usize (by have := hashes.property; scalar_tac)
  simp only [a18,b18,bind_ok]
  refine Gives.step fun o1 got => ?_
  obtain rfl : hashes.val[i18.val]? = o1 := by simpa [core.slice.Slice.get] using got
  refine Gives.step fun last asked => ?_
  have last_ : last = true ↔ Ends s.buckets hashes.val n.val := by
    unfold Ends
    rw [v18] at asked
    cases after : hashes.val[n.val + 1]? with
    | none =>
      rw [show n.val + (1#usize : Std.Usize).val = n.val + 1 from rfl,after] at asked
      obtain rfl : true = last := by simpa [core.option.Option.is_none_or] using asked
      simp
    | some x =>
      rw [show n.val + (1#usize : Std.Usize).val = n.val + 1 from rfl,after] at asked
      obtain ⟨q,run,v⟩ := left_over x s.buckets some_
      have : last = (UScalar.cast .Usize q != (UScalar.cast .Usize i16 : Std.Usize)) := by
        simp only [core.option.Option.is_none_or,hash.Shape.build.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U32Bool.call_once,
          Shared0U32.Insts.CoreOpsArithRemU32U32.rem] at asked
        change (x % s.buckets >>= _) = _ at asked
        rw [Straight.pass run] at asked
        simp only [lift,bind_ok] at asked
        exact (same_value asked).symm
      rw [this,bne_iff_ne,ne_eq,UScalar.eq_equiv,to_size,to_size,v,v16]
      simp [here]
  refine Gives.step fun chain' push => Gives.ret ⟨f,b,chain',rfl,?_⟩
  have chain_ := PartialLoop.pushed _ push
  have n_' : (before.map (·.2)).length = n.val := by rw [List.length_map,n_]
  have shifted : i11.val = h.val / 2^s.shift.val % 64 := by
    rw [v11]
    change (h.bv >>> s.shift.val).toNat % 64 = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have or_ (i : Nat) : (old ||| (i9 ||| i12)).val.testBit i = (old.val.testBit i || (i9.val.testBit i || i12.val.testBit i)) := by
    rw [UScalar.val_or,UScalar.val_or,Nat.testBit_or,Nat.testBit_or]
  have there : filter.val[h.val / 64 % s.filter_words.val]? = some old := by rw [← word_]; exact there
  have inside := (List.getElem?_eq_some_iff.mp there).1
  have bucket_in : h.val % s.buckets.val < buckets.val.length := by
    rw [was.count]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero some_)
  have start_ : buckets.val[h.val % s.buckets.val]? = some start := by rw [← bucket_]; exact start_
  rw [List.map_append,List.map_cons,List.map_nil]
  refine ⟨by rw [f_,List.length_set]; exact was.words,?_,?_,?_,?_⟩
  · intro h' mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨w,at_,one,two⟩ := was.bits h' mem
      by_cases same : h.val / 64 % s.filter_words.val = h'.val / 64 % s.filter_words.val
      · rw [← same,there] at at_
        obtain rfl : old = w := by simpa using at_
        refine ⟨old ||| (i9 ||| i12),by rw [f_,← same]; simp [inside],?_,?_⟩ <;> rw [or_] <;> simp [one,two]
      · exact ⟨w,by rw [f_,List.getElem?_set_ne same]; exact at_,one,two⟩
    · obtain rfl : h' = h := by simpa using mem
      refine ⟨old ||| (i9 ||| i12),by rw [f_]; simp [inside],?_,?_⟩ <;> rw [or_] <;> simp [v9,v12,v8,shifted]
  · rcases b_ with ⟨_,x,_,b_⟩ | ⟨_,b_⟩
    · rw [b_,List.length_set]; exact was.count
    · rw [b_]; exact was.count
  · intro j x at_
    rcases b_ with ⟨zero,y,y_,b_⟩ | ⟨some',b_⟩
    · by_cases same : h.val % s.buckets.val = j
      · subst same
        rw [b_] at at_
        obtain rfl : y = x := by simpa [bucket_in] using at_
        refine .inr ⟨n.val,h,y_,by rw [← n_']; simp,rfl,fun k lt' h' at' => ?_⟩
        rw [List.getElem?_append_left (by omega)] at at'
        rcases was.starts _ _ start_ with ⟨_,none_⟩ | ⟨m,_,v,_⟩
        · exact none_ h' (List.mem_of_getElem? at')
        · omega
      · rw [b_,List.getElem?_set_ne same] at at_
        rcases was.starts _ _ at_ with ⟨z,none_⟩ | ⟨m,h',v,at',is,least⟩
        · refine .inl ⟨z,fun h' mem => ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · exact none_ h' mem
          · obtain rfl : h' = h := by simpa using mem
            exact same
        · have lt' := (List.getElem?_eq_some_iff.mp at').1
          refine .inr ⟨m,h',v,by rw [List.getElem?_append_left lt']; exact at',is,fun k lk h'' at'' => ?_⟩
          rw [List.getElem?_append_left (by omega)] at at''
          exact least k lk h'' at''
    · rw [b_] at at_
      rcases was.starts _ _ at_ with ⟨z,none_⟩ | ⟨m,h',v,at',is,least⟩
      · refine .inl ⟨z,fun h' mem => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact none_ h' mem
        · obtain rfl : h' = h := by simpa using mem
          intro same
          rw [same,at_] at start_
          obtain rfl : x = start := by simpa using start_
          exact some' z
      · have lt' := (List.getElem?_eq_some_iff.mp at').1
        refine .inr ⟨m,h',v,by rw [List.getElem?_append_left lt']; exact at',is,fun k lk h'' at'' => ?_⟩
        rw [List.getElem?_append_left (by omega)] at at''
        exact least k lk h'' at''
  · have chain_ : chain'.val = chain.val ++ [(h &&& ~~~1#u32) ||| core.convert.num.FromU32Bool.from last] := chain_
    refine ⟨by rw [chain_,List.length_append,List.length_append,was.chains.1]; rfl,fun j h' at_ => ?_⟩
    by_cases old_ : j < (before.map (·.2)).length
    · rw [List.getElem?_append_left old_] at at_
      obtain ⟨x,at',v⟩ := was.chains.2 j h' at_
      exact ⟨x,by rw [chain_,List.getElem?_append_left (by rw [was.chains.1]; exact old_)]; exact at',v⟩
    · have : j = n.val := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp only [List.length_append,List.length_cons,List.length_nil] at this
        omega
      subst this
      obtain rfl : h = h' := by rw [← n_'] at at_; simpa using at_
      refine ⟨(h &&& ~~~1#u32) ||| core.convert.num.FromU32Bool.from last,
        by rw [chain_,show n.val = chain.val.length by rw [was.chains.1,n_'],List.getElem?_concat_length],?_,?_⟩
      · rw [link]; cases last <;> simp; omega
      · rw [link,← last_]; cases last <;> simp

private theorem wrote (ws : List Std.U32) (table : alloc.vec.Vec Std.U8) :
    Gives (hash.Shape.build_loop1 (⟨ws⟩ : core.array.iter.IntoIter Std.U32 4#usize) table) fun out =>
      out.val = table.val ++ words ws := by
  unfold hash.Shape.build_loop1
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofArray 4#usize ws)
    (fun i (now : alloc.vec.Vec Std.U8) => (i,now)) (fun before now => now.val = table.val ++ words before) ?_ ?_
    (by simp [words])
  · intro i j w now before next _ here
    have next : core.array.iter.IntoIter.next i = ok (some w,j) := next
    unfold hash.Shape.build_loop1.body
    simp only [next,bind_ok,uncurry,lift]
    refine Gives.step fun out ran => Gives.ret ⟨out,rfl,?_⟩
    have : out.val = now.val ++ (core.num.U32.to_le_bytes w).val := by
      by_cases room : now.val.length + (Array.to_slice (core.num.U32.to_le_bytes w)).val.length ≤ Std.Usize.max
      · obtain ⟨u,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 now
          (Array.to_slice (core.num.U32.to_le_bytes w)) (fun _ _ => rfl) room)
        rw [ran] at run
        obtain rfl := same_value run
        simpa using is
      · unfold alloc.vec.Vec.extend_from_slice at ran
        split at ran
        · rename_i h; exact absurd h room
        · simp at ran
    rw [this,here]; simp [words]
  · intro i j now next here
    have next : core.array.iter.IntoIter.next i = ok (none,j) := next
    unfold hash.Shape.build_loop1.body
    simp only [next,bind_ok,uncurry]
    exact Gives.ret here

/-- The table's bytes: the shape, the filter, the buckets and the chains, which say what `Parts` says. -/
theorem built (s : hash.Shape) (hashes : Slice Std.U32) (pow : ∃ k, s.filter_words.val = 2^k) (some_ : s.buckets.val ≠ 0)
    (first : s.first.val ≠ 0) (small : s.first.val + hashes.val.length ≤ 2^32) (shift : s.shift.val < 32) :
    Gives (hash.Shape.build s hashes) fun table => ∃ filter buckets chain,
      table.val = words [s.buckets,s.first,s.filter_words,s.shift] ++ longs filter ++ words (buckets ++ chain) ∧
      Parts s hashes.val hashes.val filter buckets chain := by
  obtain ⟨xs,yields,are,places⟩ := numbered_at hashes
  unfold hash.Shape.build
  refine Gives.step fun i cast => ?_
  obtain rfl := same_value cast
  refine Gives.step fun filter made => ?_
  have made := filled core.clone.CloneU64 _ _ (fun _ => rfl) filter made
  refine Gives.step fun i cast => ?_
  obtain rfl := same_value cast
  refine Gives.step fun buckets made' => ?_
  have made' := filled core.clone.CloneU32 _ _ (fun _ => rfl) buckets made'
  refine Gives.step fun it start => Gives.step fun it' start' => ?_
  obtain rfl : (⟨hashes,0⟩ : core.slice.iter.Iter Std.U32) = it := by simpa [core.slice.Slice.iter] using start
  obtain rfl : (⟨⟨hashes,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32)) = it' := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] using start'
  refine Gives.step fun ⟨filter1,buckets1,chain1⟩ ran => ?_
  have parts : Parts s hashes.val hashes.val filter1.val buckets1.val chain1.val := by
    have := ordered yields (body := fun (i,f,b,c) => hash.Shape.build_loop0.body s.buckets s.first s.filter_words s.shift
        hashes i f b c) (fun i (now : alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32) => (i,now))
      (fun before now => Parts s hashes.val (before.map (·.2)) now.1.val now.2.1.val now.2.2.val)
      (post := fun r => Parts s hashes.val hashes.val r.1.val r.2.1.val r.2.2.val) (by
        rintro i j ⟨n,h⟩ ⟨f,b,c⟩ before rest next whole here
        refine Gives.imp (linked (by rw [whole]; exact are) (places before (n,h) rest whole) pow some_ first small shift i j next
          f b c here) ?_
        rintro r ⟨f,b,c,rfl,there⟩
        exact ⟨(f,b,c),rfl,there⟩) (by
        rintro i j ⟨f,b,c⟩ next here
        have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) i =
          ok (none,j) := next
        unfold hash.Shape.build_loop0.body
        simp only [next,bind_ok,uncurry]
        exact Gives.ret (by rw [are] at here; exact here)) (a := (filter,buckets,alloc.vec.Vec.with_capacity Std.U32 hashes.len)) (by
        refine ⟨by rw [made]; simp [to_size],by simp,by rw [made']; simp [to_size],fun b x at_ => .inl ⟨?_,by simp⟩,by
          simp [alloc.vec.Vec.with_capacity]⟩
        rw [made',List.getElem?_replicate] at at_
        split at at_
        · obtain rfl : 0#u32 = x := by simpa using at_
          rfl
        · simp at at_)
    exact this _ ran
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => ?_
  refine Gives.step fun it start => ?_
  obtain rfl := same_value start
  refine Gives.step fun table1 ran => ?_
  have one := wrote _ _ table1 ran
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨filter1.deref,0⟩ : core.slice.iter.Iter Std.U64) = it := by simpa [core.slice.Slice.iter] using start
  refine Gives.step fun fm start => ?_
  obtain rfl := same_value start
  refine Gives.step fun table2 ran => ?_
  obtain ⟨yss,all_,yields⟩ := flatMap (it := core.iter.traits.iterator.IteratorSliceIter Std.U64)
    (into := core.iter.traits.collect.IntoIteratorArray Std.U8 8#usize)
    (fn := hash.Shape.build.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U64ArrayU88)
    (fun w ys => ys = (core.num.U64.to_le_bytes w).val) () (core.iter.traits.iterator.Iterator.Yields.ofSlice filter1.deref 0)
    fun w _ => ⟨core.num.U64.to_le_bytes w,_,_,by
      simp [hash.Shape.build.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U64ArrayU88.call_mut,lift],rfl,
      core.iter.traits.iterator.Iterator.Yields.ofArray 8#usize _,rfl⟩
  have two := extended_by (into := core.iter.traits.collect.IntoIterator.Blanket _) yields table1 rfl table2 ran
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨buckets1.deref,0⟩ : core.slice.iter.Iter Std.U32) = it := by simpa [core.slice.Slice.iter] using start
  refine Gives.step fun c start => ?_
  obtain rfl : (⟨some ⟨buckets1.deref,0⟩,⟨chain1.deref,0⟩⟩ : core.iter.adapters.chain.Chain (core.slice.iter.Iter Std.U32)
      (core.slice.iter.Iter Std.U32)) = c := by
    simpa [core.iter.traits.iterator.Iterator.chain.default,alloc.vec.IntoIteratorSharedVec.into_iter,
      core.slice.Slice.iter] using start
  refine Gives.step fun fm start => ?_
  obtain rfl := same_value start
  obtain ⟨yss',all',yields'⟩ := flatMap
    (into := core.iter.traits.collect.IntoIteratorArray Std.U8 4#usize)
    (fn := hash.Shape.build.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2U32ArrayU84)
    (fun w ys => ys = (core.num.U32.to_le_bytes w).val) () ((core.iter.traits.iterator.Iterator.Yields.ofSlice buckets1.deref 0).chain
      (core.iter.traits.iterator.Iterator.Yields.ofSlice chain1.deref 0))
    fun w _ => ⟨core.num.U32.to_le_bytes w,_,_,by
      simp [hash.Shape.build.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2U32ArrayU84.call_mut,lift],rfl,
      core.iter.traits.iterator.Iterator.Yields.ofArray 4#usize _,rfl⟩
  refine Gives.imp (extended_by (into := core.iter.traits.collect.IntoIterator.Blanket _) yields' table2 rfl) fun table is =>
    ⟨filter1.val,buckets1.val,chain1.val,?_,parts⟩
  have flat {α : Type} (g : α → List Std.U8) : ∀ (xs : List α) (yss : List (List Std.U8)),
      List.Forall₂ (fun w ys => ys = g w) xs yss → yss.flatten = xs.flatMap g := by
    intro xs yss h
    induction h with
    | nil => rfl
    | cons same _ ih => rw [List.flatten_cons,List.flatMap_cons,same,ih]
  rw [is,two,one,flat _ _ _ all_,flat _ _ _ all']
  simp [words,longs,alloc.vec.Vec.with_capacity,alloc.vec.Vec.deref]

/-- **The loader finds each export by its hash.** It starts at the symbol that the bucket of the hash names, and goes on until
a word with an odd hash. If the symbols are in the order of their buckets, it gets to each one: the walk starts at or before
it, no word before it on the way is odd, and it has the hash that the loader compares. The first symbol of another bucket is
never on the way, since the last word of the bucket is odd. -/
theorem finds {s : hash.Shape} {hashes : List Std.U32} {filter : List Std.U64} {buckets chain : List Std.U32}
    (parts : Parts s hashes hashes filter buckets chain) (some_ : s.buckets.val ≠ 0)
    (sorted : hashes.Pairwise fun a b => a.val % s.buckets.val ≤ b.val % s.buckets.val) {n : Nat} {h : Std.U32}
    (at_ : hashes[n]? = some h) : ∃ x m, buckets[h.val % s.buckets.val]? = some x ∧ x.val = s.first.val + m ∧ m ≤ n ∧
      (∀ k, m ≤ k → k < n → ∃ w, chain[k]? = some w ∧ w.val % 2 = 0) ∧
      (∃ w, chain[n]? = some w ∧ w.val / 2 = h.val / 2 ∧
        (w.val % 2 = 0 → ∃ next, hashes[n+1]? = some next ∧ next.val % s.buckets.val = h.val % s.buckets.val)) := by
  have inside : h.val % s.buckets.val < buckets.length := by rw [parts.count]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero some_)
  have order {i j : Nat} {a b : Std.U32} (lt : i < j) (ai : hashes[i]? = some a) (bj : hashes[j]? = some b) :
      a.val % s.buckets.val ≤ b.val % s.buckets.val := by
    obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp ai
    obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp bj
    exact List.pairwise_iff_getElem.mp sorted i j li lj lt
  have ends (k : Nat) (a : Std.U32) (ak : hashes[k]? = some a) : ∃ w, chain[k]? = some w ∧ w.val / 2 = a.val / 2 ∧
      (w.val % 2 = 0 → ∃ next, hashes[k+1]? = some next ∧ next.val % s.buckets.val = a.val % s.buckets.val) := by
    obtain ⟨w,wk,half,odd⟩ := parts.chains.2 k a ak
    refine ⟨w,wk,half,fun even => Classical.byContradiction fun none_ => ?_⟩
    have : w.val % 2 = 1 := odd.mpr fun next nk here hk => by
      rw [ak] at hk
      obtain rfl : a = here := by simpa using hk
      exact fun same => none_ ⟨next,nk,same⟩
    omega
  rcases parts.starts _ _ (List.getElem?_eq_getElem inside) with ⟨_,none_⟩ | ⟨m,h',v,mh,is,least⟩
  · exact absurd rfl (none_ h (List.mem_of_getElem? at_))
  · have le : m ≤ n := Nat.le_of_not_lt fun lt => least n lt h at_ rfl
    refine ⟨_,m,List.getElem?_eq_getElem inside,v,le,fun k mk kn => ?_,ends n h at_⟩
    have ln := (List.getElem?_eq_some_iff.mp at_).1
    have ak : hashes[k]? = some hashes[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨w,wk,_,odd⟩ := parts.chains.2 k _ ak
    refine ⟨w,wk,?_⟩
    rcases Nat.mod_two_eq_zero_or_one w.val with even | one
    · exact even
    · have next : hashes[k+1]? = some hashes[k+1] := List.getElem?_eq_getElem (by omega)
      refine absurd ?_ (odd.mp one _ next _ ak)
      have low : hashes[k].val % s.buckets.val = h.val % s.buckets.val := by
        have := order kn ak at_
        rcases Nat.lt_or_eq_of_le mk with lt | rfl
        · have := order lt mh ak; omega
        · rw [mh] at ak
          have : h' = hashes[m] := by simpa using ak
          rw [← this]; exact is
      have up : hashes[k+1].val % s.buckets.val ≤ h.val % s.buckets.val := by
        rcases Nat.lt_or_eq_of_le (show k+1 ≤ n from kn) with lt | same
        · exact order lt next at_
        · subst same; rw [at_] at next
          obtain rfl : h = hashes[k+1] := by simpa using next
          exact Nat.le_refl _
      have := order (Nat.lt_succ_self k) ak next
      omega

#print axioms built
#print axioms finds
end HashTable
