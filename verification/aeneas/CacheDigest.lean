import CacheWrites

/-! The digest of the output in the header: 40 bytes that are accepted only as they are written, so damage never turns
a digest into none. -/
open Aeneas Aeneas.Std Result
namespace CacheDigest
open CacheImage CacheFields CacheWrites bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
open bald_cache_output_identity (OutputDigest)
set_option linter.unusedSimpArgs false

def digestOf (g : OutputDigest) : Digest := ⟨g.build_id_at.map (·.val),g.bytes.val⟩

/-- Forty bytes store at most one digest, and a digest has one form. -/
theorem digest_form {a b : Bytes} {g : Option Digest} (la : a.length = 40) (lb : b.length = 40) (x : DigestAt a g) (y : DigestAt b g) : a = b := by
  cases g with
  | none => exact Eq.trans x (Eq.symm y)
  | some g =>
    obtain ⟨x0,x1,x2,x3,x4⟩ := x
    obtain ⟨y0,y1,y2,y3,y4⟩ := y
    have w : part a 8 8 = part b 8 8 := unsigned_inj (by rw [part_length _ _ _ (by omega),part_length _ _ _ (by omega)]) (Eq.trans x2 (Eq.symm y2))
    have join : ∀ c : Bytes, c.length = 40 → c = part c 0 1 ++ (part c 1 7 ++ (part c 8 8 ++ (part c 16 20 ++ part c 36 4))) := by
      intro c lc
      have := part_join c 16 20 4; have := part_join c 8 8 24; have := part_join c 1 7 32; have := part_join c 0 1 39; have := part_all c 40 lc
      simp_all only [Nat.reduceAdd]
    rw [join a la,join b lb,x0,x1,w,x3,x4,y0,y1,y3,y4]

private theorem bytes_equal (a b : Std.Array Std.U8 40#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  have all : ∀ x y : Bytes, x.length = y.length →
      List.allM (fun (p : Std.U8 × Std.U8) => do let c ← core.cmp.PartialEqU8.ne p.1 p.2; ok (!c)) (List.zip x y) = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil => intro y len; cases y <;> [rfl; cases len]
    | cons u x step =>
      intro y len
      rcases y with _ | ⟨v,y⟩
      · simp at len
      · simp only [List.zip_cons_cons,List.allM]
        by_cases e : u = v
        · have := step y (by simpa using len)
          simp [liftFun2] at this
          simp [liftFun2,e,this]
        · simp [liftFun2,e]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have len : a.length = b.length := by simp [Std.Array.length]
  rw [ite_eq_left len]
  simpa using all a.val b.val (by simp)

private theorem put_array (a : Std.Array Std.U8 40#usize) (s : Slice Std.U8) (h : s.val.length = 40) : (Std.Array.from_slice a s).val = s.val :=
  Std.Array.from_slice_val a s h

/-- **How a digest is stored.** -/
theorem digest_written (o : Option OutputDigest) : ∃ a, OutputDigest.encode o = ok a ∧ DigestAt a.val (o.map digestOf) := by
  cases o with
  | none =>
    refine ⟨Std.Array.repeat 40#usize 0#u8,rfl,?_⟩
    simp [DigestAt]
  | some g =>
    have len : (Std.Array.repeat 40#usize 0#u8).val.length = 40 := by simp
    have add : ∃ k, (1#u8 : Std.U8) + UScalar.cast_fromBool .U8 (core.option.Option.is_some g.build_id_at) = ok k ∧
        Std.U8.wrapping_add 1#u8 (UScalar.cast_fromBool .U8 (core.option.Option.is_some g.build_id_at)) = k ∧ k = if g.build_id_at.isSome then 2#u8 else 1#u8 := by
      cases g.build_id_at <;> exact ⟨_,rfl,UScalar.eq_of_val_eq (by rfl),UScalar.eq_of_val_eq (by rfl)⟩
    obtain ⟨k,add,wadd,kind⟩ := add
    have wadd : lift (Std.U8.wrapping_add 1#u8 (UScalar.cast_fromBool .U8 (core.option.Option.is_some g.build_id_at))) = ok k := congrArg ok wadd
    have first : ∃ a : Std.Array Std.U8 40#usize, Std.Array.update (Std.Array.repeat 40#usize 0#u8) 0#usize k = ok a ∧ a.val = put (List.replicate 40 0#u8) 0 [k] := by
      obtain ⟨a,run,is⟩ := Straight.result (Std.Array.update_spec (Std.Array.repeat 40#usize 0#u8) 0#usize k (by simp))
      exact ⟨a,run,by rw [is]; simp [put,List.setSlice!,List.replicate_succ]⟩
    obtain ⟨a1,first,v1⟩ := first
    have l1 : a1.val.length = 40 := by simp
    have s1 : (Std.Array.to_slice a1).val = a1.val := by simp
    obtain ⟨t2,second,v2⟩ := put64 (Std.Array.to_slice a1) 8#usize (core.option.Option.unwrap_or g.build_id_at 0#u64) (by rw [s1,l1]; decide)
    have l2 : t2.val.length = 40 := by rw [v2,put_length,s1,l1]
    obtain ⟨a2,same⟩ : ∃ a2, a2 = Std.Array.from_slice a1 t2 := ⟨_,rfl⟩
    have w2 : a2.val = t2.val := by rw [same]; exact put_array a1 t2 l2
    obtain ⟨t,back,cut,copy,v3⟩ := copied (Std.Array.to_slice a2) (Std.Array.to_slice g.bytes) 16#usize 36#usize (by simp) (by simp)
    have l3 : (back (Std.Array.to_slice g.bytes)).val.length = 40 := by rw [v3,put_length]; simp
    have third : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a2 ⟨16#usize,36#usize⟩ =
        ok (t,fun o => Std.Array.from_slice a2 (back o)) := by
      unfold core.array.Array.index_mut
      simp only [core.ops.index.IndexMutSlice,cut,bind_ok,bind_tc_ok,uncurry]
    refine ⟨Std.Array.from_slice a2 (back (Std.Array.to_slice g.bytes)),?_,?_⟩
    · unfold OutputDigest.encode
      follow [↓known add,↓known wadd,↓known first,↓known second,Std.Array.to_slice_mut,← same,↓known third,↓known copy]
    · have lg : g.bytes.val.length = 20 := by simp
      have big : (put (put (List.replicate 40 0#u8) 0 [k]) 8 (le64 (core.option.Option.unwrap_or g.build_id_at 0#u64))).length = 40 := by simp [put_length]
      have val : (Std.Array.from_slice a2 (back (Std.Array.to_slice g.bytes))).val =
          put (put (put (List.replicate 40 0#u8) 0 [k]) 8 (le64 (core.option.Option.unwrap_or g.build_id_at 0#u64))) 16 g.bytes.val := by
        rw [put_array a2 _ l3,v3]
        simp only [Std.Array.val_to_slice,w2,v2,v1,UScalar.ofNatCore_val_eq]
      rw [val]
      have zeros : ∀ a n, a + n ≤ 40 → part (List.replicate 40 0#u8) a n = List.replicate n 0#u8 := fun a n h => by
        simp only [part,Stub.field,List.drop_replicate,List.take_replicate]; congr 1; omega
      have lp : ∀ v, (le64 v).length = 8 := le64_length
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [part_other _ _ _ _ _ (by rw [big,lg]; decide) (by omega),part_other _ _ _ _ _ (by rw [put_length,lp]; simp) (by rw [lp]; omega)]
        have := part_self (List.replicate 40 0#u8) 0 [k] (by simp)
        simp only [List.length_singleton] at this
        rw [this,kind]; cases h : g.build_id_at <;> simp [digestOf,h]
      · rw [part_other _ _ _ _ _ (by rw [big,lg]; decide) (by omega),part_other _ _ _ _ _ (by rw [put_length,lp]; simp) (by rw [lp]; omega),
          part_other _ _ _ _ _ (by simp) (by simp),zeros _ _ (by omega)]
      · rw [num,part_other _ _ _ _ _ (by rw [big,lg]; decide) (by omega),← num,num_self64 _ _ _ (by rw [put_length]; simp)]
        cases h : g.build_id_at <;> simp [digestOf,h,core.option.Option.unwrap_or]
      · have := part_self (put (put (List.replicate 40 0#u8) 0 [k]) 8 (le64 (core.option.Option.unwrap_or g.build_id_at 0#u64))) 16 g.bytes.val (by rw [big,lg]; decide)
        rw [lg] at this; exact this
      · rw [part_other _ _ _ _ _ (by rw [big,lg]; decide) (by omega),part_other _ _ _ _ _ (by rw [put_length,lp]; simp) (by rw [lp]; omega),
          part_other _ _ _ _ _ (by simp) (by simp),zeros _ _ (by omega)]

/-- **A digest is read only in the form in which it is written.** -/
theorem digest_read (a : Std.Array Std.U8 40#usize) : ∃ o, OutputDigest.decode a = ok o ∧
    ((∃ g, o = some g ∧ DigestAt a.val (g.map digestOf)) ∨ o = none ∧ ∀ g, ¬ DigestAt a.val g) := by
  have la : a.val.length = 40 := by simp
  have ls : (Std.Array.to_slice a).val = a.val := by simp
  obtain ⟨m,cut,mv⟩ := Stub.middle (Std.Array.to_slice a) 16#usize 36#usize (by decide) (by rw [ls,la]; decide)
  rw [ls] at mv
  have cut : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a ⟨16#usize,36#usize⟩ = ok m := by
    unfold core.array.Array.index
    simp only [core.ops.index.IndexSlice,core.slice.index.Slice.index,cut]
  have mp : m.val = part a.val 16 20 := mv
  obtain ⟨bytes,copy,bv⟩ := Stub.array (n := 20#usize) m (by rw [mp]; exact part_length _ _ _ (by omega))
  obtain ⟨k,kind,kv⟩ := Stub.at_byte a 0#usize (by decide)
  have kv : part a.val 0 1 = [k] := kv
  have lz : (Std.Array.to_slice a).val.length = 40 := by rw [ls]; exact la
  have at_ := w64_val (Std.Array.to_slice a) 8
  rw [ls] at at_
  have accept : ∀ od : Option OutputDigest, ∀ b : Std.Array Std.U8 40#usize, DigestAt b.val (od.map digestOf) → (∀ g, DigestAt a.val g → g = od.map digestOf) →
      ((∃ g, (if b.val = a.val then some od else none) = some g ∧ DigestAt a.val (g.map digestOf)) ∨ (if b.val = a.val then some od else none) = none ∧ ∀ g, ¬ DigestAt a.val g) := by
    intro od b wrote lone
    by_cases same : b.val = a.val
    · rw [ite_eq_left same]; exact .inl ⟨od,rfl,same ▸ wrote⟩
    · rw [ite_eq_right same]
      refine .inr ⟨rfl,fun g h => same ?_⟩
      have := lone g h; subst this
      exact digest_form (by simp) la wrote h
  have given : ∀ g, DigestAt a.val (some g) → g.bytes = bytes.val := fun g h => by rw [bv,mp]; exact h.2.2.2.1.symm
  have none_kind : DigestAt a.val none → k = 0#u8 := fun h => by
    have h : a.val = List.replicate 40 0#u8 := h
    have one : [k] = List.replicate 1 0#u8 := by
      rw [← kv,h]; simp only [part,Stub.field,List.drop_replicate,List.take_replicate]; congr 1
    simpa using one
  have some_kind : ∀ g, DigestAt a.val (some g) → k = if g.zeroed.isSome then 2#u8 else 1#u8 := fun g h => by
    have : [k] = [if g.zeroed.isSome then 2#u8 else 1#u8] := kv.symm.trans h.1
    simpa using this
  have test : ∀ (c : Prop) [Decidable c] (x : Option OutputDigest), core.bool.Bool.then_some (decide c) x = ok (if c then some x else none) := by
    intro c _ x; by_cases h : c <;> simp [core.bool.Bool.then_some,h]
  have made : ∀ od : Option OutputDigest, (∀ g, DigestAt a.val g → g = od.map digestOf) → ∃ o,
      (do let b ← OutputDigest.encode od
          let c ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 b a
          core.bool.Bool.then_some c od) = ok o ∧ ((∃ g, o = some g ∧ DigestAt a.val (g.map digestOf)) ∨ o = none ∧ ∀ g, ¬ DigestAt a.val g) := by
    intro od lone
    obtain ⟨b,enc,wrote⟩ := digest_written od
    exact ⟨_,by follow [↓known enc,↓known (bytes_equal b a),test],accept od b wrote lone⟩
  unfold OutputDigest.decode
  follow [↓step64 lz,↓known cut,↓known copy,↓known kind,OutputDigest.new]
  split
  · refine made none fun g h => ?_
    cases g with
    | none => rfl
    | some g => have := some_kind g h; split_ifs at this <;> exact absurd this (by decide)
  · refine made (some ⟨none,bytes⟩) fun g h => ?_
    cases g with
    | none => exact absurd (none_kind h) (by decide)
    | some g =>
      have kind := some_kind g h
      have same := given g h
      obtain ⟨z,y⟩ := g
      cases z with
      | none => simp only [Option.map_some,digestOf,Option.map_none]; rw [← same]
      | some z => exact absurd kind (by simp only [Option.isSome_some,ite_true]; decide)
  · refine made (some ⟨some (w64 (Std.Array.to_slice a) 8),bytes⟩) fun g h => ?_
    cases g with
    | none => exact absurd (none_kind h) (by decide)
    | some g =>
      have kind := some_kind g h
      have same := given g h
      have at' : num a.val 8 8 = g.zeroed.getD 0 := h.2.2.1
      obtain ⟨z,y⟩ := g
      cases z with
      | none => exact absurd kind (by simp only [Option.isSome_none,Bool.false_eq_true,ite_false]; decide)
      | some z =>
        simp only [Option.map_some,digestOf]
        rw [at_,at',← same]; rfl
  · refine ⟨none,rfl,.inr ⟨rfl,fun g h => ?_⟩⟩
    cases g with
    | none => exact absurd (none_kind h) (by assumption)
    | some g => have := some_kind g h; split_ifs at this <;> contradiction

#print axioms digest_written
#print axioms digest_read
end CacheDigest
