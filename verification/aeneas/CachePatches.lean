import CacheHeadEncode

/-! The fields of a header that a relink changes in place. -/
open Aeneas Aeneas.Std Result
namespace CachePatches
open CacheImage CacheClaims CacheFields CacheWrites CacheDigest CacheKeys CacheHead bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false

/-- Written into a file `d` with the header `h`, the patch makes the header `k` of it. What the checksum of the header
covers, and the checksum itself, stay. -/
def Changes {N : Std.Usize} (d : Bytes) (h k : Header) (p : CacheHeaderPatch N) : Prop :=
  Holds d h → 8456 ≤ d.length →
    let e := put d p.offset.val p.bytes.val
    Holds e k ∧ fixed e = fixed d ∧ num e 60 4 = num d 60 4 ∧ e.length = d.length

private theorem apart (d x : Bytes) (a n : Nat) (len : x.length = n) (room : a + n ≤ d.length) :
    (∀ k m, k + m ≤ a ∨ a + n ≤ k → part (put d a x) k m = part d k m) ∧
    (∀ k m, k + m ≤ a ∨ a + n ≤ k → num (put d a x) k m = num d k m) ∧
    (∀ k, k + 1 ≤ a ∨ a + n ≤ k → flag (put d a x) k = flag d k) := by
  have parts : ∀ k m, k + m ≤ a ∨ a + n ≤ k → part (put d a x) k m = part d k m :=
    fun k m h => part_other d a x k m (by omega) (by omega)
  have nums : ∀ k m, k + m ≤ a ∨ a + n ≤ k → num (put d a x) k m = num d k m := fun k m h => by rw [num,parts k m h,num]
  exact ⟨parts,nums,fun k h => by unfold flag; rw [nums k 1 h]⟩

/-- A link stores the hash of its command, or withdraws it with a zero. -/
theorem strict_exact (d : Bytes) (h : Header) (v : Std.U64) :
    ∃ p, CacheHeader.args_hash_patch v = ok p ∧ Changes d h { h with strict := v.val } p := by
  refine ⟨_,by simp only [CacheHeader.args_hash_patch,CacheHeaderPatch.new,lift,bind_ok,bind_tc_ok]; rfl,fun holds long => ?_⟩
  obtain ⟨parts,nums,flags⟩ := apart d (le64 v) 32 8 (le64_length v) (by omega)
  have self := num_self64 d 32 v (by omega)
  change Holds (put d 32 (le64 v)) _ ∧ fixed (put d 32 (le64 v)) = _ ∧ num (put d 32 (le64 v)) 60 4 = _ ∧ (put d 32 (le64 v)).length = _
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩ := holds
  simp only [List.range,List.range.loop,List.map] at a9
  refine ⟨?_,?_,nums _ _ (by decide),put_length _ _ _⟩
  · constructor <;> simp (disch := decide) only [List.range,List.range.loop,List.map,parts,nums,flags,self] <;> assumption
  · simp (disch := decide) only [fixed,headerLength,keysLength,parts]

/-- The same for the hash that ignores the names of files. -/
theorem rename_exact (d : Bytes) (h : Header) (v : Std.U64) :
    ∃ p, CacheHeader.rename_args_hash_patch v = ok p ∧ Changes d h { h with rename := v.val } p := by
  refine ⟨_,by simp only [CacheHeader.rename_args_hash_patch,CacheHeaderPatch.new,lift,bind_ok,bind_tc_ok]; rfl,fun holds long => ?_⟩
  obtain ⟨parts,nums,flags⟩ := apart d (le64 v) 112 8 (le64_length v) (by omega)
  have self := num_self64 d 112 v (by omega)
  change Holds (put d 112 (le64 v)) _ ∧ fixed (put d 112 (le64 v)) = _ ∧ num (put d 112 (le64 v)) 60 4 = _ ∧ (put d 112 (le64 v)).length = _
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩ := holds
  simp only [List.range,List.range.loop,List.map] at a9
  refine ⟨?_,?_,nums _ _ (by decide),put_length _ _ _⟩
  · constructor <;> simp (disch := decide) only [List.range,List.range.loop,List.map,parts,nums,flags,self] <;> assumption
  · simp (disch := decide) only [fixed,headerLength,keysLength,parts]

/-- A new output: its size, times, file and digest. -/
theorem identity_exact (d : Bytes) (h : Header) (o : bald_cache_output_identity.CacheOutputIdentity) :
    ∃ p, CacheHeader.output_identity_patch o = ok p ∧ Changes d h { h with
      output := [o.size.val,o.mtime_ns.val,o.ctime_ns.val,o.inode.val,o.device.val], digest := o.digest.map digestOf } p := by
  obtain ⟨b,run,fields,digest⟩ := output_exact o
  refine ⟨_,by simp only [CacheHeader.output_identity_patch,run,CacheHeaderPatch.new,lift,bind_ok,bind_tc_ok]; rfl,fun holds long => ?_⟩
  have len : b.val.length = 80 := by simp
  obtain ⟨parts,nums,flags⟩ := apart d b.val 120 80 len (by omega)
  have inner : ∀ a n, a + n ≤ 80 → part (put d 120 b.val) (120 + a) n = part b.val a n := fun a n fits => by
    rw [part_inner d 120 b.val (120 + a) n (by omega) (by omega) (by omega),Nat.add_sub_cancel_left]
  change Holds (put d 120 b.val) _ ∧ fixed (put d 120 b.val) = _ ∧ num (put d 120 b.val) 60 4 = _ ∧ (put d 120 b.val).length = _
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩ := holds
  have numbers : (List.range 5).map (fun k => num (put d 120 b.val) (120 + 8 * k) 8) = (List.range 5).map (fun k => num b.val (8 * k) 8) := by
    apply List.map_congr_left
    intro k lt
    have := List.mem_range.mp lt
    rw [num,inner _ _ (by omega),num]
  refine ⟨?_,?_,nums _ _ (by decide),put_length _ _ _⟩
  · constructor
    case output => exact numbers.trans fields
    case digest => rw [inner 40 40 (by decide)]; exact digest
    all_goals
      simp (disch := decide) only [parts,nums,flags]
      assumption
  · simp (disch := decide) only [fixed,headerLength,keysLength,parts]

/-- A link that writes nothing moves only the times of its output. -/
theorem times_exact (d : Bytes) (h : Header) (modified changed : Std.U64) :
    ∃ p, CacheHeader.output_times_patch modified changed = ok p ∧
      Changes d h { h with output := (h.output.set 1 modified.val).set 2 changed.val } p := by
  obtain ⟨p,run,at_,is⟩ : ∃ p, CacheHeader.output_times_patch modified changed = ok p ∧ p.offset.val = 128 ∧ p.bytes.val = le64 modified ++ le64 changed := by
    obtain ⟨⟨t,back⟩,cut,_,tl,set⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨8#usize⟩ (Std.Array.repeat 16#usize 0#u8).to_slice (by simp))
    obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t (core.num.U64.to_le_bytes modified).to_slice (by rw [tl]; simp))
    subst same
    have v1 : (back (core.num.U64.to_le_bytes modified).to_slice).val = put (List.replicate 16 0#u8) 0 (le64 modified) := by rw [set]; simp [put,le64]
    have l1 : (back (core.num.U64.to_le_bytes modified).to_slice).val.length = 16 := by rw [v1,put_length]; simp
    have cut : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Std.Array.repeat 16#usize 0#u8) ⟨8#usize⟩ =
        ok (t,fun x => Std.Array.from_slice (Std.Array.repeat 16#usize 0#u8) (back x)) := by
      unfold core.array.Array.index_mut
      simp only [core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,cut,bind_ok,bind_tc_ok]
    obtain ⟨y,yd⟩ : ∃ y, y = Std.Array.from_slice (Std.Array.repeat 16#usize 0#u8) (back (core.num.U64.to_le_bytes modified).to_slice) := ⟨_,rfl⟩
    have yv : y.val = put (List.replicate 16 0#u8) 0 (le64 modified) := by rw [yd,Std.Array.from_slice_val _ _ l1,v1]
    obtain ⟨⟨u,rest⟩,cut2,_,ul,set2⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨8#usize⟩ y.to_slice (by simp))
    obtain ⟨c,copy2,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 u (core.num.U64.to_le_bytes changed).to_slice (by rw [ul]; simp))
    subst same
    have v2 : (rest (core.num.U64.to_le_bytes changed).to_slice).val = put y.val 8 (le64 changed) := by rw [set2]; simp [put,le64]
    have l2 : (rest (core.num.U64.to_le_bytes changed).to_slice).val.length = 16 := by rw [v2,put_length]; simp
    have cut2 : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) y ⟨8#usize⟩ =
        ok (u,fun x => Std.Array.from_slice y (rest x)) := by
      unfold core.array.Array.index_mut
      simp only [core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,cut2,bind_ok,bind_tc_ok]
    refine ⟨⟨128#usize,Std.Array.from_slice y (rest (core.num.U64.to_le_bytes changed).to_slice)⟩,?_,rfl,?_⟩
    · unfold CacheHeader.output_times_patch
      follow [↓known cut,↓known copy,← yd,↓known cut2,↓known copy2,CacheHeaderPatch.new]
    · change (Std.Array.from_slice y _).val = _
      rw [Std.Array.from_slice_val _ _ l2,v2,yv]
      have a := le64_length modified
      have b := le64_length changed
      apply List.ext_getElem?
      intro i
      rw [put_get _ _ _ (by rw [put_length,b]; simp),put_get _ _ _ (by rw [a]; simp),a,b,List.getElem?_append,a]
      by_cases low : i < 8
      · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left low,Nat.sub_zero]
      · by_cases high : i < 16
        · rw [ite_eq_left (by omega),ite_eq_right low]
        · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right low,List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by omega)]
  refine ⟨p,run,fun holds long => ?_⟩
  have len : p.bytes.val.length = 16 := by rw [is]; simp [le64_length]
  obtain ⟨parts,nums,flags⟩ := apart d p.bytes.val 128 16 len (by omega)
  have one : num (put d 128 p.bytes.val) 128 8 = modified.val := by
    rw [num,part_inner d 128 p.bytes.val 128 8 (by omega) (by omega) (by omega),is]
    rw [show part (le64 modified ++ le64 changed) (128 - 128) 8 = le64 modified by
      simp only [part,Stub.field,Nat.sub_self,List.drop_zero]; exact List.take_left' (le64_length _),le64_value]
  have two : num (put d 128 p.bytes.val) 136 8 = changed.val := by
    rw [num,part_inner d 128 p.bytes.val 136 8 (by omega) (by omega) (by omega),is]
    rw [show part (le64 modified ++ le64 changed) (136 - 128) 8 = le64 changed by
      simp only [part,Stub.field]; rw [List.drop_left' (le64_length _)]; exact List.take_of_length_le (by rw [le64_length]),le64_value]
  rw [at_]
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩ := holds
  simp only [List.range,List.range.loop,List.map] at a9
  refine ⟨?_,?_,nums _ _ (by decide),put_length _ _ _⟩
  · constructor
    case output =>
      rw [← a9]
      simp (disch := decide) only [List.range,List.range.loop,List.map,nums,one,two,List.set]
    all_goals
      simp (disch := decide) only [parts,nums,flags]
      assumption
  · simp (disch := decide) only [fixed,headerLength,keysLength,parts]

#print axioms strict_exact
#print axioms rename_exact
#print axioms identity_exact
#print axioms times_exact
end CachePatches
