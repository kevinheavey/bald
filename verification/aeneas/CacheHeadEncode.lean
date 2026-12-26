import CacheKeys
import CacheEncode

/-! The header of a cache as the shipped code writes it. -/
open Aeneas Aeneas.Std Result
namespace CacheHeadEncode
open CacheImage CacheClaims CacheFields CacheWrites CacheChecks CacheDigest CacheHead CacheKeys bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem field (d e x : Bytes) (a n : Nat) (is : e = put d a x) (len : x.length = n) (room : a + n ≤ d.length) :
    (∀ k m, k + m ≤ a ∨ a + n ≤ k → part e k m = part d k m) ∧ part e a n = x := by
  subst is len
  exact ⟨fun k m h => part_other d a x k m room h,part_self d a x room⟩

/-- **What `encode_prefix` stores**: a header that is good, and that holds the values it was given. The checksum of the
notes and everything after the keys keep their bytes. -/
theorem header_written {hash : Checksum} (is : Checks σ hash) {exe : Std.U64} (self : bald_running_build_id.exe_identity (σ := σ) = ok exe) {symbol : Std.Usize}
    (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol) (small : symbol.val ≤ Std.U32.max)
    (h : CacheHeader) (words : bald_input_name.NameHashKeys) (d : Slice Std.U8) (len : Std.Usize) (long : 8456 ≤ d.val.length) :
    ∃ e, CacheHeader.encode_prefix (σ := σ) h words d len = ok e ∧ Holds e.val (headOf h) ∧ (headerCheck hash e.val).toNat = num e.val 60 4 ∧
      (exe.val ≠ 0 → Ours exe.val symbol.val e.val len.val) ∧ keys e.val = words.val.flatMap le64 ∧ e.val.length = d.val.length ∧
      part e.val 40 4 = part d.val 40 4 ∧ ∀ a n, 8456 ≤ a → part e.val a n = part d.val a n := by
  have entries := entries_offset
  simp only [global_simps] at entries
  have ge : Slice.len d ≥ 8456#usize := by change 8456 ≤ (Slice.len d).val; simpa using long
  have assert_ : massert (Slice.len d ≥ 8456#usize) = ok () := Straight.holds _ ge
  -- The magic number.
  obtain ⟨⟨t1,back1⟩,cut1,_,tl1,set1⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨8#usize⟩ d (Nat.le_trans (by decide) long))
  have cut1 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨8#usize⟩ = ok (t1,back1) := cut1
  obtain ⟨m,md⟩ : ∃ m, m = Array.make 8#usize [66#u8,65#u8,76#u8,68#u8,72#u8,67#u8,71#u8,0#u8] := ⟨_,rfl⟩
  have mv : m.val = magic := by rw [md]; simp [Array.make,magic]
  obtain ⟨c,copy1,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t1 m.to_slice (by rw [tl1]; simp))
  subst same
  obtain ⟨d1,def1⟩ : ∃ x, x = back1 m.to_slice := ⟨_,rfl⟩
  have e1 : d1.val = put d.val 0 m.val := by rw [def1,set1]; simp [put]
  have l1 : d1.val.length = d.val.length := by rw [e1,put_length]
  -- The other fields.
  obtain ⟨rev,rrun,low,high⟩ := _root_.bald_input_cache_check.revision_written h.elf_state
  have rrun : _root_.bald_input_cache_writer.bald_input_cache_check.revision_bytes h.elf_state = ok rev := rrun
  obtain ⟨churn,crun,cv⟩ := churn_written h.strict_churn
  obtain ⟨out,orun,ov,og⟩ := output_exact h.output
  obtain ⟨e60,add60,wadd60,v60⟩ := Straight.plusSize 44#usize 16#usize (by scalar_tac)
  obtain rfl : e60 = 60#usize := UScalar.eq_of_val_eq (by rw [v60]; rfl)
  have wadd60 : lift (Std.Usize.wrapping_add 44#usize 16#usize) = ok 60#usize := congrArg ok wadd60
  have width : lift (UScalar.cast .U32 152#usize) = ok 152#u32 := congrArg ok (UScalar.eq_of_val_eq (by simp))
  obtain ⟨t2,back2,cut2,copy2,e2⟩ := copied d1 (Std.Array.to_slice rev) 216#usize 248#usize (by simp) (by rw [l1]; exact Nat.le_trans (by decide) long)
  obtain ⟨d2,def2⟩ : ∃ x, x = back2 (Std.Array.to_slice rev) := ⟨_,rfl⟩
  rw [← def2,Std.Array.val_to_slice] at e2
  have l2 : d2.val.length = d.val.length := by rw [e2,put_length,l1]
  obtain ⟨t3,back3,cut3,copy3,e3⟩ := copied d2 (Std.Array.to_slice h.code_root) 200#usize 216#usize (by simp) (by rw [l2]; exact Nat.le_trans (by decide) long)
  obtain ⟨d3,def3⟩ : ∃ x, x = back3 (Std.Array.to_slice h.code_root) := ⟨_,rfl⟩
  rw [← def3,Std.Array.val_to_slice] at e3
  have l3 : d3.val.length = d.val.length := by rw [e3,put_length,l2]
  obtain ⟨t4,back4,cut4,copy4,e4⟩ := copied d3 (Std.Array.to_slice h.generation) 44#usize 60#usize (by simp) (by rw [l3]; exact Nat.le_trans (by decide) long)
  obtain ⟨d4,def4⟩ : ∃ x, x = back4 (Std.Array.to_slice h.generation) := ⟨_,rfl⟩
  rw [← def4,Std.Array.val_to_slice] at e4
  have l4 : d4.val.length = d.val.length := by rw [e4,put_length,l3]
  obtain ⟨d5,s5,e5⟩ := put32 d4 8#usize 152#u32 (by rw [l4]; exact Nat.le_trans (by decide) long)
  have l5 : d5.val.length = d.val.length := by rw [e5,put_length,l4]
  obtain ⟨d6,s6,e6⟩ := put32 d5 12#usize (UScalar.cast .U32 symbol) (by rw [l5]; exact Nat.le_trans (by decide) long)
  have l6 : d6.val.length = d.val.length := by rw [e6,put_length,l5]
  obtain ⟨d7,s7,e7⟩ := put64 d6 16#usize (UScalar.cast .U64 h.entry_count) (by rw [l6]; exact Nat.le_trans (by decide) long)
  have l7 : d7.val.length = d.val.length := by rw [e7,put_length,l6]
  obtain ⟨d8,s8,e8⟩ := put64 d7 24#usize (UScalar.cast .U64 len) (by rw [l7]; exact Nat.le_trans (by decide) long)
  have l8 : d8.val.length = d.val.length := by rw [e8,put_length,l7]
  obtain ⟨d9,s9,e9⟩ := put64 d8 32#usize h.args_hash (by rw [l8]; exact Nat.le_trans (by decide) long)
  have l9 : d9.val.length = d.val.length := by rw [e9,put_length,l8]
  obtain ⟨d10,s10,e10⟩ := put64 d9 64#usize churn (by rw [l9]; exact Nat.le_trans (by decide) long)
  have l10 : d10.val.length = d.val.length := by rw [e10,put_length,l9]
  obtain ⟨d11,s11,e11⟩ := put64 d10 112#usize h.rename_args_hash (by rw [l10]; exact Nat.le_trans (by decide) long)
  have l11 : d11.val.length = d.val.length := by rw [e11,put_length,l10]
  obtain ⟨t12,back12,cut12,copy12,e12⟩ := copied d11 (Std.Array.to_slice out) 120#usize 200#usize (by simp) (by rw [l11]; exact Nat.le_trans (by decide) long)
  obtain ⟨d12,def12⟩ : ∃ x, x = back12 (Std.Array.to_slice out) := ⟨_,rfl⟩
  rw [← def12,Std.Array.val_to_slice] at e12
  have l12 : d12.val.length = d.val.length := by rw [e12,put_length,l11]
  obtain ⟨d13,s13,e13⟩ := put64 d12 72#usize (UScalar.cast .U64 h.notes_offset) (by rw [l12]; exact Nat.le_trans (by decide) long)
  have l13 : d13.val.length = d.val.length := by rw [e13,put_length,l12]
  obtain ⟨d14,s14,e14⟩ := put64 d13 80#usize (UScalar.cast .U64 h.notes_len) (by rw [l13]; exact Nat.le_trans (by decide) long)
  have l14 : d14.val.length = d.val.length := by rw [e14,put_length,l13]
  obtain ⟨d15,s15,e15⟩ := put64 d14 88#usize h.build_id_offset (by rw [l14]; exact Nat.le_trans (by decide) long)
  have l15 : d15.val.length = d.val.length := by rw [e15,put_length,l14]
  obtain ⟨d16,s16,e16⟩ := put32 d15 96#usize h.build_id_len (by rw [l15]; exact Nat.le_trans (by decide) long)
  have l16 : d16.val.length = d.val.length := by rw [e16,put_length,l15]
  obtain ⟨d17,s17,e17⟩ := set_byte d16 100#usize h.build_id_kind (by rw [l16]; exact Nat.le_trans (by decide) long)
  have l17 : d17.val.length = d.val.length := by rw [e17,put_length,l16]
  obtain ⟨d18,s18,e18⟩ := set_byte d17 101#usize (UScalar.cast_fromBool .U8 h.incremental) (by rw [l17]; exact Nat.le_trans (by decide) long)
  have l18 : d18.val.length = d.val.length := by rw [e18,put_length,l17]
  obtain ⟨d19,s19,e19⟩ := set_byte d18 102#usize (UScalar.cast_fromBool .U8 h.recent_relink) (by rw [l18]; exact Nat.le_trans (by decide) long)
  have l19 : d19.val.length = d.val.length := by rw [e19,put_length,l18]
  obtain ⟨d20,s20,e20⟩ := set_byte d19 103#usize (UScalar.cast_fromBool .U8 h.size_relocations) (by rw [l19]; exact Nat.le_trans (by decide) long)
  have l20 : d20.val.length = d.val.length := by rw [e20,put_length,l19]
  obtain ⟨d21,s21,e21⟩ := put64 d20 104#usize exe (by rw [l20]; exact Nat.le_trans (by decide) long)
  have l21 : d21.val.length = d.val.length := by rw [e21,put_length,l20]
  -- The keys and the checksum.
  obtain ⟨d22,keysRun,rest,kv⟩ := keys_exact words d21 (by rw [l21]; exact long)
  have l22 : d22.val.length = d.val.length := by rw [rest.1,l21]
  have check := header_exact is d22 (by rw [l22]; exact long)
  obtain ⟨d23,s23,e23⟩ := put32 d22 60#usize ⟨headerCheck hash d22.val⟩ (by rw [l22]; exact Nat.le_trans (by decide) long)
  refine ⟨d23,?_,?_⟩
  · unfold CacheHeader.encode_prefix
    simp only [global_simps]
    follow [↓known entries,↓known assert_,← md,↓known cut1,↓known copy1,← def1,↓known rrun,↓known add60,↓known wadd60,↓known width,↓known size,↓known crun,↓known orun,↓known self,
      bald_input_name.NameHashKeys.words,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
      ↓known keysRun,↓known check,↓known cut2,↓known copy2,← def2,↓known cut3,↓known copy3,← def3,↓known cut4,↓known copy4,← def4,↓known s5,↓known s6,↓known s7,↓known s8,↓known s9,↓known s10,↓known s11,↓known cut12,↓known copy12,← def12,↓known s13,↓known s14,↓known s15,↓known s16,↓known s17,↓known s18,↓known s19,↓known s20,↓known s21]
    exact s23
  obtain ⟨o1,p1⟩ := field d.val d1.val (m.val) 0 8 e1 (by simp) (by exact Nat.le_trans (by decide) long)
  obtain ⟨o2,p2⟩ := field d1.val d2.val (rev.val) 216 32 e2 (by simp) (by rw [l1]; exact Nat.le_trans (by decide) long)
  obtain ⟨o3,p3⟩ := field d2.val d3.val (h.code_root.val) 200 16 e3 (by simp) (by rw [l2]; exact Nat.le_trans (by decide) long)
  obtain ⟨o4,p4⟩ := field d3.val d4.val (h.generation.val) 44 16 e4 (by simp) (by rw [l3]; exact Nat.le_trans (by decide) long)
  obtain ⟨o5,p5⟩ := field d4.val d5.val (le32 152#u32) 8 4 e5 (le32_length _) (by rw [l4]; exact Nat.le_trans (by decide) long)
  obtain ⟨o6,p6⟩ := field d5.val d6.val (le32 (UScalar.cast .U32 symbol)) 12 4 e6 (le32_length _) (by rw [l5]; exact Nat.le_trans (by decide) long)
  obtain ⟨o7,p7⟩ := field d6.val d7.val (le64 (UScalar.cast .U64 h.entry_count)) 16 8 e7 (le64_length _) (by rw [l6]; exact Nat.le_trans (by decide) long)
  obtain ⟨o8,p8⟩ := field d7.val d8.val (le64 (UScalar.cast .U64 len)) 24 8 e8 (le64_length _) (by rw [l7]; exact Nat.le_trans (by decide) long)
  obtain ⟨o9,p9⟩ := field d8.val d9.val (le64 h.args_hash) 32 8 e9 (le64_length _) (by rw [l8]; exact Nat.le_trans (by decide) long)
  obtain ⟨o10,p10⟩ := field d9.val d10.val (le64 churn) 64 8 e10 (le64_length _) (by rw [l9]; exact Nat.le_trans (by decide) long)
  obtain ⟨o11,p11⟩ := field d10.val d11.val (le64 h.rename_args_hash) 112 8 e11 (le64_length _) (by rw [l10]; exact Nat.le_trans (by decide) long)
  obtain ⟨o12,p12⟩ := field d11.val d12.val (out.val) 120 80 e12 (by simp) (by rw [l11]; exact Nat.le_trans (by decide) long)
  obtain ⟨o13,p13⟩ := field d12.val d13.val (le64 (UScalar.cast .U64 h.notes_offset)) 72 8 e13 (le64_length _) (by rw [l12]; exact Nat.le_trans (by decide) long)
  obtain ⟨o14,p14⟩ := field d13.val d14.val (le64 (UScalar.cast .U64 h.notes_len)) 80 8 e14 (le64_length _) (by rw [l13]; exact Nat.le_trans (by decide) long)
  obtain ⟨o15,p15⟩ := field d14.val d15.val (le64 h.build_id_offset) 88 8 e15 (le64_length _) (by rw [l14]; exact Nat.le_trans (by decide) long)
  obtain ⟨o16,p16⟩ := field d15.val d16.val (le32 h.build_id_len) 96 4 e16 (le32_length _) (by rw [l15]; exact Nat.le_trans (by decide) long)
  obtain ⟨o17,p17⟩ := field d16.val d17.val ([h.build_id_kind]) 100 1 e17 (rfl) (by rw [l16]; exact Nat.le_trans (by decide) long)
  obtain ⟨o18,p18⟩ := field d17.val d18.val ([UScalar.cast_fromBool .U8 h.incremental]) 101 1 e18 (rfl) (by rw [l17]; exact Nat.le_trans (by decide) long)
  obtain ⟨o19,p19⟩ := field d18.val d19.val ([UScalar.cast_fromBool .U8 h.recent_relink]) 102 1 e19 (rfl) (by rw [l18]; exact Nat.le_trans (by decide) long)
  obtain ⟨o20,p20⟩ := field d19.val d20.val ([UScalar.cast_fromBool .U8 h.size_relocations]) 103 1 e20 (rfl) (by rw [l19]; exact Nat.le_trans (by decide) long)
  obtain ⟨o21,p21⟩ := field d20.val d21.val (le64 exe) 104 8 e21 (le64_length _) (by rw [l20]; exact Nat.le_trans (by decide) long)
  obtain ⟨o23,p23⟩ := field d22.val d23.val (le32 ⟨headerCheck hash d22.val⟩) 60 4 e23 (le32_length _) (by rw [l22]; exact Nat.le_trans (by decide) long)
  have down : ∀ a n, (a + n ≤ 60 ∨ 60 + 4 ≤ a) → a + n ≤ 248 → part d23.val a n = part d21.val a n := fun a n apart low => (o23 a n apart).trans (rest.2 a n (.inl low))
  have f1 : part d23.val 0 8 = m.val := (down 0 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans ((o6 _ _ (by decide)).trans ((o5 _ _ (by decide)).trans ((o4 _ _ (by decide)).trans ((o3 _ _ (by decide)).trans ((o2 _ _ (by decide)).trans (p1)))))))))))))))))))))
  have f2 : part d23.val 216 32 = rev.val := (down 216 32 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans ((o6 _ _ (by decide)).trans ((o5 _ _ (by decide)).trans ((o4 _ _ (by decide)).trans ((o3 _ _ (by decide)).trans (p2))))))))))))))))))))
  have f3 : part d23.val 200 16 = h.code_root.val := (down 200 16 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans ((o6 _ _ (by decide)).trans ((o5 _ _ (by decide)).trans ((o4 _ _ (by decide)).trans (p3)))))))))))))))))))
  have f4 : part d23.val 44 16 = h.generation.val := (down 44 16 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans ((o6 _ _ (by decide)).trans ((o5 _ _ (by decide)).trans (p4))))))))))))))))))
  have f5 : part d23.val 8 4 = le32 152#u32 := (down 8 4 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans ((o6 _ _ (by decide)).trans (p5)))))))))))))))))
  have f6 : part d23.val 12 4 = le32 (UScalar.cast .U32 symbol) := (down 12 4 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans (p6))))))))))))))))
  have f7 : part d23.val 16 8 = le64 (UScalar.cast .U64 h.entry_count) := (down 16 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans (p7)))))))))))))))
  have f8 : part d23.val 24 8 = le64 (UScalar.cast .U64 len) := (down 24 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans (p8))))))))))))))
  have f9 : part d23.val 32 8 = le64 h.args_hash := (down 32 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans (p9)))))))))))))
  have f10 : part d23.val 64 8 = le64 churn := (down 64 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans (p10))))))))))))
  have f11 : part d23.val 112 8 = le64 h.rename_args_hash := (down 112 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans (p11)))))))))))
  have f12 : part d23.val 120 80 = out.val := (down 120 80 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans (p12))))))))))
  have f13 : part d23.val 72 8 = le64 (UScalar.cast .U64 h.notes_offset) := (down 72 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans (p13)))))))))
  have f14 : part d23.val 80 8 = le64 (UScalar.cast .U64 h.notes_len) := (down 80 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans (p14))))))))
  have f15 : part d23.val 88 8 = le64 h.build_id_offset := (down 88 8 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans (p15)))))))
  have f16 : part d23.val 96 4 = le32 h.build_id_len := (down 96 4 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans (p16))))))
  have f17 : part d23.val 100 1 = [h.build_id_kind] := (down 100 1 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans (p17)))))
  have f18 : part d23.val 101 1 = [UScalar.cast_fromBool .U8 h.incremental] := (down 101 1 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans (p18))))
  have f19 : part d23.val 102 1 = [UScalar.cast_fromBool .U8 h.recent_relink] := (down 102 1 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans (p19)))
  have f20 : part d23.val 103 1 = [UScalar.cast_fromBool .U8 h.size_relocations] := (down 103 1 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans (p20))
  have f21 : part d23.val 104 8 = le64 exe := (down 104 8 (by decide) (by decide)).trans (p21)
  have f40 : part d23.val 40 4 = part d.val 40 4 := (down 40 4 (by decide) (by decide)).trans ((o21 _ _ (by decide)).trans ((o20 _ _ (by decide)).trans ((o19 _ _ (by decide)).trans ((o18 _ _ (by decide)).trans ((o17 _ _ (by decide)).trans ((o16 _ _ (by decide)).trans ((o15 _ _ (by decide)).trans ((o14 _ _ (by decide)).trans ((o13 _ _ (by decide)).trans ((o12 _ _ (by decide)).trans ((o11 _ _ (by decide)).trans ((o10 _ _ (by decide)).trans ((o9 _ _ (by decide)).trans ((o8 _ _ (by decide)).trans ((o7 _ _ (by decide)).trans ((o6 _ _ (by decide)).trans ((o5 _ _ (by decide)).trans ((o4 _ _ (by decide)).trans ((o3 _ _ (by decide)).trans ((o2 _ _ (by decide)).trans ((o1 _ _ (by decide)).trans (rfl))))))))))))))))))))))
  have after : ∀ a n, 8456 ≤ a → part d23.val a n = part d.val a n := fun a n far => by
    rw [o23 a n (.inr (Nat.le_trans (by decide) far)),rest.2 a n (.inr far),o21 a n (.inr (Nat.le_trans (by decide) far)),o20 a n (.inr (Nat.le_trans (by decide) far)),o19 a n (.inr (Nat.le_trans (by decide) far)),o18 a n (.inr (Nat.le_trans (by decide) far)),o17 a n (.inr (Nat.le_trans (by decide) far)),o16 a n (.inr (Nat.le_trans (by decide) far)),o15 a n (.inr (Nat.le_trans (by decide) far)),o14 a n (.inr (Nat.le_trans (by decide) far)),o13 a n (.inr (Nat.le_trans (by decide) far)),o12 a n (.inr (Nat.le_trans (by decide) far)),o11 a n (.inr (Nat.le_trans (by decide) far)),o10 a n (.inr (Nat.le_trans (by decide) far)),o9 a n (.inr (Nat.le_trans (by decide) far)),o8 a n (.inr (Nat.le_trans (by decide) far)),o7 a n (.inr (Nat.le_trans (by decide) far)),o6 a n (.inr (Nat.le_trans (by decide) far)),o5 a n (.inr (Nat.le_trans (by decide) far)),o4 a n (.inr (Nat.le_trans (by decide) far)),o3 a n (.inr (Nat.le_trans (by decide) far)),o2 a n (.inr (Nat.le_trans (by decide) far)),o1 a n (.inr (Nat.le_trans (by decide) far))]
  have l23 : d23.val.length = d.val.length := by rw [e23,put_length,l22]
  have keysOf : keys d23.val = keys d22.val := o23 248 8208 (by decide)
  have same : headerCheck hash d23.val = headerCheck hash d22.val := by
    unfold headerCheck fixed
    rw [o23 0 32 (by decide),o23 64 38 (by decide),o23 103 9 (by decide)]
    have k : part d23.val headerLength keysLength = part d22.val headerLength keysLength := keysOf
    rw [k]
  have n32 : ∀ a (v : Std.U32), part d23.val a 4 = le32 v → num d23.val a 4 = v.val := fun a v h => by rw [num,h,le32_value]
  have n64 : ∀ a (v : Std.U64), part d23.val a 8 = le64 v → num d23.val a 8 = v.val := fun a v h => by rw [num,h,le64_value]
  have n8 : ∀ a (v : Std.U8), part d23.val a 1 = [v] → num d23.val a 1 = v.val := fun a v h => by rw [num,h]; simp [Stub.unsigned]
  have bit : ∀ a (b : Bool), part d23.val a 1 = [UScalar.cast_fromBool .U8 b] → flag d23.val a = b := fun a b h => by rw [flag,n8 a _ h]; cases b <;> rfl
  have top : Stub.unsigned (part rev.val 16 16) = 2 ^ 128 - 1 - (_root_.bald_input_cache_check.number h.elf_state).val := by
    have all : part rev.val 16 16 = rev.val.drop 16 := List.take_of_length_le (by simp)
    rw [all]; exact high
  refine ⟨?_,?_,fun known => ?_,keysOf.trans kv,l23,f40,after⟩
  · exact { generation := f4, root := f3
            state := by rw [num,show (216 : Nat) = 216 + 0 from rfl,← part_part d23.val 216 32 0 16 (by decide),f2]; exact low
            inverse := by rw [num,show (232 : Nat) = 216 + 16 from rfl,← part_part d23.val 216 32 16 16 (by decide),f2];  exact top
            count := (n64 _ _ f7).trans (CacheEncode.cast64 _), strict := n64 _ _ f9, rename := n64 _ _ f11, churn := (n64 _ _ f10).trans cv
            output := by
              refine Eq.trans ?_ ov
              refine List.map_congr_left fun k small => ?_
              have small : k < 5 := List.mem_range.mp small
              rw [num,num,← part_part d23.val 120 80 (8 * k) 8 (by omega),f12]
            digest := by
              have : part d23.val 160 40 = part out.val 40 40 := by rw [show (160 : Nat) = 120 + 40 from rfl,← part_part d23.val 120 80 40 40 (by decide),f12]
              rw [this]; exact og
            notesAt := (n64 _ _ f13).trans (CacheEncode.cast64 _), notesLength := (n64 _ _ f14).trans (CacheEncode.cast64 _)
            idAt := n64 _ _ f15, idLength := n32 _ _ f16, idKind := n8 _ _ f17
            incremental := bit _ _ f18, recent := bit _ _ f19, sizes := bit _ _ f20 }
  · rw [num,p23,le32_value,same]; rfl
  · exact ⟨f1.trans mv,n32 _ _ f5,(n32 _ _ f6).trans (CacheEncode.cast32 small),(n64 _ _ f8).trans (CacheEncode.cast64 _),known,n64 _ _ f21⟩

#print axioms header_written
end CacheHeadEncode
