import PatchSnapshots

/-! The plan of a patch blob: what holds once it is made. -/
open Aeneas Aeneas.Std Result
namespace PatchLayout
open CacheImage CacheFields CacheWrites CacheEncode PatchRows PatchTables PatchWrite PatchSections PatchSnapshots bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false

/-- A run that gave a value went through each `?` with one. -/
theorem went {α β : Type} {o : Option α} {K : core.ops.control_flow.ControlFlow (Option Never) α → Result (Option β)} {y : β}
    (run : (core.option.Try.branch o >>= K) = ok (some y)) (stop : K (.Break none) = ok none) : ∃ v, o = some v ∧ K (.Continue v) = ok (some y) := by
  cases o with
  | none => rw [none_try,bind_tc_ok,stop] at run; simp at run
  | some v => exact ⟨v,rfl,by rwa [some_try,bind_tc_ok] at run⟩

theorem sum_exact {a b c : Std.Usize} (h : Std.Usize.checked_add a b = some c) : c.val = a.val + b.val := by
  have spec := Std.Usize.checked_add_bv_spec a b
  rw [h] at spec; exact spec.2.1
theorem product_exact {a b c : Std.Usize} (h : Std.Usize.checked_mul a b = some c) : c.val = a.val * b.val := by
  have spec := Std.Usize.checked_mul_bv_spec a b
  rw [h] at spec; exact spec.2.1
theorem next_exact {a c : Std.Usize} (h : Std.Usize.checked_next_multiple_of a 8#usize = some c) : c.val = up a.val := by
  have spec := UScalar.checked_next_multiple_of_spec a 8#usize
  have h : UScalar.checked_next_multiple_of a 8#usize = some c := h
  rw [h] at spec
  exact spec.2.trans (by simp [UScalar.roundUp,up,Nat.mul_comm])

theorem took {β : Type} {k n : Std.Usize} {K : Option Std.Usize × Std.Usize → Result (Option β)} {y : β}
    (run : (PatchBlobLayout.new.take k n >>= K) = ok (some y)) (stop : K (none,k) = ok none) : ∃ e, e.val = k.val + n.val ∧ K (some k,e) = ok (some y) := by
  unfold PatchBlobLayout.new.take at run
  cases o : Std.Usize.checked_add k n with
  | none => simp only [lift,o,none_try,bind_ok,bind_tc_ok,none_out,stop,Result.ok.injEq,reduceCtorEq] at run
  | some e => exact ⟨e,sum_exact o,by simpa only [lift,o,some_try,bind_ok,bind_tc_ok] using run⟩

/-- The tables of a plan are one after the other. -/
structure Placed (h : PatchBlobHeader) (s : Sparse) (tail : Std.Usize) (l : PatchBlobLayout) : Prop where
  flags : l.flags.val = 112
  sizes : l.sizes.val = l.flags.val + up h.section_count.val
  hashes : l.section_hashes.val = l.sizes.val + up (s.sized.val * 4)
  windows : l.window_hashes.val = l.section_hashes.val + s.hashed.val * 8
  offsets : l.relocation_offsets.val = l.window_hashes.val + s.relocated.val * 8
  lengths : l.relocation_lengths.val = l.relocation_offsets.val + if h.incremental then up (h.section_count.val * 4) else 0
  symbols : l.symbol_sizes.val = l.relocation_lengths.val + if h.incremental then up (h.section_count.val * 4) else 0
  slots : l.symtab_slots.val = l.symbol_sizes.val + up (h.symbol_size_count.val * 4)
  dynamic : l.dynsym_slots.val = l.symtab_slots.val + h.symtab_slot_count.val * 8
  frames : l.fdes.val = l.dynsym_slots.val + h.dynsym_slot_count.val * 8
  jobs : l.jobs.val = l.fdes.val + h.fde_count.val * 16
  snapshots : l.snapshots.val = up (l.jobs.val + h.job_count.val * 16)
  proofs : l.proofs.val = l.snapshots.val + s.snapshot_len.val
  length : l.encoded_len.val = l.proofs.val + tail.val
  small : l.encoded_len.val ≤ Std.U32.max

theorem layout_placed {h : PatchBlobHeader} {s : Sparse} {deletions proofs : Std.Usize} {l : PatchBlobLayout} (native : h.arch ≠ .Riscv64)
    (run : PatchBlobLayout.new h s deletions proofs = ok (some l)) : Placed h s proofs l := by
  have other : PatchArch.Insts.CoreCmpPartialEqPatchArch.eq h.arch .Riscv64 = ok false := by
    unfold PatchArch.Insts.CoreCmpPartialEqPatchArch.eq
    revert native
    cases h.arch <;> simp [Discriminant.read_discriminant,PatchArch.read_discriminant]
  have start : PATCH_BLOB_HEADER_LEN.val = 112 := by simp only [global_simps]; rfl
  unfold PatchBlobLayout.new at run
  cases i : h.incremental <;> simp only [i,↓reduceIte,Bool.false_eq_true,lift,bind_ok,bind_tc_ok] at run
  · simp only [other,bind_ok,bind_tc_ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨v1,e1,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f1 := next_exact e1
    obtain ⟨v2,f2,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v3,e3,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f3 := product_exact e3
    obtain ⟨v4,e4,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f4 := next_exact e4
    obtain ⟨v5,f5,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v6,e6,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f6 := product_exact e6
    obtain ⟨v7,f7,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v8,e8,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f8 := product_exact e8
    obtain ⟨v9,f9,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v10,f10,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v11,f11,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v12,e12,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f12 := product_exact e12
    obtain ⟨v13,e13,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f13 := next_exact e13
    obtain ⟨v14,f14,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v15,e15,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f15 := product_exact e15
    obtain ⟨v16,f16,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v17,e17,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f17 := product_exact e17
    obtain ⟨v18,f18,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v19,e19,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f19 := product_exact e19
    obtain ⟨v20,f20,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v21,e21,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f21 := product_exact e21
    obtain ⟨v22,f22,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v23,f23,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v24,e24,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f24 := next_exact e24
    obtain ⟨v25,f25,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v26,f26,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    split at run
    · simp at run
    · rename_i small
      have max : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = Std.U32.max := by simp [core.num.U32.MAX]; norm_num [U32.rMax,Std.U32.max,Std.U32.numBits]
      have small := (Nat.le_of_not_lt small).trans (Nat.le_of_eq max)
      obtain rfl : _ = l := by simpa using run
      simp only [start,UScalar.ofNatCore_val_eq,Nat.add_zero] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
      simp only [f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26] at small
      constructor
      all_goals simp only [i,↓reduceIte,Bool.false_eq_true,start,Nat.add_zero,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26]
      omega
  · obtain ⟨v1,e1,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f1 := product_exact e1
    obtain ⟨v2,e2,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f2 := next_exact e2
    simp only [other,bind_ok,bind_tc_ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨v3,e3,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f3 := next_exact e3
    obtain ⟨v4,f4,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v5,e5,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f5 := product_exact e5
    obtain ⟨v6,e6,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f6 := next_exact e6
    obtain ⟨v7,f7,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v8,e8,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f8 := product_exact e8
    obtain ⟨v9,f9,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v10,e10,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f10 := product_exact e10
    obtain ⟨v11,f11,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v12,f12,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v13,f13,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v14,e14,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f14 := product_exact e14
    obtain ⟨v15,e15,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f15 := next_exact e15
    obtain ⟨v16,f16,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v17,e17,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f17 := product_exact e17
    obtain ⟨v18,f18,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v19,e19,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f19 := product_exact e19
    obtain ⟨v20,f20,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v21,e21,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f21 := product_exact e21
    obtain ⟨v22,f22,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v23,e23,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f23 := product_exact e23
    obtain ⟨v24,f24,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v25,f25,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v26,e26,run⟩ := went run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    have f26 := next_exact e26
    obtain ⟨v27,f27,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    obtain ⟨v28,f28,run⟩ := took run (by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out])
    simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run
    split at run
    · simp at run
    · rename_i small
      have max : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = Std.U32.max := by simp [core.num.U32.MAX]; norm_num [U32.rMax,Std.U32.max,Std.U32.numBits]
      have small := (Nat.le_of_not_lt small).trans (Nat.le_of_eq max)
      obtain rfl : _ = l := by simpa using run
      simp only [start,UScalar.ofNatCore_val_eq,Nat.add_zero] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
      simp only [f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28] at small
      constructor
      all_goals simp only [i,↓reduceIte,Bool.false_eq_true,start,Nat.add_zero,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28]
      omega

#print axioms layout_placed
