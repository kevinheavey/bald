import MachoCutNames

/-! A piece of a section. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field)
open MachoInput (Orderly sectionOf zero_is type_same cut_ok)
open MachoLink.Bald (PieceOf)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem narrow_cast {a : Std.U64} (small : a.val ≤ Std.Usize.max) : (UScalar.cast .Usize a : Std.Usize).val = a.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by simp only [Std.Usize.max,Std.Usize.numBits_def]; have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega))

theorem zeros_divide (a : Std.U64) : 2^(core.num.U64.trailing_zeros a).val ∣ a.val := by
  have v : (core.num.U64.trailing_zeros a).val = a.bv.ctz.toNat := by
    show (a.bv.ctz.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    have : a.bv.ctz.toNat ≤ 64 := by
      rw [BitVec.ctz_eq_reverse_clz]
      exact BitVec.clz_le
    exact Nat.mod_eq_of_lt (by omega)
  rw [v,Nat.dvd_iff_mod_eq_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
  by_cases lt : i < a.bv.ctz.toNat
  · simp only [lt,decide_true,Bool.true_and]
    exact BitVec.getLsbD_false_of_lt_ctz lt
  · simp [lt]

theorem sum64 {a b c : Std.U64} (h : a + b = ok c ∨ lift (core.num.U64.wrapping_add a b) = ok c) (fits : a.val + b.val < 2^64) : c.val = a.val + b.val := by
  rcases h with h | h
  · exact plus h
  · rw [← same h]
    simp only [core.num.U64.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt fits

theorem less64 {a b c : Std.U64} (h : a - b = ok c ∨ lift (core.num.U64.wrapping_sub a b) = ok c) (le : b.val ≤ a.val) : c.val = a.val - b.val := by
  rcases h with h | h
  · have total := UScalar.sub_equiv a b
    rw [h] at total
    simp at total
    omega
  · have high := a.hBounds
    rw [← same h]
    simp only [core.num.U64.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
    rw [show a.val + (2^UScalarTy.U64.numBits - b.val) = (a.val - b.val) + 2^UScalarTy.U64.numBits by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem field_part (d : List Std.U8) (o n a b : Nat) (bn : b ≤ n) : (bytes (field d o n)).extract a b = bytes (field d (o+a) (b-a)) := by
  by_cases ab : a ≤ b
  · have cut := LinkFields.bytes_extract (field d o n) a (b-a)
    rw [show a + (b-a) = b by omega] at cut
    rw [cut,MachoInput.field_field _ _ _ _ _ (by omega)]
  · rw [show b - a = 0 by omega]
    have : field d (o+a) 0 = [] := by simp [field]
    rw [this]
    apply ByteArray.ext
    simp [ByteArray.data_extract]
    omega

theorem part_ok {d : Slice Std.U8} (short : d.val.length < 2^32) {s p : MachoSection} (good : Orderly d.val s) {a b : Std.U64} (ab : a.val ≤ b.val) (bs : b.val ≤ s.size.val)
    (room : s.addr.val + s.size.val < 2^64) (h : part s a b = ok p) : PieceOf (sectionOf d.val s) (sectionOf d.val p) a.val b.val ∧ p.relocs.val = [] := by
  unfold part at h
  peel h with addr e1
  peel h with al e2
  peel h with o e3
  peel h with extras e4
  peel h with size e5
  peel h with zero e6
  peel h with offset e7
  peel h with ao e8
  cases same h
  have own := rewritten_is e3
  have zero_ := zero_is e6
  have addr_ : addr.val = s.addr.val + a.val := sum64 (by first | exact .inl e1 | exact .inr e1) (by omega)
  have size_ : size.val = b.val - a.val := less64 (by first | exact .inl e5 | exact .inr e5) ab
  have align_ : al = s.align_pow2 ∨ s.flags.val % 256 = 2 ∧ al.val ≤ s.align_pow2.val ∧ 2^al.val ∣ addr.val := by
    rcases tested e2 with ⟨_,e2⟩ | ⟨_,e2⟩
    · exact .inl (same e2).symm
    · peel e2 with t e9
      rcases tested e2 with ⟨_,e2⟩ | ⟨two_,e2⟩
      · exact .inl (same e2).symm
      · have two_ : t = 2#u32 := by rwa [bne_iff_ne,ne_eq,not_not] at two_
        have code : t.val = s.flags.val % 256 := by
          unfold MachoSection.sect_type at e9
          rw [← same e9]; exact type_same _
        peel e2 with z e10
        cases same e10
        have al_ : al.val = min s.align_pow2.val (core.num.U64.trailing_zeros addr).val := by rw [← same e2]; simp
        refine .inr ⟨by rw [← code,two_]; rfl,by omega,Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (zeros_divide addr)⟩
  refine ⟨⟨rfl,rfl,rfl,addr_,size_,?_,?_⟩,by simp [alloc.vec.Vec.new]⟩
  · show MachoInput.contents d.val _ = if MachoLink.Read.zeroFilled s.flags.val then .empty else (MachoInput.contents d.val s).extract a.val b.val
    cases e : s.extras.bind (·.rewritten) with
    | some w =>
      obtain ⟨no,long⟩ := good.own w e
      rw [e] at own
      subst own
      have e4 : (do
          let x ← part.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8BoxSectionExtras.call_once (a,b) w.slice
          ok (some x)) = ok extras := e4
      peel e4 with x made
      cases same e4
      unfold part.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8BoxSectionExtras.call_once at made
      try dsimp only at made
      peel made with i2 c2
      peel made with i3 c3
      peel made with t cut
      peel made with v copy
      cases same made
      have cap : w.val.length ≤ Std.Usize.max := w.slice.property
      have i2_ : i2.val = a.val := by rw [← same c2]; exact narrow_cast (by omega)
      have i3_ : i3.val = b.val := by rw [← same c3]; exact narrow_cast (by omega)
      obtain ⟨_,_,t_⟩ := cut_ok cut
      obtain ⟨z,made,same_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 t (by simp))
      cases same (made.symm.trans copy)
      have v_ : v.val = field w.val a.val (b.val-a.val) := by
        rw [i2_,i3_] at t_
        show v.slice.val = _
        rw [← same_]; exact t_
      unfold MachoInput.contents
      rw [e]
      dsimp only [Option.bind]
      rw [no,v_]
      have whole : w.val = field w.val 0 w.val.length := by simp [field]
      have := field_part w.val 0 w.val.length a.val b.val (by omega)
      rw [← whole,Nat.zero_add] at this
      rw [this]; rfl
    | none =>
      rw [e] at own
      subst own
      cases same e4
      unfold MachoInput.contents
      rw [e]
      dsimp only [Option.bind]
      rw [← zero_]
      cases zero with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [field_part _ _ _ _ _ bs,size_]
        have : offset.val = s.offset.val + a.val := by
          peel e7 with c e9
          have fits : s.offset.val + s.size.val ≤ d.val.length := good.inside.resolve_left (by rw [← zero_]; simp)
          have c_ : c.val = a.val := by
            rw [← same e9,UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
          rw [← c_]
          sum32 e7 using (by omega)
        rw [this]
  · show 2^al.val ∣ 2^s.align_pow2.val ∧ (2^al.val ≠ 2^s.align_pow2.val → s.flags.val % 256 = 2 ∧ 2^al.val ∣ addr.val)
    rcases align_ with rfl | ⟨code,le,div⟩
    · exact ⟨Nat.dvd_refl _,fun no => absurd rfl no⟩
    · exact ⟨Nat.pow_dvd_pow 2 le,fun _ => ⟨code,div⟩⟩

#print axioms part_ok

end MachoCut
