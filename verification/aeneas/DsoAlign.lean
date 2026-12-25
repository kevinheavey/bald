import DsoCommon

/-! The alignment that the address and the section of a definition give it. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames ParseRun
namespace bald_dynamic
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Shdr Sym)
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem divides (v : Std.U64) (some_ : v.val ≠ 0) (k : Nat) : 2^k ∣ v.val ↔ k ≤ (core.num.U64.trailing_zeros v).val := by
  have w : v.bv ≠ 0#64 := fun h => some_ (by show v.bv.toNat = 0; rw [h]; rfl)
  have size : v.bv.ctz.toNat < 2^32 := by
    have := BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr w)
    change _ < 64 at this
    omega
  have is : (core.num.U64.trailing_zeros v).val = v.bv.ctz.toNat := by
    show (v.bv.ctz.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt size
  rw [is]
  show 2^k ∣ v.bv.toNat ↔ _
  have top := BitVec.getLsbD_true_ctz_of_ne_zero (x := v.bv) w
  constructor
  · intro div
    by_contra less
    obtain ⟨c,eq⟩ := div
    rw [BitVec.getLsbD,eq,Nat.testBit_two_pow_mul] at top
    simp only [Bool.and_eq_true,decide_eq_true_eq] at top
    omega
  · intro le
    refine Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
    by_cases h : i < k
    · have := BitVec.getLsbD_false_of_lt_ctz (x := v.bv) (i := i) (by omega)
      rw [BitVec.getLsbD] at this
      rw [this,Bool.and_false]
    · simp [h]

theorem gcd_power {v z m : Nat} (div : ∀ k, 2^k ∣ v ↔ k ≤ z) : Nat.gcd v (2^m) = 2^(min z m) := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd ((div _).mpr (Nat.min_le_left _ _)) (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)))
  obtain ⟨j,le,is⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right v (2^m))
  rw [is]
  exact Nat.pow_dvd_pow 2 (Nat.le_min.mpr ⟨(div j).mp (is ▸ Nat.gcd_dvd_left v (2^m)),le⟩)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [Calls σ] in
/-- Bald gives a definition the alignment of the reference, if the section has a power of two below 2^31, or 0. -/
theorem align_ok {u : SharedObject (σ := σ)} {s : Source (σ := σ)} {i : Nat} {y : Sym} {d : DsoSym} (tells : Tells s i y d)
    (headers : u.sections.headers = s.sections) (defined_ : y.st_shndx.val ≠ 0) {h : Shdr} (at_ : s.sections.val[y.st_shndx.val]? = some h) {k : Nat}
    (small : k ≤ 30) (power : max 1 h.sh_addralign.val = 2^k) :
    ∃ a, u.copy_alignment d = ok a ∧ a.val = Nat.gcd (Nat.gcd y.st_value.val (max 1 h.sh_addralign.val)) (2^30) := by
  have wide : (core.convert.num.FromUsizeU16.from d.shndx).val = y.st_shndx.val := by
    rw [← tells.sect]
    show (d.shndx.bv.setWidth _).toNat = d.shndx.bv.toNat
    rw [BitVec.toNat_setWidth]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le d.shndx.bv.isLt (Nat.pow_le_pow_right (by decide) ?_))
    rcases System.Platform.numBits_eq with h | h <;> rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl,h] <;> decide
  let own : Std.U64 := core.cmp.impls.OrdU64.max h.sh_addralign 1#u64
  have own_ : own.val = 2^k := by
    rw [← power]
    show (core.cmp.impls.OrdU64.max h.sh_addralign 1#u64).val = _
    unfold core.cmp.impls.OrdU64.max
    split <;> scalar_tac
  have own_k : (core.num.U64.trailing_zeros own).val = k := by
    have div := divides own (by rw [own_]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k))
    have a := (div k).mp (by rw [own_])
    have b := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp (own_ ▸ (div _).mpr (Nat.le_refl _))
    omega
  let address : Std.U32 := if d.value = 0#u64 then core.num.U32.MAX else core.num.U64.trailing_zeros d.value
  let low : Std.U32 := core.cmp.impls.OrdU32.min address (core.num.U64.trailing_zeros own)
  have zero : d.value = 0#u64 ↔ y.st_value.val = 0 := by
    rw [tells.value]; exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have low_ : low.val = min address.val k := by
    show (core.cmp.impls.OrdU32.min address _).val = _
    unfold core.cmp.impls.OrdU32.min
    split <;> scalar_tac
  have most : low.val ≤ 30 := by omega
  -- The reference's number is the same power of two.
  have right : Nat.gcd (Nat.gcd y.st_value.val (max 1 h.sh_addralign.val)) (2^30) = 2^low.val := by
    rw [power]
    have inner : Nat.gcd y.st_value.val (2^k) = 2^low.val := by
      by_cases z : y.st_value.val = 0
      · have : address = core.num.U32.MAX := ite_eq_left (zero.mpr z)
        rw [z,Nat.gcd_zero_left,low_,this]
        congr 1
        have : core.num.U32.MAX.val = 4294967295 := by rfl
        omega
      · have : address = core.num.U64.trailing_zeros d.value := ite_eq_right (mt zero.mp z)
        rw [low_,this,tells.value]
        exact gcd_power (divides y.st_value z)
    rw [inner,Nat.gcd_eq_left (Nat.pow_dvd_pow 2 most)]
  have shift : (1#u64 : Std.U64) <<< low = ok ⟨1#64 <<< low.val⟩ := by
    change UScalar.shiftLeft_UScalar _ _ = _
    have : low.val < 64 := by omega
    simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft]
    rw [ite_eq_left (show low.val < UScalarTy.U64.numBits from this)]
    rfl
  refine ⟨_,?_,(?_ : (1#64 <<< low.val).toNat = _)⟩
  case refine_2 =>
    rw [right,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,show (1#64).toNat = 1 from rfl,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  unfold SharedObject.copy_alignment
  refine (Straight.pass (show _ = ok address by dsimp only [address]; split <;> rfl) _).trans ?_
  refine (Straight.pass (show DsoSym.location d = ok (d.shndx,d.value) from rfl) _).trans ?_
  refine (Straight.pass rfl _).trans ((Straight.pass (get_index _ _) _).trans ?_)
  rw [wide,headers,at_]
  have here : core.option.Option.filter SharedObject.copy_alignment.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3ShdrBool (some h)
      (core.convert.num.FromUsizeU16.from d.shndx) = ok (some h) := by
    have : (core.convert.num.FromUsizeU16.from d.shndx != 0#usize) = true := by
      refine bne_iff_ne.mpr fun e => defined_ ?_
      rw [← wide,e]; rfl
    simp only [core.option.Option.filter,SharedObject.copy_alignment.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3ShdrBool.call_once,this]
    exact Straight.pass rfl _
  refine (Straight.pass here _).trans ?_
  refine (Straight.pass (show core.option.Option.map_or SharedObject.copy_alignment.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrU32
    (some h) core.num.U32.MAX () = ok (core.num.U64.trailing_zeros own) from Straight.pass rfl _) _).trans ?_
  refine (Straight.pass (show lift (core.cmp.impls.OrdU32.min address (core.num.U64.trailing_zeros own)) = ok low from rfl) _).trans ?_
  rw [ite_eq_right (by show ¬ 31 < low.val; omega)]
  -- The shift wraps if the translation does not check overflow.
  first
    | exact shift
    | (refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
       show BitVec.shiftLeft _ (low.val % 64) = _
       rw [Nat.mod_eq_of_lt (by omega)]; rfl)

#print axioms align_ok

end bald_dynamic
