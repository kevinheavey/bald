import DsoBeside

/-! How a definition of a library meets tentative storage of the program, as the reference and as Bald see it. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames ParseRun
namespace bald_dynamic
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Shdr Sym)
open SystemLink (SharedSymbol)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the reference takes from the row of a symbol to decide about tentative storage. -/
structure Meeting (hs : List Shdr) (y : Sym) (r : SharedSymbol) : Prop where
  binding : r.binding = y.st_info.val / 16
  kind : r.kind = y.st_info.val % 16
  zeros : r.zeros = (y.st_shndx.val == 0xfff2 || y.st_size.val != 0 && (hs[y.st_shndx.val]?).any (·.sh_type.val == 8))

omit [Foreign σ] [Calls σ] in
theorem yields_iff (r : SharedSymbol) : r.meets false = .yields ↔ r.binding = 2 ∨ r.kind = 2 ∨ r.kind = 6 ∨ r.kind = 10 := by
  unfold SharedSymbol.meets
  simp only [Bool.false_eq_true,ite_false]
  split
  · rename_i h; simpa using h
  · rename_i h
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at h
    split <;> simp [h]

omit [Calls σ] in
/-- Bald lets it change tentative storage exactly if the reference does. -/
theorem enlarges_ok {u : SharedObject (σ := σ)} {s : Source (σ := σ)} {i : Nat} {y : Sym} {d : DsoSym} {r : SharedSymbol} (tells : Tells s i y d)
    (meeting : Meeting s.sections.val y r) : u.enlarges_common d = ok (r.meets false != .yields) := by
  have kinds : (d.sym_type.val = 2 ∨ d.sym_type.val = 6 ∨ d.sym_type.val = 10) ↔ r.kind = 2 ∨ r.kind = 6 ∨ r.kind = 10 := by
    rw [tells.kind,meeting.kind]; split <;> omega
  have weak : d.weak = true ↔ r.binding = 2 := by rw [tells.weak,meeting.binding]; simp
  have right : (r.meets false != .yields) = !decide (r.binding = 2 ∨ r.kind = 2 ∨ r.kind = 6 ∨ r.kind = 10) := by
    have := yields_iff r
    by_cases h : r.meets false = .yields
    · rw [h,decide_eq_true (this.mp h)]; rfl
    · rw [decide_eq_false fun x => h (this.mpr x)]; simpa using h
  rw [right]
  unfold SharedObject.enlarges_common
  by_cases w : d.weak = true
  · rw [ite_eq_left w]; simp [weak.mp w]
  · rw [ite_eq_right w]
    have w' : ¬ r.binding = 2 := fun h => w (weak.mpr h)
    split
    · rename_i k; have := kinds.mp (.inl (by rw [k]; rfl)); simp [w',this,Std.bind_ok]
    · rename_i k; have := kinds.mp (.inr (.inr (by rw [k]; rfl))); simp [w',this,Std.bind_ok]
    · rename_i k; have := kinds.mp (.inr (.inl (by rw [k]; rfl))); simp [w',this,Std.bind_ok]
    · rename_i a b c
      have : ¬ (r.kind = 2 ∨ r.kind = 6 ∨ r.kind = 10) := fun h => by
        rcases kinds.mpr h with h | h | h
        · exact a (UScalar.eq_of_val_eq h)
        · exact c (UScalar.eq_of_val_eq h)
        · exact b (UScalar.eq_of_val_eq h)
      simp [w',this,Std.bind_ok]

omit [Calls σ] in
/-- It takes the place of the storage exactly if it does in the reference. -/
theorem displaces_ok {u : SharedObject (σ := σ)} {s : Source (σ := σ)} {i : Nat} {y : Sym} {d : DsoSym} {r : SharedSymbol} (tells : Tells s i y d)
    (headers : u.sections.headers = s.sections) (meeting : Meeting s.sections.val y r) : u.displaces_common d = ok (r.meets false == .replaces) := by
  unfold SharedObject.displaces_common
  refine (Straight.pass (enlarges_ok tells meeting) _).trans ?_
  by_cases y_ : r.meets false = .yields
  · rw [y_]; rfl
  have go : (r.meets false != .yields) = true := by simpa using y_
  rw [ite_eq_left go]
  have right : (r.meets false == .replaces) = !r.zeros := by
    have := mt (yields_iff r).mpr y_
    unfold SharedSymbol.meets
    have skip_ : ¬ (r.binding == 2 || [2,6,10].contains r.kind) = true := by simpa using this
    rw [ite_eq_right (by simp),ite_eq_right skip_]
    cases r.zeros <;> rfl
  rw [right,meeting.zeros]
  refine (Straight.pass (show DsoSym.is_common d = ok (decide (d.shndx = bald_elf_types.SHN_COMMON)) from rfl) _).trans ?_
  have common : decide (d.shndx = bald_elf_types.SHN_COMMON) = (y.st_shndx.val == 0xfff2) := by
    rw [tells.sect]
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq,beq_iff_eq]
    exact ⟨fun h => by rw [h,bald_elf_types.SHN_COMMON]; rfl,fun h => UScalar.eq_of_val_eq (by rw [h,bald_elf_types.SHN_COMMON]; rfl)⟩
  rw [common]
  by_cases c : (y.st_shndx.val == 0xfff2) = true
  · rw [ite_eq_left c,c]; rfl
  rw [ite_eq_right c,Bool.eq_false_of_ne_true c,Bool.false_or]
  refine (Straight.pass (show DsoSym.location d = ok (d.shndx,d.value) from rfl) _).trans ?_
  refine (Straight.pass rfl _).trans ((Straight.pass (get_index _ _) _).trans ?_)
  have wide : (core.convert.num.FromUsizeU16.from d.shndx).val = y.st_shndx.val := by
    rw [← tells.sect]
    show (d.shndx.bv.setWidth _).toNat = d.shndx.bv.toNat
    rw [BitVec.toNat_setWidth]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le d.shndx.bv.isLt (Nat.pow_le_pow_right (by decide) ?_))
    rcases System.Platform.numBits_eq with h | h <;> rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl,h] <;> decide
  rw [wide,headers]
  cases s.sections.val[y.st_shndx.val]? with
  | none => simp [core.option.Option.is_none_or]
  | some h =>
    simp only [core.option.Option.is_none_or,Option.any_some]
    show SharedObject.displaces_common.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once d h = _
    unfold SharedObject.displaces_common.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once
    have size : d.size = 0#u64 ↔ y.st_size.val = 0 := by
      rw [tells.size]; exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    have nobits : h.sh_type = bald_elf_types.SHT_NOBITS ↔ h.sh_type.val = 8 :=
      ⟨fun x => by rw [x,bald_elf_types.SHT_NOBITS]; rfl,fun x => UScalar.eq_of_val_eq (by rw [x,bald_elf_types.SHT_NOBITS]; rfl)⟩
    by_cases z : y.st_size.val = 0
    · rw [ite_eq_left (size.mpr z)]; simp [z]
    · rw [ite_eq_right (mt size.mp z)]
      have test : (h.sh_type != bald_elf_types.SHT_NOBITS) = !(h.sh_type.val == 8) :=
        Bool.eq_iff_iff.mpr (by rw [bne_iff_ne,Bool.not_eq_true',beq_eq_false_iff_ne]; exact not_congr nobits)
      rw [test,show (y.st_size.val != 0) = true from bne_iff_ne.mpr z,Bool.true_and]

#print axioms enlarges_ok
#print axioms displaces_ok

end bald_dynamic
