import SectionBytes

/-! Where the section names and the header table go in the file, and the size of the file. -/
open Aeneas Aeneas.Std Result
namespace SectionPlan
open bald_output_section_headers FileParts SectionRows SectionBytes
set_option linter.unusedSimpArgs false

theorem multiple (x d : Std.U64) (pos : 0 < d.val) (room : x.val + d.val ≤ 2 ^ 64) :
    ∃ y, core.num.U64.next_multiple_of x d = ok y ∧ x.val ≤ y.val ∧ y.val < x.val + d.val ∧ y.val % d.val = 0 := by
  obtain ⟨le,⟨k,dvd⟩,_⟩ := UScalar.roundUp_spec x.val d.val pos
  have lt : UScalar.roundUp x.val d.val < x.val + d.val := by
    have := Nat.div_mul_le_self (x.val + d.val - 1) d.val
    unfold UScalar.roundUp
    rw [Nat.mul_comm]
    omega
  have fits : UScalar.roundUp x.val d.val < 2 ^ UScalarTy.U64.numBits := by simp only [UScalarTy.U64_numBits_eq]; omega
  refine ⟨UScalar.ofNatCore (ty := .U64) _ fits,?_,?_⟩
  · unfold core.num.U64.next_multiple_of UScalar.next_multiple_of UScalar.checked_next_multiple_of
    rw [ite_eq_right (by omega),dite_eq_left fits]
  · rw [UScalar.ofNatCore_val_eq fits]
    exact ⟨le,lt,by rw [dvd]; simp⟩

/-- The parts of the plan that the names decide, and its offsets. `last` ends the symbol tables. -/
structure Placed (n : bald_output_section_headers.SectionNames) (last symbols : Nat) (p : SectionHeaderPlan) : Prop where
  bytes : p.shstrtab.val = n.bytes.val
  offsets : p.name_offsets.val = n.offsets.val
  names : p.symtab_name = n.symtab ∧ p.strtab_name = n.strtab ∧ p.symtab_shndx.map (·.name) = n.symtab_shndx ∧ p.shstrtab_name = n.shstrtab
  indices : ∀ t, p.symtab_shndx = some t → last ≤ t.offset.val ∧ t.offset.val < last + 4 ∧ t.offset.val % 4 = 0 ∧
    t.size.val = 4 * symbols ∧ p.shstrtab_off.val = t.offset.val + t.size.val
  adjacent : p.symtab_shndx = none → p.shstrtab_off.val = last
  rows : p.no_shdrs = false → p.shstrtab_off.val + p.shstrtab.val.length ≤ p.shoff.val ∧
    p.shoff.val < p.shstrtab_off.val + p.shstrtab.val.length + 8 ∧ p.shoff.val % 8 = 0

theorem planned (n : bald_output_section_headers.SectionNames) (last symbols : Std.U64) (bare : Bool)
    (room : last.val + 4 * symbols.val + n.bytes.val.length + 12 ≤ 2 ^ 64) :
    ∃ p, SectionNames.headers n last symbols bare = ok p ∧ p.no_shdrs = bare ∧ Placed n last.val symbols.val p := by
  have finish (o : Option ShndxTable) (off : Std.U64) (fit : off.val + n.bytes.val.length + 8 ≤ 2 ^ 64)
      (nm : o.map (·.name) = n.symtab_shndx)
      (ix : ∀ t, o = some t → last.val ≤ t.offset.val ∧ t.offset.val < last.val + 4 ∧ t.offset.val % 4 = 0 ∧
        t.size.val = 4 * symbols.val ∧ off.val = t.offset.val + t.size.val)
      (ad : o = none → off.val = last.val)
      (r1 : ShndxTable.after n.symtab_shndx last symbols = ok o)
      (r2 : core.option.Option.map_or P.Insts.CoreOpsFunctionFnOnceTupleShndxTableU64 o last ShndxTable.end = ok off) :
      ∃ p, SectionNames.headers n last symbols bare = ok p ∧ p.no_shdrs = bare ∧ Placed n last.val symbols.val p := by
    have dv {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    unfold SectionNames.headers
    simp only [r1,r2,bind_ok]
    cases bare with
    | true =>
      simp only [ite_true,Bool.false_eq_true,ite_false,bind_ok]
      refine ⟨_,rfl,?_⟩
      exact ⟨rfl,dv _,dv _,⟨rfl,rfl,nm,rfl⟩,ix,ad,by simp⟩
    | false =>
      have len : (UScalar.cast .U64 (alloc.vec.Vec.len n.bytes) : Std.U64).val = n.bytes.val.length := by simp
      obtain ⟨a,run,run',va⟩ := Straight.plus64 off (UScalar.cast .U64 (alloc.vec.Vec.len n.bytes)) (by rw [len]; scalar_tac)
      rw [len] at va
      obtain ⟨b,run2,le,lt,al⟩ := multiple a 8#u64 (by decide) (by rw [va]; simpa using fit)
      simp only [lift,run,run',bind_ok,run2]
      simp only [ite_true,Bool.false_eq_true,ite_false,bind_ok]
      refine ⟨_,rfl,?_⟩
      refine ⟨rfl,dv _,dv _,⟨rfl,rfl,nm,rfl⟩,ix,ad,fun _ => ?_⟩
      rw [dv]
      simp only [va] at le lt
      exact ⟨le,lt,al⟩
  cases h : n.symtab_shndx with
  | none =>
    exact finish none last (by omega) (by simp [h]) (by simp) (fun _ => rfl) (by simp [ShndxTable.after,h,core.option.Option.map]) rfl
  | some name_ =>
    obtain ⟨y,run,le,lt,al⟩ := multiple last 4#u64 (by decide) (by simp; omega)
    obtain ⟨z,t,t',vz⟩ := Straight.times64 symbols 4#u64 (by simp; scalar_tac)
    simp only [show (4#u64 : Std.U64).val = 4 from rfl] at lt al vz
    obtain ⟨off,o,o',vo⟩ := Straight.plus64 y z (by rw [vz]; scalar_tac)
    refine finish (some { «name» := name_, offset := y, size := z }) off (by omega) (by simp [h]) ?_ (by simp) ?_ ?_
    · rintro _ ⟨⟩
      exact ⟨le,lt,al,by simp only [vz]; omega,vo⟩
    · simp only [ShndxTable.after,h,core.option.Option.map,ShndxTable.after.closure.Insts.CoreOpsFunctionFnOnceTupleU32ShndxTable,
        ShndxTable.after.closure.Insts.CoreOpsFunctionFnOnceTupleU32ShndxTable.call_once,uncurry_apply_pair,run,t,t',lift,bind_ok,bind_tc_ok]
    · simp only [core.option.Option.map_or,P.Insts.CoreOpsFunctionFnOnceTupleShndxTableU64,
        P.Insts.CoreOpsFunctionFnOnceTupleShndxTableU64.call_once,ShndxTable.end,o,o',lift]

/-- The rows after the output sections, with the empty first row. -/
def extra (p : SectionHeaderPlan) : Nat := (if p.symtab_name.isSome then 4 else 2) + one p.symtab_shndx

/-- The file ends with the header table, or with the symbol tables when there is no table. -/
theorem sized (p : SectionHeaderPlan) (symtab : Std.U64) (outputs : Std.Usize)
    (room : p.shoff.val + 64 * (outputs.val + 5) < 2 ^ 64) :
    ∃ n, SectionHeaderPlan.file_size p .X86_64 symtab outputs = ok n ∧
      (n.val = if p.no_shdrs then symtab.val else p.shoff.val + 64 * (outputs.val + extra p)) ∧
      (p.no_shdrs = false → ∃ c, SectionHeaderPlan.count p outputs = ok c ∧ c.val = outputs.val + extra p) := by
  unfold SectionHeaderPlan.file_size
  cases bare : p.no_shdrs with
  | true => exact ⟨symtab,by simp,by simp,by simp⟩
  | false =>
    have vo : (UScalar.cast .U64 outputs : Std.U64).val = outputs.val := by simp
    obtain ⟨four,rfour,vfour⟩ : ∃ x : Std.U64, (if core.option.Option.is_some p.symtab_name then ok 4#u64 else ok 2#u64 : Result Std.U64) = ok x ∧
        x.val = if p.symtab_name.isSome then 4 else 2 := by
      cases p.symtab_name <;> simp
    have vone : (core.convert.num.FromU64Bool.from (core.option.Option.is_some p.symtab_shndx)).val = one p.symtab_shndx := by
      cases p.symtab_shndx <;> simp [one] <;> rfl
    have most : four.val ≤ 4 ∧ one p.symtab_shndx ≤ 1 := by rw [vfour]; unfold one; constructor <;> split <;> omega
    obtain ⟨a,r1,r1',va⟩ := Straight.plus64 (UScalar.cast .U64 outputs) four (by rw [vo]; scalar_tac)
    obtain ⟨b,r2,r2',vb⟩ := Straight.plus64 a (core.convert.num.FromU64Bool.from (core.option.Option.is_some p.symtab_shndx)) (by rw [vone,va,vo]; scalar_tac)
    rw [vone,va,vo] at vb
    obtain ⟨c,r3,r3',vc⟩ := Straight.times64 b 64#u64 (by simp only [vb]; scalar_tac)
    simp only [show (64#u64 : Std.U64).val = 64 from rfl] at vc
    obtain ⟨d,r4,r4',vd⟩ := Straight.plus64 p.shoff c (by rw [vc,vb]; scalar_tac)
    have count : SectionHeaderPlan.count p outputs = ok b := by
      unfold SectionHeaderPlan.count
      rw [bare]
      simp only [Bool.false_eq_true,ite_false,lift,bind_ok]
      simp only [rfour,bind_ok,r1,r1',r2,r2',lift]
    refine ⟨d,?_,?_,fun _ => ⟨b,count,by rw [vb,vfour]; unfold extra; omega⟩⟩
    · have size : bald_layout_placement.shdr_size .X86_64 = ok 64#u64 := by
        simp [bald_layout_placement.shdr_size,bald_elf_types.Arch.is_32bit,bald_layout_placement.SHDR_SIZE]
      simp only [Bool.false_eq_true,ite_false,count,size,bind_ok,r3,r3',r4,r4',lift]
    · simp only [Bool.false_eq_true,ite_false,extra]
      rw [vd,vc,vb,vfour]
      omega

#print axioms planned
#print axioms sized
end SectionPlan
