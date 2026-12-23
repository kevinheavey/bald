import FastRelocs

/-! Bald's short writers of single fields: an RVA, an address that wraps, and
a whole pointer. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
open PeBytes (raw)
open PeStore (store)
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Place Target extend low)
open FastStore FastRelocs
namespace FastFields
set_option linter.unusedSimpArgs false

/-- The field is the reference linker's, or nothing changed and the caller
hears of it. -/
def Links (m : Result (Bool × Slice Std.U8)) (r : Rule) (p : Place) (t : Target) (file : Slice Std.U8) (k : Nat) : Prop :=
  ∃ b out, m = ok (b,out) ∧ (b = false → out = file) ∧ (b = true → k+r.field.width ≤ file.val.length ∧
    ∃ v, r.apply p t 0 (word file.val k r.field.width) = .ok v ∧
      raw out.val = store (raw file.val) k (leBytes r.field.width v))

private theorem low32 (v : Std.I64) : (IScalar.hcast .U32 v).val = low 32 v.val := by
  change (v.bv.signExtend 32).toNat = (v.bv.toInt%((2^32 : Nat) : Int)).toNat
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),BitVec.toNat_setWidth,BitVec.toInt_eq_toNat_cond]
  have := v.bv.isLt
  change v.bv.toNat < 2^64 at this
  split_ifs
  · change _ = ((v.bv.toNat : Int)%_).toNat; omega
  · change _ = (((v.bv.toNat : Int)-((2^64 : Nat) : Int))%_).toNat; omega

/-- The RVA of a local symbol, plus the number in the field. -/
theorem local_links (file : Slice Std.U8) (k : Std.Usize) (target : Std.U64) (p : Place) :
    Links (write_local_rva file k target) ⟨.rva,.bytes 4 .either⟩ p {rva := target.val} file k.val := by
  obtain ⟨r,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec target)
  unfold write_local_rva
  simp only [run,bind_ok]
  cases r with
  | Err e => exact ⟨_,_,rfl,fun _ => rfl,nofun⟩
  | Ok t =>
  have is : t.val = target.val := by
    by_cases small : target.val < 2^32
    · obtain ⟨v,same,is⟩ := fits (by scalar_tac)
      cases same; exact is
    · have wide := (Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec target))
      obtain ⟨r,go,_,wide⟩ := wide
      rw [run] at go
      simp only [ok.injEq] at go
      subst go
      exact absurd (wide (by scalar_tac)) nofun
  have rd := read32 file k
  split_ifs at rd with room
  swap
  · simp only [rd,bind_ok]; exact ⟨_,_,rfl,fun _ => rfl,nofun⟩
  obtain ⟨v,rd,isv⟩ := rd
  have hv : -2^31 ≤ v.val ∧ v.val < 2^31 := ⟨by scalar_tac,by scalar_tac⟩
  have ht : t.val < 2^32 := by scalar_tac
  have wt : (core.convert.num.FromI64U32.from t).val = (t.val : Int) := by simp
  have wv : (core.convert.num.FromI64I32.from v).val = v.val := by simp
  have wm : (core.convert.num.FromI64U32.from core.num.U32.MAX).val = 2^32-1 := by simp [core.num.U32.MAX,U32.rMax]
  obtain ⟨d,add,wadd,isd⟩ := Straight.plusI64 (core.convert.num.FromI64U32.from t) (core.convert.num.FromI64I32.from v)
    (by omega) (by omega)
  simp only [rd,bind_ok,lift,add,wadd]
  split_ifs with big
  · exact ⟨_,_,rfl,fun _ => rfl,nofun⟩
  have small : d.val < 2^32 := by
    have : ¬ (core.convert.num.FromI64U32.from core.num.U32.MAX).val < d.val := big
    omega
  obtain ⟨out,put,are⟩ := put32 file k (IScalar.hcast .U32 d) room
  simp only [put,bind_ok]
  refine ⟨_,_,rfl,nofun,fun _ => ⟨room,low 32 d.val,?_,by rw [are,low32]; rfl⟩⟩
  have val : Rule.value ⟨.rva,.bytes 4 .either⟩ p {rva := target.val} 0 (word file.val k.val 4) = .ok d.val := by
    simp only [Rule.value,PeLink.Reloc.Formula.compute,true_or,CoreLink.require,ite_true,PeLink.Reloc.Field.read]
    exact congrArg Except.ok (by show (target.val : Int)+(extend 32 _+0) = _; rw [← isv]; omega)
  refine (applied rfl val).trans ?_
  simp only [PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
  rw [show decide _ = true from decide_eq_true (by constructor <;> push_cast <;> omega)]
  rfl

/-- An address modulo 4 GiB, for the runtime's own relocations. -/
theorem wrapping_links (file : Slice Std.U8) (k : Std.Usize) (value : Std.U32) (p : Place) (t : Target)
    (is : value.val = low 32 (p.base+t.rva)) :
    Links (add_wrapping file k value) ⟨.address,.bytes 4 .wrap⟩ p t file k.val := by
  have rd := read_word file k
  unfold add_wrapping
  split_ifs at rd with room
  swap
  · simp only [rd,bind_ok]; exact ⟨_,_,rfl,fun _ => rfl,nofun⟩
  obtain ⟨v,rd,isv⟩ := rd
  obtain ⟨out,put,are⟩ := put32 file k (core.num.U32.wrapping_add v value) room
  simp only [rd,bind_ok,lift,put]
  refine ⟨_,_,rfl,nofun,fun _ => ⟨room,low 32 (p.base+t.rva+(extend 32 (word file.val k.val 4)+0)),applied (n := 4) (fit := .wrap) rfl rfl,?_⟩⟩
  rw [are]
  refine congrArg (fun n => store (raw file.val) k.val (leBytes 4 n)) (Int.ofNat.inj ?_)
  change ((core.num.U32.wrapping_add v value).val : Int) = (low 32 _ : Int)
  rw [PeLink.Reloc.low_cast,core.num.U32.wrapping_add_val_eq,show UScalar.size .U32 = 2^32 by simp [UScalar.size_def]]
  push_cast
  rw [is,PeLink.Reloc.low_cast,isv]
  show _ = (p.base+t.rva+(extend 32 (word file.val k.val 4)+0))%_
  unfold extend
  split_ifs <;> push_cast <;> omega

/-- A pointer of the image's width. -/
theorem address_stored (file : Slice Std.U8) (k : Std.Usize) (value : Std.U64) (pe32 : Bool) :
    ∃ b out, write_address file k value pe32 = ok (b,out) ∧ (b = false → out = file) ∧
      (b = true ↔ k.val+(if pe32 then 4 else 8) ≤ file.val.length ∧ (pe32 → value.val < 2^32)) ∧
      (b = true → raw out.val = store (raw file.val) k.val (leBytes (if pe32 then 4 else 8) value.val)) := by
  unfold write_address
  cases pe32 with
  | true =>
    obtain ⟨r,run,fits,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec value)
    simp only [run,bind_ok,ite_true]
    by_cases small : value.val < 2^32
    swap
    · obtain rfl := wide (by scalar_tac)
      exact ⟨_,_,rfl,fun _ => rfl,by simp only [Bool.false_eq_true,false_iff,not_and,forall_const]; exact fun _ => small,nofun⟩
    obtain ⟨v,rfl,is⟩ := fits (by scalar_tac)
    have rd := read_word file k
    split_ifs at rd with room
    swap
    · simp only [rd,bind_ok]; exact ⟨_,_,rfl,fun _ => rfl,by simp [room],nofun⟩
    obtain ⟨w,rd,_⟩ := rd
    obtain ⟨out,put,are⟩ := put32 file k v room
    simp only [rd,bind_ok,core.option.Option.is_none,Option.isNone,Bool.false_eq_true,ite_false,put]
    exact ⟨_,_,rfl,nofun,by simp only [room,true_and,forall_const,true_iff]; exact small,fun _ => by rw [are,is]⟩
  | false =>
    have rd := read64 file k
    simp only [Bool.false_eq_true,ite_false]
    split_ifs at rd with room
    swap
    · simp only [rd,bind_ok]; exact ⟨_,_,rfl,fun _ => rfl,by simp [room],nofun⟩
    obtain ⟨w,rd,_⟩ := rd
    obtain ⟨out,put,are⟩ := put64 file k value room
    simp only [rd,bind_ok,core.option.Option.is_none,Option.isNone,Bool.false_eq_true,ite_false,put]
    exact ⟨_,_,rfl,nofun,by simp [room],fun _ => are⟩

#print axioms local_links
#print axioms wrapping_links
#print axioms address_stored

end FastFields
