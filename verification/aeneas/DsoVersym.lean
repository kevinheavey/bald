import DsoVerdef

/-! `.gnu.version`: the version index of each symbol. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open Relr.Elf (number)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem in_context {α C F : Type} {ext : anyhow.context.ext.StdError anyhow.Error} {display : core.fmt.Display C}
    {f : core.ops.function.FnOnce F Unit C} {r : core.result.Result α anyhow.Error} {c v}
    (h : core.result.Result.Insts.AnyhowContext.with_context ext display f r c = ok (.Ok v)) : r = .Ok v := by
  unfold core.result.Result.Insts.AnyhowContext.with_context at h
  cases r <;> simp at h
  rw [h]

/-- The table has an entry for each two bytes of the section, and entry `i` is the number there. -/
theorem parse_versym_ok (host : Host σ) (half : Casts σ U16.Insts.BytemuckPodPod 2 fun l x => x.val = unsigned l)
    {nm : Str} {d : Slice Std.U8} {hs : Slice bald_elf_abi.Shdr} {o} (h : parse_versym (σ := σ) nm d hs = ok (.Ok o)) :
    match hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERSYM) with
    | none => o = none
    | some x => ∃ t, o = some t ∧ t.val.length * 2 = x.sh_size.val ∧ x.sh_offset.val + x.sh_size.val ≤ d.val.length ∧
        ∀ (i : Nat) (y : Std.U16), t.val[i]? = some y → y.val = number (bytes d.val) (x.sh_offset.val+2*i) 2 := by
  unfold parse_versym at h
  peel h with i iter
  peel h with p found
  obtain ⟨o',it⟩ := p
  have o_ := kind_found (kind := bald_elf_types.SHT_GNU_VERSYM) (fun a => rfl) iter found
  rw [← o_]
  cases o' with
  | none => cases same h; rfl
  | some x =>
    dsimp only at h ⊢
    peel h with i1 cast1
    skip h with stride
    peel h with b even
    need h with yes
    peel h with i2 cast2
    have i2_ : i2.val = 2 := by rw [← same cast2,widened64]; rfl
    peel h with i3 quot
    peel h with r fits
    peel h with r1 kept
    pass h with n e
    subst e
    obtain rfl := mapped kept
    have n_ := usize_ok fits
    peel h with r2 rows
    peel h with r3 kept2
    pass h with t e
    subst e
    obtain rfl := in_context kept2
    cases same h
    obtain ⟨len,table⟩ := cast_ok host half rows (by decide)
    obtain ⟨z,eq,times⟩ := UScalar.div_spec x.sh_size (y := i2) (by omega)
    rw [eq] at quot
    cases same quot
    have even : x.sh_size.val % 2 = 0 := by
      rw [yes] at even
      simp only [core.num.U64.is_multiple_of,UScalar.is_multiple_of] at even
      simpa using same even
    rw [i2_] at times
    have fits := table.fits
    refine ⟨t,rfl,by omega,by omega,fun i y here => ?_⟩
    have lt : i < t.val.length := (List.getElem?_eq_some_iff.mp here).choose
    have row := table.row i y here
    rw [row,LinkFields.number_unsigned _ _ _ (by omega),Nat.mul_comm 2 i]

#print axioms parse_versym_ok
end bald_dynamic.bald_dso_tables
