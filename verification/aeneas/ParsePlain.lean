import ObjectParses

/-! Plain GNU objects bypass all six foreign obligations of QuietContents.
The separate relocation path still uses Quiet.stream and Blames. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open LinkReference.Equivalence (Malformed Unfit)
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

theorem plain_accepts [QuietTables σ] [QuietClasses σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (blames : Blames σ)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (clear : plainSections (bytes d.val) f = true)
    (sound : ¬Malformed (bytes d.val) f) :
    ∃ o, object_file (σ := σ) par storage nm d options = ok (.Ok o) := by
  have short : d.val.length < 4294967295 := by
    refine Nat.lt_of_not_le fun huge => sound (.huge ?_)
    rw [bytes_size]
    exact huge
  obtain ⟨r,run⟩ := object_returns_of_sections layouts relas_ ids_ gnu gnu_ short roomy full ok_
    (fun mark => sound (.marked (.inr mark))) (.inr clear)
  cases r with
  | Ok o => exact ⟨o,run⟩
  | Err e => exact (sound (object_refuses layouts relas_ gnu gnu_ roomy blames ok_ run)).elim

/-- The completeness disjunction at the object_file boundary, before the
caller assigns an origin. No successful read or well-formedness premise.
On a 64-bit host the malformed size cutoff also bounds the parser's products. -/
theorem plain_complete [QuietTables σ] [QuietClasses σ] (wide : System.Platform.numBits = 64)
    (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    (ids_ : Ids σ) (blames : Blames σ) {par storage options} {nm : Str} {d : Slice Std.U8}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (keyless : options.cache_key = none)
    (plain : ∀ f, readInfoAs 8 1 (bytes d.val) = .ok f → plainSections (bytes d.val) f = true) :
    (∃ o, object_file (σ := σ) par storage nm d options = ok (.Ok o)) ∨ Unfit (bytes d.val) := by
  by_cases bad : Unfit (bytes d.val)
  · exact .inr bad
  unfold Unfit at bad
  obtain ⟨f,notAll⟩ := not_forall.mp bad
  obtain ⟨read,sound⟩ := Classical.not_imp.mp notAll
  have small : d.val.length ≤ 4294967295 := by
    by_contra big
    exact sound (.huge (by rw [bytes_size]; omega))
  have roomy : d.val.length * d.val.length ≤ Std.Usize.max :=
    (Nat.mul_le_mul small small).trans (by simp [Std.Usize.max,Std.Usize.numBits,wide])
  exact .inl (plain_accepts layouts relas_ ids_ gnu gnu_ roomy (fun asked there => keyless_rows keyless asked there)
    blames read (plain f read) sound)

#print axioms plain_complete
#print axioms plain_accepts
end bald_input_parse
