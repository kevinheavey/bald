import ReturnsObject

/-! The object parser accepts every object that the reference reads and that is
not malformed. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open LinkReference.Equivalence (Malformed)
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

/-- In GNU mode the parser gives a result for every file that the reference reads, unless it is malformed. -/
theorem object_accepts [QuietTables σ] [QuietClasses σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (texts : Texts σ) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {cache hs t key r c}, lookup_cache (σ := σ) cache hs t key = ok r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (rest : Rest storage nm d f) (blames : Blames σ d) (chunked : Chunked σ) (others : Others storage nm d f)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (sound : ¬Malformed (bytes d.val) f) :
    ∃ o, object_file (σ := σ) par storage nm d options = ok (.Ok o) := by
  have short : d.val.length < 4294967295 := by
    refine Nat.lt_of_not_le fun huge => sound (.huge ?_)
    rw [bytes_size]
    exact huge
  obtain ⟨r,run⟩ := object_returns layouts relas_ texts ids_ gnu gnu_ short roomy full others chunked ok_
  cases r with
  | Ok o => exact ⟨o,run⟩
  | Err e => exact (sound (object_refuses layouts relas_ texts gnu gnu_ roomy rest blames chunked ok_ run)).elim

#print axioms object_accepts
end bald_input_parse
