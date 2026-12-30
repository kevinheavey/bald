import ReturnsObject

/-! The object parser accepts every object that the reference reads and that is
not malformed. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open LinkReference.Equivalence (Malformed Refusal refused_gnu)
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

omit [Quiet σ] in
/-- A link without a relink cache gets no rows from one. -/
theorem keyless_rows {options : ParseOptions (σ := σ)} (none_ : options.cache_key = none) {hs t r c} (asked : Asked options hs t r)
    (there : r.tables = some c) : (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length := by
  rw [asked.none none_] at there; cases there

/-- In both modes the parser gives a result for every file that the reference reads and that this mode does not refuse. In LLD mode this
is about files without versions in names, which LLD shortens. -/
theorem object_accepts_any [QuietTables σ] [QuietClasses σ] [QuietContents σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    {lld : Bool} (mode : options.lld = lld) (stored : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok lld)
    (named : lld = true → NoVersions σ d f)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (blames : Blames σ)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (sound : ¬Refusal lld (bytes d.val) f) :
    ∃ o, object_file (σ := σ) par storage nm d options = ok (.Ok o) := by
  have short : d.val.length < 4294967295 := by
    refine Nat.lt_of_not_le fun huge => sound (.malformed (.huge ?_))
    rw [bytes_size]
    exact huge
  obtain ⟨r,run⟩ := object_returns_any layouts relas_ ids_ mode stored named (fun _ s mem nine => sound (.malformed (.implicit mem nine)))
    short roomy full ok_ fun mark => sound (.malformed (.marked (.inr mark)))
  cases r with
  | Ok o => exact ⟨o,run⟩
  | Err e => exact (sound (object_refuses_any layouts relas_ mode stored named roomy blames ok_ run)).elim

/-- In GNU mode the parser gives a result for every file that the reference reads, unless it is malformed. -/
theorem object_accepts [QuietTables σ] [QuietClasses σ] [QuietContents σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (blames : Blames σ)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (sound : ¬Malformed (bytes d.val) f) :
    ∃ o, object_file (σ := σ) par storage nm d options = ok (.Ok o) :=
  object_accepts_any layouts relas_ ids_ gnu gnu_ nofun roomy full blames ok_ fun no => sound (refused_gnu.mp no)

#print axioms object_accepts
#print axioms object_accepts_any
end bald_input_parse
