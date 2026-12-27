import DriverReadJoin

/-! Changing the origin of the parser object leaves the actual loaded
lookup successful, including empty slots beside deferred relocations. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionCarry
open Relr.Elf.Objects (readInfoAs)

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ] [Calls σ]

def Lookup (a : bald_input_types.ObjectFile (σ := σ)) (u : BaldStage.Parsed τ) : Prop :=
  ∀ (i : Std.Usize) x, a.sections.val[i.val]? = some x → Loaded x →
    ∃ t, bald_input_types.ObjectFile.relas_for a i = ok (.Ok t) ∧
      bald_input_relocations.RelaTables.get a.relas i = ok t ∧
      u.rows i.val = (entries t).map rela ∧
      ∀ k : Std.Usize, bald_output_apply_types.bald_reloc_records.Relocations.get
        (table t) k = ok (u.rows i.val)[k.val]?

theorem afterWrite (layouts : Layouts σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    {u : BaldStage.Parsed τ} (before : Lookup a u) (origin : bald_input_origin.Origin) :
    let b := { a with origin }
    Lookup b u ∧ Beside b u.rows := by
  obtain ⟨_,_,_,o,⟨p,relocs,_,isLazy⟩,_⟩ := object_run layouts gnu run read
  have tables_ := LinkObjects.tables read
  have few : a.sections.val.length < 2^32 := by
    rw [← o.repaired.length_eq,(rows_agree o.headers tables_).1]
    exact tables_.2.1
  obtain ⟨_,_,_,_,_,later,_⟩ := reader_ok validation few (fun none_ j y at_ is => by
    have := o.seen.rows none_ j y (List.getElem?_eq_some_iff.mp at_).1 at_
    unfold IsTable at is
    omega) relocs
  let b := { a with origin }
  have after : Lookup b u := by
    intro i x here loaded
    obtain ⟨t,_,slot,rows,get⟩ := before i x here loaded
    exact ⟨t,loaded_lookup (a := b) (by dsimp only [b]; rw [isLazy]; exact later)
      here loaded slot,slot,rows,get⟩
  refine ⟨after,?_⟩
  intro i x here loaded
  obtain ⟨t,call,_,rows,_⟩ := after i x here loaded
  exact ⟨t,call,fun l h => by rw [(listed t l).mp h,rows]⟩

#print axioms afterWrite
end LinkReference.Equivalence.DriverReadRanks
