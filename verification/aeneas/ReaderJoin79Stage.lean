import ReaderJoin79Model

/-! Specialize the parse and lookup fields of Stages. The remaining
stages are arbitrary. Only this selected input is in scope. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.ReaderJoin79
open DriverReadJoin DriverProductionRoot.Bald DriverProductionCarry
open bald_output_apply_types.bald_input_origin (Origin)
open Relr.Elf.Objects (readInfoAs)
open Model (World)
open scoped Model

noncomputable def stage (s : BaldStage.Stages (Kept World)) (par : bald_par.Par) (path : String)
    (keys : bald_input_name.NameHashKeys) : BaldStage.Stages (Kept World) :=
  { s with
    look := lookOf keys
    parse := fun (b,origin) =>
      let r := reader (σ := World) par Sample.storage origin
      (parse r path b).map (stamp r.origin 0) }

/-- The four fields of BaldStage.ParseClaim restricted to one pair.
On the eligible domain we prove the successful arm of completeness. -/
structure At (s : BaldStage.Stages (Kept World)) (b : ByteArray × Origin) : Prop where
  sound : ∀ u f, BaldStage.Unmarked b.1 → s.parse b = some u →
    readInfoAs 8 1 b.1 = .ok f → BaldStage.Reads u b.1 f
  indexed : ∀ u f, b.1.size < 2^32 → s.parse b = some u →
    readInfoAs 8 1 b.1 = .ok f → BaldStage.Indexed s.look u b.1 f
  origin : ∀ u, s.parse b = some u → u.file.origin = b.2
  complete : (s.parse b).isSome

theorem at_selected (wide : System.Platform.numBits = 64) (par : bald_par.Par) (origin : Origin)
    {disk : CoreLink.Files} {args : List String} {p : SystemLink.Meaning.Selection} {file : SystemLink.ObjectFile}
    (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0)
    (short : file.path.toByteArray.size ≤ Std.U32.max) (eligible : EligibleBytes file.bytes) :
    ∃ raw f u keys, Selected file raw f ∧
      Joined (reader (σ := World) par Sample.storage origin) file.path file.bytes origin f
        (SystemLink.ReaderFlags.note file.sections.toList) file.execStack file.flags u ∧
      KeysOf (σ := World) Sample.storage keys ∧ ∀ s,
        let t := stage s par file.path keys
        t.parse (file.bytes,origin) = some u ∧ At t (file.bytes,origin) := by
  have := Model.quiet
  have : QuietTables World := ⟨Sample.quiet_tables.slot⟩
  have : QuietClasses World := ⟨Sample.quiet_classes.hinter,Sample.quiet_classes.threads⟩
  obtain ⟨_,_,raw,f,u,sel,out⟩ := selected (Model.contracts wide par origin) Model.flags
    asks required chosen present short eligible
  obtain ⟨keys,hash,index⟩ := out.indexed
  refine ⟨raw,f,u,keys,sel,out,hash,fun s => ?_⟩
  let t := stage s par file.path keys
  have eq : t.parse (file.bytes,origin) = some u := out.success
  refine ⟨eq,⟨?_,?_,?_,?_⟩⟩
  · intro v g _ call old
    cases Option.some.inj (eq.symm.trans call)
    cases Except.ok.inj (sel.old.symm.trans old)
    exact out.delivered.1
  · intro v g _ call old
    cases Option.some.inj (eq.symm.trans call)
    cases Except.ok.inj (sel.old.symm.trans old)
    exact index
  · intro v call
    cases Option.some.inj (eq.symm.trans call)
    exact out.origin_eq
  · change (t.parse (file.bytes,origin)).isSome = true
    rw [eq]; rfl

#print axioms at_selected
end LinkReference.Equivalence.ReaderJoin79
