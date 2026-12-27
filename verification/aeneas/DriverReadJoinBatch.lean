import DriverReadJoin

/-! Keep the original disk, ld.bfd invocation and ordered path list through
expansion, origin assignment and the eager projection. A duplicate path
uses its own operand index. -/
open Aeneas Aeneas.Std Result ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadJoin
open DriverProductionRoot DriverProductionRoot.Bald
open DriverGnuDomain (argv inv)
open DriverProductionMaterialize (kept loaded pairs number pushLive)
open CoreLink (Files)
open BaldStage (Parsed Inner)

/-- One raw reference observation per occurrence, before execution. -/
def Ready (disk : Files) (paths : List String) : Prop :=
  ∀ n (h : n < paths.length), ∃ b f, disk.read paths[n] = some b ∧ Eligible paths[n] b f

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ] [Calls σ]
  (r : Reader σ τ) (cmd : Command) (i : Inner)
  {disk : Files} {paths : List String} {x : BaldStage.Settings} {strip : Bool}

/-- The inputs before binding, with execution evidence for each occurrence. -/
structure Batch (disk : Files) (x : BaldStage.Settings) (paths : List String)
    (us : Inputs (Parsed τ)) : Prop where
  run : expand (front i (source r cmd)) disk x paths = some us
  names : us.map Raw.path = paths
  diskBytes : paths.mapM disk.read = some (us.map Raw.bytes)
  reading : BaldStage.SameReading (us.map Raw.object) (us.map Raw.bytes)
  each : ∀ n (h : n < paths.length), ∃ b f u, disk.read paths[n] = some b ∧
    Eligible paths[n] b f ∧ us[n]? = some ⟨paths[n],b,u⟩ ∧ Delivered r n paths[n] b f u

variable [Quiet σ] [QuietTables σ] [QuietClasses σ]

theorem batch (laws : Contracts r) (ready : Ready disk paths) (x : BaldStage.Settings) :
    ∃ us, Batch r cmd i disk x paths us := by
  let fr := front i (source r cmd)
  have one (n : Nat) (h : n < paths.length) :
      ∃ b f u, disk.read paths[n] = some b ∧ Eligible paths[n] b f ∧
        fr.eager x n paths[n] b = some u ∧ Delivered r n paths[n] b f u := by
    obtain ⟨b,f,at_,good⟩ := ready n h
    obtain ⟨u,call,given⟩ := direct r laws n good
    refine ⟨b,f,_,at_,good,?_,given⟩
    change (parse r paths[n] b).map (stamp r.origin n) = _
    rw [call]; rfl
  obtain ⟨us,run,names⟩ := DirectInputOrder.expansion Raw.path (worker fr disk x paths)
    (List.finRange paths.length) List.mem_finRange (by
      intro j
      obtain ⟨b,_,u,d,_,call,_⟩ := one j.val j.isLt
      exact ⟨⟨paths.get j,b,u⟩,by simp [worker,List.get_eq_getElem,d,call],rfl⟩)
  rw [scheduled fr disk x paths _ List.mem_finRange] at run
  obtain ⟨len,at_⟩ := expand_iff.mp run
  have each : ∀ n (h : n < paths.length), ∃ b f u, disk.read paths[n] = some b ∧
      Eligible paths[n] b f ∧ us[n]? = some ⟨paths[n],b,u⟩ ∧ Delivered r n paths[n] b f u := by
    intro n h
    obtain ⟨b,f,u,d,good,call,given⟩ := one n h
    obtain ⟨b',u',d',call',row⟩ := at_ n h
    cases Option.some.inj (d.symm.trans d')
    cases Option.some.inj (call.symm.trans call')
    exact ⟨_,_,_,d,good,row,given⟩
  refine ⟨us,run,names,diskBytes run,?_,each⟩
  erw [BaldStage.SameReading,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro u mem f read
  obtain ⟨n,h⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp h).1
  erw [len] at bound
  obtain ⟨b,g,a,_,good,row,given⟩ := each n bound
  cases Option.some.inj (row.symm.trans h)
  cases Except.ok.inj (good.2.1.symm.trans read)
  exact given.1

/-- The actual production parse field projects exactly the objects kept by
the translated iterator adapters. load is the external eager constructor. -/
def Traversed {β : Type} (tail : LinkRoutes.Calls (Types i τ))
    (load : bald_output_apply_types.bald_input_types.ObjectFile (σ := τ) → β)
    (us : Inputs (Parsed τ)) (live : Slice Bool) : Prop :=
  ∃ fits : (((us.map Raw.object).map Parsed.file).map load).length ≤ Std.Usize.max,
    let v := alloc.vec.Vec.from (((us.map Raw.object).map Parsed.file).map load) fits
    let work := kept us live.val
    let objects := (kept (us.map Raw.object) live.val).unzip.2
    ∃ rows, IteratorStream.Reads (core.iter.traits.iterator.IteratorEnumerate (pairs β)).next
        ⟨⟨v,⟨live,0⟩⟩,0#usize⟩ rows ∧ rows.length = us.length ∧
      ∀ cap, ∃ out, rows.foldlM pushLive (alloc.vec.Vec.with_capacity _ cap) = ok out ∧
        (out.val.map number).unzip.1 = work.unzip.1 ∧
        (out.val.map number).unzip.2 = (objects.map Parsed.file).map load ∧
        work.unzip.2.mapM (production (source r cmd) tail).parse = some objects

def Success (tail : LinkRoutes.Calls (Types i τ)) (disk : Files) (strip : Bool)
    (paths : List String) (x : BaldStage.Settings) : Prop :=
    ∃ us, Batch r cmd i disk x paths us ∧
      (production (source r cmd) tail).openInputs disk (argv strip paths) = some (x,us) ∧
      LinkRoutes.Ideal.objects (production (source r cmd) tail) disk (argv strip paths) =
        some (us.map Raw.object) ∧
      us.mapM (production (source r cmd) tail).parse = some (us.map Raw.object) ∧
      ∀ {β : Type} (load : bald_output_apply_types.bald_input_types.ObjectFile (σ := τ) → β)
        (live : Slice Bool), paths.length = live.val.length → Traversed r cmd i tail load us live

theorem joined (laws : Contracts r) (tail : LinkRoutes.Calls (Types i τ))
    (command : cmd inv disk (argv strip paths) = some (x,paths)) (ready : Ready disk paths) :
    Success r cmd i tail disk strip paths x := by
  obtain ⟨us,built⟩ := batch r cmd i laws ready x
  have first : (front i (source r cmd)).command disk (argv strip paths) = some (x,paths) := command
  refine ⟨us,built,?_,?_,materialized _ _ _,?_⟩
  · rw [production,opened _ _ first,built.run]; rfl
  · rw [production,objects _ _ first,built.run]; rfl
  · intro β load live size
    have same := (expand_iff.mp built.run).1.trans size
    have fits : (((us.map Raw.object).map Parsed.file).map load).length ≤ Std.Usize.max := by
      simp only [List.length_map]
      exact same.le.trans live.property
    exact ⟨fits,DriverProductionMaterialize.loaded (production (source r cmd) tail) Raw.object Parsed.file load us live same fits⟩

#print axioms batch
#print axioms joined
end LinkReference.Equivalence.DriverReadJoin
