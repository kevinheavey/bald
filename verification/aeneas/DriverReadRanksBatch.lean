import DriverReadRanksWorker
import DriverInputGroupsRanks

/-! open_groups (crates/bald-input/src/lib.rs:148,187) scans once with
after=None and gives the worker (&inputs[index], &ranks[index]). The
two slices need not have distinct values at distinct input positions. -/
open Aeneas Aeneas.Std Result ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionRoot DriverProductionRoot.Bald
open DriverReadJoin DriverGnuDomain
open DirectInputOrder (Index)
open Groups (InputsOf)
open bald_input_rank (scan_ranks)

variable {σ τ ρ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]
  [bald_input_rank.Foreign ρ] [Calls σ] (c : Context σ τ)
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i τ))
  {disk : CoreLink.Files} {paths : List String} {strip : Bool}

/-- Each call uses the actual borrowed input. Its output is the very
entry opened by ProductionRoot and projected by its parse field. -/
def At (disk : CoreLink.Files) (paths : List String) (xs : InputsOf ρ)
    (rs : List Std.U32) (us : Inputs (BaldStage.Parsed τ)) (j : Index paths) : Prop :=
  ∃ a rank b u, xs.val[j.val]? = some a ∧ rs[j.val]? = some rank ∧
    rank.val = 1024 * (j.val + 1) ∧ rank.val ≤ 65536 ∧
    disk.read (paths.get j) = some b ∧ us[j.val]? = some ⟨paths.get j,b,u⟩ ∧
    Written c rank (paths.get j) b u ∧ u.file.origin.rank = rank ∧
    (∀ time, one c disk time j a rank = some ⟨paths.get j,b,u⟩) ∧
    (production (source (reader c rs) (command settings)) tail).parse
      ⟨paths.get j,b,u⟩ = some u

structure Ordered (disk : CoreLink.Files) (strip : Bool) (paths : List String)
    (xs : InputsOf ρ) (rs : List Std.U32) (us : Inputs (BaldStage.Parsed τ)) : Prop where
  scan : ∃ v, scan_ranks xs 0#u32 = ok v ∧ v.val = rs
  size : rs.length = paths.length
  batch : Batch (reader c rs) (command settings) i disk
    (settings (DriverStripParity.state strip paths)) paths us
  opened : (production (source (reader c rs) (command settings)) tail).openInputs disk
    (argv strip paths) = some (settings (DriverStripParity.state strip paths),us)
  parsed : us.mapM (production (source (reader c rs) (command settings)) tail).parse =
    some (us.map Raw.object)
  each : ∀ j, At c settings i tail disk paths xs rs us j
  live : ∀ {β : Type} (load : bald_output_apply_types.bald_input_types.ObjectFile (σ := τ) → β)
    (mask : Slice Bool), paths.length = mask.val.length →
      Traversed (reader c rs) (command settings) i tail load us mask

/-- The rank sequence depends on occurrence order alone. -/
theorem rankList {xs : InputsOf ρ} {rs us}
    (done : Ordered c settings i tail disk strip paths xs rs us) :
    us.map (fun x => x.object.file.origin.rank.val) =
      (List.range paths.length).map (fun j => 1024 * (j + 1)) := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_map,List.length_range,← done.batch.names,List.length_map]
  intro j h k
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  have bound : j < paths.length := by simpa using k
  obtain ⟨_,r,_,u,_,_,value,_,_,here,_,rank,_,_⟩ := done.each ⟨j,bound⟩
  change us[j]? = some _ at here
  rw [List.getElem?_eq_getElem (show j < us.length by simpa using h)] at here
  rw [Option.some.inj here]
  exact (congrArg UScalar.val rank).trans value

variable [Quiet σ] [QuietTables σ] [QuietClasses σ]

theorem ordered (laws : Contracts (reader c [])) (raw : Domain disk (argv strip paths))
    (ready : DriverReadJoin.Ready disk paths) (xs : InputsOf ρ)
    (args : List.Forall₂ (fun a p => (∃ h, a.kind = .File (.Borrowed (toStr p h))) ∧
      a.group = 0#u32) xs.val paths) :
    ∃ rs us, Ordered c settings i tail disk strip paths xs rs us := by
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp args
  have plain : ∀ a ∈ xs.val, a.group = 0#u32 := by
    intro a m
    obtain ⟨j,h,rfl⟩ := List.getElem_of_mem m
    exact (each j h (by omega)).2
  obtain ⟨v,scan,size,ranks⟩ := Groups.ranks raw xs len plain
  have contract : Contracts (reader c v.val) :=
    ⟨laws.wide,laws.gnu,laws.layouts,laws.relas,laws.ids,laws.blames⟩
  obtain ⟨us,batch,opened,_,parsed,live⟩ :=
    DriverReadJoin.gnu settings _ contract i tail raw ready
  refine ⟨v.val,us,⟨_,scan,rfl⟩,size,batch,opened,parsed,?_,live⟩
  intro j
  have bound : j.val < xs.val.length := by rw [len]; exact j.isLt
  obtain ⟨rank,slot,value,small⟩ := ranks j
  obtain ⟨b,f,u,read,good,row,got⟩ := batch.each j.val j.isLt
  have out := written c laws good slot got
  refine ⟨_,rank,b,u,List.getElem?_eq_getElem bound,slot,value,small,read,row,out,?_,?_,rfl⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,stage,_⟩ := got
    rw [stage]
    dsimp only [reader,stamp]
    rw [slot]
    rfl
  · intro time
    exact one_ok c time j _ (each j.val bound j.isLt).1 read out

#print axioms rankList
#print axioms ordered
end LinkReference.Equivalence.DriverReadRanks
