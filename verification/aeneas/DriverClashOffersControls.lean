import DriverClashOffers
import DriverReadJoinSnapshots
import DriverInputGroupsRanks

/-! A nonempty direct batch with the actual two ungrouped scan ranks.
Use the same rank projection as DriverReadRanks.reader. An arbitrary
Reader.origin need not distinguish positions. -/
open Aeneas Aeneas.Std Result bald_input_parse ParseReturns
namespace LinkReference.Equivalence.DriverClashOffers
open DriverBoundPair (paths)
open DriverProductionRoot
open DriverBindTables (inner walk)
open DriverGnuDomain.Clash (files)
open DriverBindOrigins (Offer decoded)
open DriverReadJoin (sampleReader)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private inductive World where | unit
private instance : bald_input_rank.Foreign World := ⟨Unit⟩

private def arg (p : Str) : bald_input_rank.bald_args_common.Input (σ := World) :=
  ⟨.File (.Borrowed p),true,false,false,false,false,false,false,false,true,0#u32⟩

private def operands : Groups.InputsOf World :=
  (Array.make 2#usize [arg (toStr "a.o"),arg (toStr "b.o")]).to_slice

/-- Position zero has rank 1024 and position one has rank 2048.
Each rejects the other position's rank and the spelling g. -/
theorem stamped (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner) :
    ∃ rs, bald_input_rank.scan_ranks operands 0#u32 = ok rs ∧
    let r := sampleReader par (fun n o => {o with rank := rs.val[n]?.getD 0#u32})
    ∃ raw, ∃ us : Slice (DriverBindTables.Object Sample.World),
      DriverReadJoin.Batch r (DriverReadJoin.command settings) (inner i)
        files (config settings) paths raw ∧ us.val = raw.map Raw.object ∧
      ∀ n < paths.length, (∃ u, us.val[n]? = some u ∧ u.file.origin.rank.val = 1024 * (n+1) ∧
        u.file.origin.rank.val ≠ 1024 * (2-n)) ∧
        Offer (raw.map Raw.object) (decoded raw) (walk us) [102] n 1 ∧
        ¬ Offer (raw.map Raw.object) (decoded raw) (walk us) [103] n 1 := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  have plain : ∀ a ∈ operands.val, a.group = 0#u32 := by
    intro a h
    change a ∈ [arg (toStr "a.o"),arg (toStr "b.o")] at h
    simp at h
    rcases h with rfl | rfl <;> rfl
  obtain ⟨rs,scan,_,atRank⟩ := Groups.ranks domain operands rfl plain
  refine ⟨rs,scan,?_⟩
  intro r
  have laws : DriverReadJoin.Contracts r := DriverReadJoin.contracts wide par _
  obtain ⟨raw,us,read,val,both⟩ := prepared r laws settings i
  refine ⟨raw,us,read,val,fun n lt => ⟨?_,both n lt⟩⟩
  obtain ⟨rank,get,value,_⟩ := atRank ⟨n,lt⟩
  obtain ⟨_,_,v,_,_,_,_,_,slot,_⟩ := occurrence laws read val n lt
  refine ⟨Bald.stamp r.origin n v,by rw [val,List.getElem?_map,slot]; rfl,?_⟩
  change (rs.val[n]?.getD 0#u32).val = 1024 * (n+1) ∧ (rs.val[n]?.getD 0#u32).val ≠ 1024 * (2-n)
  change rs.val[n]? = some rank at get
  change rank.val = 1024 * (n+1) at value
  change n < 2 at lt
  simp only [get,Option.getD_some,value]
  interval_cases n <;> decide

#print axioms stamped
end LinkReference.Equivalence.DriverClashOffers
