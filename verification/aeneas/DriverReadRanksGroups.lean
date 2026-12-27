import DriverReadRanksBatch
import DriverInputGroups

/-! Tie the scheduled group worker to the root objects. The direct
normal-control cut and its external scheduler hypotheses are those of
DriverInputGroups. At bald-input/src/lib.rs:401 the slot can be reused
by place, but every prefix of these One groups has zero rank shift. -/
open Aeneas Aeneas.Std Result ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionRoot DriverProductionRoot.Bald
open DriverReadJoin DriverGnuDomain Scheduler
open DirectInputOrder (Index)
open Groups (InputsOf)
open Aeneas.Control (Returns)
open Control_bald_input (fn_groups)

variable {σ τ ρ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]
  [bald_input_rank.Foreign ρ] [Calls σ] (c : Context σ τ)
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i τ))
  {disk : CoreLink.Files} {paths : List String} {strip : Bool}

abbrev Group (τ : Type) [bald_output_apply_types.Foreign τ] :=
  Except Unit (Raw (BaldStage.Parsed τ))

def call (disk : CoreLink.Files) (time : Index paths → Time) (j : Index paths)
    (a : bald_input_rank.bald_args_common.Input (σ := ρ)) (r : Std.U32) : Group τ :=
  match one c disk time j a r with
  | some u => .ok u
  | none => .error ()

variable [Quiet σ] [QuietTables σ] [QuietClasses σ]

theorem groups (laws : Contracts (reader c [])) (raw : Domain disk (argv strip paths))
    (ready : DriverReadJoin.Ready disk paths) (xs : InputsOf ρ) (args : List.Forall₂ Groups.ordinary xs.val paths)
    (time : Index paths → Time) {early : List (Index paths)} {writes n panic}
    (run : Run (jobs early) writes n panic) (join : Joined (jobs early).length n panic)
    (rhs : Nat → String → Group τ) :
    ∃ rs us, Ordered c settings i tail disk strip paths xs rs us ∧
      ∃ size : rs.length = paths.length,
        let gs := us.map (Except.ok (ε := Unit))
        drain (fun j => some (Groups.indexed xs args.length_eq rs size (call c disk time) j))
          writes = some (gs.map some) ∧
        (∃ words, List.Forall₂ (fun g word => Returns fn_groups (Groups.row (Groups.isOne g)) word)
            gs words ∧
          (∀ k, (words.take k).foldlM Groups.update none = some none) ∧
          (gs.zip words).zipIdx.map (fun ((g,word),j) => Groups.replay (rhs j) g word) = gs) ∧
        ∀ k, k ≤ paths.length → ∃ t,
          (rs.take k).foldlM Groups.record (⟨0#u32,0#u32,none⟩,[]) =
            ok (t,List.replicate k (some 0#u32)) ∧ t.shift = 0#u32 := by
  obtain ⟨rs,us,done⟩ := ordered c settings i tail laws raw ready xs (by
    obtain ⟨len,each⟩ := List.forall₂_iff_get.mp args
    refine List.forall₂_iff_get.mpr ⟨len,?_⟩
    intro j h k
    exact ⟨(each j h k).1,(each j h k).2.2.2.2.2⟩)
  obtain ⟨v,scan,size,gs,drain_,len,byIndex,⟨words,normal,same⟩,prefixes⟩ :=
    Groups.handoff raw xs args (call c disk time) run join rhs
  obtain ⟨v',scan',rfl⟩ := done.scan
  rw [scan] at scan'
  cases ParseRun.same scan'
  have count := len.trans args.length_eq
  have identical : gs = us.map (Except.ok (ε := Unit)) := by
    apply List.ext_getElem
    · rw [List.length_map,count,← done.batch.names,List.length_map]
    intro j h k
    let idx : Index paths := ⟨j,by omega⟩
    obtain ⟨a,r,atA,_,atR,_,_,entry⟩ := byIndex idx
    obtain ⟨a',r',b,u,atA',atR',_,_,_,here,_,_,result,_⟩ := done.each idx
    cases Option.some.inj (atA.symm.trans atA')
    cases Option.some.inj (atR.symm.trans atR')
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem h,← List.getElem?_eq_getElem k,List.getElem?_map]
    change gs[idx.val]? = Option.map _ us[idx.val]?
    rw [entry,here,call,result]
    rfl
  subst gs
  refine ⟨_,_,done,size,drain_,⟨words,normal,Groups.throughout normal,(same words normal).2⟩,?_⟩
  intro k hk
  obtain ⟨t,fold,zero,_⟩ := prefixes k (hk.trans_eq count.symm)
  exact ⟨t,fold,zero⟩

#print axioms groups
end LinkReference.Equivalence.DriverReadRanks
