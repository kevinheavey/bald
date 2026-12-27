import DriverDataSplit

/-! Compute the reference scan and image on the opened inputs. These
addresses and fields precede writing, auditing and finishing a file. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataSplit
open LinkReference LinkObjects LinkPlan CoreLink LinkEvaluate
open DriverRouteEvidence.Witness (args o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

evaluated early_ : ResultOf Unit := SystemLink.early fate atoms
evaluated scanned : ResultOf SystemLink.Plan := SystemLink.Plan.scan fate.options fate.link atoms.toArray
noncomputable def planOf : ResultOf SystemLink.Plan → SystemLink.Plan
  | .ok p => p
  | .error _ => {options := o1,link := fate.link,atoms := #[]}
evaluated plan : SystemLink.Plan := planOf scanned
evaluated built : ResultOf SystemLink.Image := SystemLink.Image.build plan
noncomputable def image : SystemLink.Image := match built with
  | .ok x => x
  | .error _ => default

theorem prepares : SystemLink.prepare o1 inputs = .ok image := by
  have early : SystemLink.early fate atoms = .ok () := by rw [early__is]; rfl
  have scan : SystemLink.Plan.scan fate.options fate.link atoms.toArray = .ok plan := by
    rw [scanned_is,← plan_is]; rfl
  have build : SystemLink.Image.build plan = .ok image := by
    rw [built_is]; unfold image built; rfl
  have place : (o1.orphans == .refuse) = false := by kernel_rfl
  unfold SystemLink.prepare
  simp only [settles,trims,early,scan,build,place,bind,Except.bind,Bool.false_eq_true,ite_false,pure,Except.pure]

/-- The effective RIP is four bytes beyond the field. The displacement
0xffa reaches the second byte of .data, skipping the caller's byte. -/
def Placed (x : SystemLink.Image) : Prop :=
  x.plan.atoms = program.atoms ∧ x.plan.link = program.link ∧
  x.layout.atoms[0]? = some 0x401000 ∧
  x.layout.atoms[1]? = some 0x402000 ∧
  x.layout.atoms[4]? = some 0x402001 ∧
  x.layout.segments[1]? = some ⟨1,5,4096,0x401000,9,9,4096,0x401000⟩ ∧
  x.layout.segments[2]? = some ⟨1,6,8192,0x402000,2,2,4096,0x402000⟩ ∧
  x.fields.toList.map (fun f => (f.atom,f.addr,f.rule.width,f.value)) =
    [(0,0x401003,4,0xffa)] ∧
  x.fields.toList.map (fun f => (f.addr : Int) + f.rule.width + f.value) =
    [0x402001]

theorem placed : Placed image := by
  unfold Placed
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,by decide_cbv,by decide_cbv⟩

theorem witness : Domain files args ∧ AsksSystemFor inv files args program ∧
    ¬ Excused program ∧ CrossFile program ∧
    SystemLink.prepare o1 inputs = .ok image ∧ Placed image :=
  ⟨member,asks,unexcused,crossFile,prepares,placed⟩

#print axioms witness
end LinkReference.Equivalence.DriverGnuDomain.DataSplit
