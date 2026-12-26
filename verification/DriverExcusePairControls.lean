import DriverExcusePair
import DriverExcusePairInput

/-! Check the exception at the raw driver boundary on both PC16 disks.
Neither the old linkage nor the old atoms are used to select these inputs. -/
namespace LinkReference.Equivalence.DriverExcusePair
open CoreLink LinkEvaluate DriverPositiveExample DriverAuditExcused
open DriverRouteEvidence.Witness (args j1 o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

both_targets
evaluated settled : Except String (SystemLink.Fate × Std.HashMap String Nat) :=
  SystemLink.settleNames o1 (inputs sym)
evaluated fate : SystemLink.Fate := PC.fateOf settled
evaluated index : Std.HashMap String Nat := PC.indexOf settled
evaluated trimmed : Except String (SystemLink.Fate × List SystemLink.Atom) :=
  SystemLink.trim (inputs sym) fate index
evaluated atoms : List SystemLink.Atom := PC.atomsOf trimmed

-- The direct-name index contains a partial traversal of grouped inputs.
-- None of the exception checks inspects this index.
noncomputable def direct : Std.HashSet Nat := .ofList (System.named (inputs sym) fate.link)
attribute [cbv_opaque] direct

noncomputable def program : SystemLink.Meaning.Selection :=
  ⟨fate.options,fate.link,atoms.toArray,direct,[]⟩

theorem programs : go (System.program j1) (disk sym) = .ok program := by
  have informs : System.informed j1 o1 (inputs sym) = .ok o1 := by
    unfold System.informed
    simp only [show (o1.lazy || j1.stacked) = true from by kernel_rfl,
      show j1.finish.loadedOnly = false from by kernel_rfl,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,ite_false]
    kernel_rfl
  have settles : SystemLink.settleNames o1 (inputs sym) = .ok (fate,index) := by
    rw [settled_is,← fate_is,← index_is]; rfl
  have trims : SystemLink.trim (inputs sym) fate index = .ok (fate,atoms) := by
    rw [trimmed_is,← atoms_is]; rfl
  unfold System.program
  simp only [go_bind,opens,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 (inputs sym)).bind _ = _
  rw [settles]
  change (SystemLink.trim (inputs sym) fate index).bind _ = _
  rw [trims]; rfl

theorem asked : AsksSystemFor (.driver "ld.bfd") (disk sym) args program := by
  refine .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) ?_ ?_
  · rw [show program.options = o1 from by kernel_rfl,PC.agreed_is]; rfl
  · have passed : System.passed (inputs sym) program = false := by
      unfold System.passed
      rw [show program.link.source.globals.toList.filter
        (fun g => g.strong && g.owner == .undefined) = [] from by kernel_rfl]
      simp
    have overtaken : System.overtaken program = false := by unfold program; decide_cbv
    have excluded : System.excluded program = false := by unfold program; decide_cbv
    unfold System.beyond
    rw [passed,overtaken,excluded]; rfl

theorem classification : Excused program ↔ narrow program = true := by
  have selected : program.link.source.files.toList.map (·.bytes) =
      [input sym,LinkShared.Run.two] := by kernel_rfl
  exact exact_iff (healthyPair selected (valid_sound (by decide +kernel)))
    (by unfold program; decide_cbv)

theorem row :
    (program.atoms.toList.flatMap fun a => a.data.relocs.toList.map fun r =>
      (a.file,a.data.index,r.offset,r.code,r.symbol,r.addend)) = [(0,1,3,13,sym.toNat,-4)] ∧
    fullWidth program = false := by
  exact ⟨by kernel_rfl,by unfold program; decide_cbv⟩

#print axioms asked
#print axioms classification
#print axioms row
end_targets

/-- Both PC16 commands reach a selection. Only the inter-file target
licenses refusal. In particular the second exclusion cannot be obtained
from a requirement that every field be at least four bytes wide. -/
theorem boundary :
    (∃ p, AsksSystemFor (.driver "ld.bfd") (disk 2) args p ∧
      p.link.place (p.link.key 0 2) = .inside 1 1 0 ∧ Excused p) ∧
    (∃ p, AsksSystemFor (.driver "ld.bfd") (disk 1) args p ∧
      p.link.place (p.link.key 0 1) = .inside 0 1 0 ∧
      fullWidth p = false ∧ ¬ Excused p) := by
  refine ⟨⟨_,Cross.asked,?_,Cross.classification.mpr ?_⟩,
    ⟨_,Same.asked,?_,Same.row.2,?_⟩⟩
  · kernel_rfl
  · unfold Cross.program; decide_cbv
  · kernel_rfl
  · rw [Same.classification]
    unfold Same.program; decide_cbv

#print axioms boundary
end LinkReference.Equivalence.DriverExcusePair
