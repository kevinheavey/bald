import DriverRefusalWeakNumber
import DriverRefusalWeakFresh

/-! Recover Carried.number from the translated stores. The external
copy compares only the slot cells and the file-global vector. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α ρ σ : Type} [SharedTypes.Foreign α]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α}
open bald_resolve_walk (hereOf)
open private occurrence from BindVisits
variable {b : Batch ρ p}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {before after : List (Assign.Global (σ := σ))} {base : Nat → Nat}

def Published (b : Batch ρ p) (base : Nat → Nat) : Prop :=
  ∀ sh, ∀ lt : sh < 16, ∃ ns, ∃ w : Std.U32, w.val = base sh ∧
    Numbers (b.job sh lt).inst (b.job sh lt).Inv ns w ∧
    ∀ (f : Nat) u here, p.files[f]? = some u → hereOf ns f = some here →
      here.first.val = u.file.first_global.val ∧
      p.binding.files[f]? = some (here.slots.val.map fun slot => slot.2 slot.1)

/-- Recover the slot for every place, including the unprovided ones.
The joined table bound excludes overflow in the rebased store. -/
theorem carry (ordered : Ordered b) (published : Published b base)
    (joined : Joined spell b.read base b.shown before) (few : before.length < 2^32)
    (size : p.binding.globals.length = after.length)
    (copy : ∀ (i : Nat) g u, after[i]? = some g → p.binding.globals[i]? = some u →
      u.def = last g.def ∧ u.rank = g.rank ∧ u.strong = g.strong ∧ Spells u (spell g.name)) :
    Carried spell after b.inputs b.on base p.files p.binding := by
  refine ⟨size,copy,?_⟩
  intro sh lt q place u file
  obtain ⟨ns,w,wv,cb,slots⟩ := published sh lt
  obtain ⟨here,_,s,_,where_,n⟩ := numbered (b.job sh lt) cb place
  obtain ⟨first,row⟩ := slots _ _ _ file where_
  have external : u.file.first_global.val ≤ ((b.on sh).at_ q.1 q.2).symbol.val := by
    obtain ⟨f,mem,spot⟩ := List.mem_flatMap.mp place
    have valid := List.mem_range.mp mem
    obtain ⟨eq,z,hz,nz,_⟩ := occurrence (b.occurs sh lt) valid spot
    rw [← eq] at valid hz
    obtain ⟨_,_,hu,reads,_⟩ := b.rows lt valid (List.getElem?_eq_getElem valid)
    cases Option.some.inj (hu.symm.trans file)
    exact Nat.le_of_not_gt fun h => nz ((reads.globals (ordered _ valid) _ z hz).mpr h)
  obtain ⟨_,steps⟩ := (b.job sh lt).reached.steps
  rcases steps (nameAt (b.on sh) q) with ⟨no,_⟩ | ⟨h,_,_,hg,_⟩
  · exact absurd rfl (no _ place)
  obtain ⟨_,found,_⟩ := joined.placed _ _ _ hg
  have bound := lt_trans (List.getElem?_eq_some_iff.mp found).1 few
  have slot := n.place
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact first.le.trans external)] at slot
  change here.slots.val[((b.on sh).at_ q.1 q.2).symbol.val - here.first.val]? = some s at slot
  rw [first] at slot
  refine ⟨external,_,s.2 s.1,row,by rw [List.getElem?_map,slot]; rfl,?_⟩
  change (s.2 s.1).bv.toNat = _
  rw [n.stored,BitVec.toNat_add]
  exact (Nat.mod_eq_of_lt (show w.val + nameAt (b.on sh) q < 2^32 by rw [wv]; exact bound)).trans
    (by rw [wv])

#print axioms carry
end LinkReference.Equivalence.DriverRefusalWeak
