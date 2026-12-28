import DriverRefusalWorkWalk
import DriverRefusalWorkIds

/-! Exhaust the final vector via assignment numbers and actual input
occurrences. Losing the synthetic rows here would invalidate the argument. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWork
open DriverProductionRefusal DriverDiagClosed DriverRefusalWeak
open bald_undefined_diagnose DriverDiagLive DriverPositiveDiag
open bald_input_types (GlobalId)
open bald_resolve_assign (At Three)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ} {b : Batch ρ p}

private theorem distinct {f i k sym g} (okAt : DriverRefusalWeak.Retained p j f i)
    (o : Occurs j.res j.args k sym) (file : o.file = f) (index : o.index.val = i)
    (hit : j.res.globals.val[(show Std.U32 from k).val]? = some g) (rank : g.rank = 0#u8) :
    False := by
  obtain ⟨id,_,q,qf,qi,⟨y,here,three,_⟩,_⟩ := okAt
  have sameFile := file.trans qf.symm
  have sameIndex := index.trans qi.symm
  have sameObj : o.obj = q.obj := Option.some.inj (o.atFile.symm.trans (by rw [sameFile];exact q.atFile))
  have sameRow : o.row = q.row := Option.some.inj (o.atRow.symm.trans (by rw [sameFile];exact q.atRow))
  have eq : k = id := Option.some.inj (o.maps.symm.trans (by rw [sameRow,sameIndex,sameObj];exact q.maps))
  subst id
  cases Option.some.inj (here.symm.trans hit)
  exact absurd (rank.symm.trans three) (by decide)

/-- Only the actual missing-row lookup can have rank zero. The other
input occurrences resolve to rank three, as do the image bounds. -/
theorem uniqueZero (x : Pair b) (t : DriverRefusalWeak.Tables σ b j)
    (routed : ∀ sh n h, b.shown sh n = some h → sh < 16)
    {k : Nat} {g} (here : j.res.globals.val[k]? = some g) (zero : g.rank = 0#u8) :
    t.look t.initial missingRow.name = some k := by
  have small := (List.getElem?_eq_some_iff.mp here).1
  rw [t.same.size,t.carried.size] at small
  let id : GlobalId := ⟨BitVec.ofNat 32 k⟩
  have num : (show Std.U32 from id).val = k := by
    change (BitVec.ofNat 32 k).toNat = k
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small.trans t.room)]
  rw [← num] at here ⊢
  rcases t.sources routed here with ⟨u,_,slot,_,_,_,rank⟩ | ⟨_,⟨o⟩⟩
  · obtain ⟨_,atB,level,_⟩ := t.same.globals _ _ here
    cases Option.some.inj (atB.symm.trans slot)
    exact absurd (rank.symm.trans (level.trans zero)) (by decide)
  obtain ⟨z,row,_,_,lookup⟩ := t.origin x.ordered o
  obtain ⟨entry,provider⟩ := x.retains t
  rcases x.all _ _ z row with ⟨a,i,rfl⟩ | ⟨_,_,rfl⟩ | ⟨a,i,rfl⟩
  · exact False.elim (distinct entry o a i here zero)
  · exact lookup
  · exact False.elim (distinct provider o a i here zero)

def FinalCopy (after : List (Assign.Global (σ := σ))) (j : Job δ) : Prop :=
  ∀ (k : Nat) g y, after[k]? = some g → j.res.globals.val[k]? = some y →
    y.visibility = g.visibility ∧ (y.lost_copy = .None ↔ g.lost_copy = .None)

theorem ordinary (x : Pair b) (t : DriverRefusalWeak.Tables σ b j) (init : Starts b)
    (copy : Copies b t.base t.before) (final : FinalCopy t.after j)
    (routed : ∀ sh n h, b.shown sh n = some h → sh < 16)
    (stays : ∀ n g, Short n → ¬ Three n → At t.look t.initial t.before n = some g →
      g.visibility = 0#u8 → g.lost_copy = .None →
      ∃ h, At t.look t.final t.after n = some h ∧ h.visibility = 0#u8 ∧ h.lost_copy = .None)
    (k : Nat) g (here : j.res.globals.val[k]? = some g) (loud : ¬ Quiet g) :
    g.visibility = 0#u8 ∧ g.lost_copy = .None ∧
      ∀ (i : Nat) y, j.res.globals.val[i]? = some y → ¬ Quiet y → i = k := by
  have lookup := uniqueZero x t routed here (by by_contra nz; exact loud (fun h => False.elim (nz h)))
  obtain ⟨a,atA,named⟩ := (t.tabled _ _).mp lookup
  obtain ⟨vis,clean⟩ := beforeFields x t init copy atA named
  obtain ⟨h,atH,visible,kept⟩ := stays _ a short.1 short.2 (by rw [At,lookup];exact atA) vis clean
  rw [At,t.done.numbers _ _ lookup,Option.bind_some] at atH
  obtain ⟨v,l⟩ := final _ _ _ atH here
  refine ⟨v.trans visible,l.mpr kept,?_⟩
  intro i y found other
  have num := uniqueZero x t routed found (by by_contra nz; exact other (fun h => False.elim (nz h)))
  exact Option.some.inj (num.symm.trans lookup)

#print axioms uniqueZero
#print axioms ordinary
end LinkReference.Equivalence.DriverRefusalWork
