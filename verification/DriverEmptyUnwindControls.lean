import DriverEmptyUnwindInstall

namespace LinkReference.Equivalence.DriverEmptyUnwind.Controls
open LinkRoutes DriverJobJoin DriverProductionObserve.WriterShortcut

private def fields : Fields Unit Unit Nat := ⟨none,none,none,none⟩
private def callbacks : CallsAt Unit ByteArray Nat Unit :=
  ⟨id,fun _ b => (.error 7,b.push 42),id⟩

/-- Even an error after a content write does not issue an unwind job. -/
theorem skipped (serial : Bool) (b : ByteArray) :
    scheduled (execute fields serial callbacks () b) (fun _ => none) = some [] ∧
    execute fields serial callbacks () b =
      some (shortcut,.returned ((.error 7,.ok ()),b.push 42)) := by
  rw [write_sections _ _ _ _ _ rfl rfl rfl rfl]
  exact ⟨rfl,rfl⟩

/-- No payload change, yet two in-bounds operations and a completion.
Their target is restored even when the first store changed it. -/
def restore : Stores := [(0,42),(0,0)]

theorem sameBytes :
    write (zeros 1) restore = zeros 1 ∧ restore ≠ [] ∧
    DriverFreshZeros.Bounded 1 [restore] ∧
    history 2 (ordered (jobs [[],[],restore,[],[]])) =
      [some (0,42),some (0,0),none] := by
  refine ⟨rfl,by decide,?_,rfl⟩
  simp [DriverFreshZeros.Bounded,restore]
  rintro _ _ (⟨h,_⟩ | ⟨h,_⟩) <;> exact h

/-- A referenced label allocates a section despite zero frame size.
On either join a missing observation stays missing. -/
theorem label (checked serial : Bool) :
    (attach checked none false 0).bind (fun ids => deliver ids (some true) (fun _ => 7)) =
      some (some 7,none) ∧
    let run := execute {fields with eh_sec := some 7} serial callbacks () (zeros 1)
    scheduled run (fun _ => none) = none ∧
    scheduled run (fun _ => some restore) = some restore := by
  rw [attached]
  refine ⟨rfl,?_⟩
  exact ⟨cut _ (.inr (.inr (.inr (by decide)))),cut _ (.inr (.inr (.inr (by decide))))⟩

theorem outside (checked : Bool) :
    attach (S := Nat) checked none false 1 = none ∧
    attach (S := Nat) checked none true 0 = none ∧
    attach (S := Nat) checked (some 0) false 0 = none ∧
    deliver (none,none) none (fun _ => 7) = none := by
  cases checked <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem missingReturn : joined (jobs [[],[],[],[],[]])
    [(0,none),(1,none),(3,none),(4,none)] = false := by decide +kernel

#print axioms sameBytes
#print axioms skipped
#print axioms label
#print axioms outside
#print axioms missingReturn
end LinkReference.Equivalence.DriverEmptyUnwind.Controls
