import DriverDomainMissing
import DriverMissingStrongDiagnostic

/-! A selected missing use on the extended commands. The selection and
binding obligations apply before the undefined check, even when no scan
can succeed. -/
namespace LinkReference.Equivalence.DriverGnuDomain.Strict
open CoreLink (Files)
open SystemLink SystemLink.Meaning SystemLink.Stages DriverMissingStrong

structure Missing (files : Files) (args : List String) (p : Selection) (a : Atom) (r : Reloc) : Prop where
  member : Extended files args
  asks : AsksSystemFor inv files args p
  site : RootUse p a r
  lacks : p.plan.lacks (p.link.key a.file r.symbol) = true

variable {files : Files} {args : List String} {p : Selection} {a : Atom} {r : Reloc}

theorem Missing.clash (h : Missing files args p a r) : ClashesFor inv files args :=
  .missing h.asks h.site.atom h.site.reloc h.site.real h.lacks

theorem Missing.meant (h : Missing files args p a r) : MeantFor inv files args :=
  .inr h.clash

theorem Missing.error (h : Missing files args p a r) {c : Chosen} {d : Table}
    (fit : c.Fits p) (track : Tracks p c d) {live} (kept : c.uses p ⊆ live) :
    ∃ i, d.lookup a.file r.symbol = some i ∧ i ∈ d.errors live :=
  diagnostic (evidence h.site fit h.lacks) track kept

/-- Transfer the strict diagnostic to a routed driver without assuming
Correct, a successful scan, or equivalence. A selection failure already
stops the pipeline. Otherwise the report must describe the selected rows. -/
theorem Missing.driver (h : Missing files args p a r)
    {i : Between} {calls : LinkRoutes.Calls i.types} {mix bald}
    (faith : ∀ fs xs, Extended fs xs → MeantFor inv fs xs → LinkRoutes.Faithful calls fs xs)
    (threads : LinkRoutes.Threads mix) (runs : DrivesFor calls inv mix Extended bald)
    (report : LinkRoutes.Program i.types → Chosen)
    (table : LinkRoutes.Program i.types → Table)
    (uses : LinkRoutes.Program i.types → List (Nat × Reloc))
    (select : ∀ fs xs q, Extended fs xs → AsksSystemFor inv fs xs q →
      ∀ x, LinkRoutes.Stage.inputs calls fs xs = some x →
        (report x).Fits q ∧ Tracks q (report x) (table x) ∧ (report x).uses q ⊆ uses x)
    (pass : ∀ x : LinkRoutes.Program i.types, calls.undefined x.settings x.files x.binding x.live = some () →
      (table x).errors (uses x) = []) :
    bald files args = none := by
  cases out : bald files args with
  | none => rfl
  | some b =>
    have ok := drives_some faith threads runs h.member h.meant out
    rw [DriverMissingStrong.refuses h.site h.lacks report table uses
      (select files args p h.member h.asks) pass] at ok
    cases ok

#print axioms Missing.meant
#print axioms Missing.error
#print axioms Missing.driver
end LinkReference.Equivalence.DriverGnuDomain.Strict
