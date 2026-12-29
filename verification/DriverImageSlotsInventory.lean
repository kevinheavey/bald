import DriverImageSlots

/-! Attach the zero-request path to the scan result actually passed to
shape. The generated scanner and GOT types stay parameters here so this
module also checks in the standalone build. -/
namespace LinkReference.Equivalence.DriverImageSlots
open SystemLink SystemLink.Meaning SystemLink.Stages DriverPositiveExample
open DriverProductionObserve
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Logical GOT words for the direct static route. No dispatch on an
unknown entry is needed when the table is empty. -/
def inventory {E : Type} (decode : E → SystemLink.Slot × SystemLink.Key) (entries : List E) : Slots :=
  { words := entries.foldl (fun words e => words.insert (decode e)) ({} : Std.HashSet (SystemLink.Slot × SystemLink.Key)) }

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D} (o : DriverProductionObserve.Output r p a d)

/-- The scan call in this particular layout round. -/
def scan := c.scan x (r.postObjects d) (r.postBinding d) o.plan.bin o.plan.refs c.first

/-- Transport the collector's empty inventory along allowed growth and
restrict its all-sections guarantee to actual base lookups. -/
theorem placed {extra} (allowed : PC.program.allows extra = true)
    (w : SystemLink.Meaning.Places) {changes : Section → Nat → Bool}
    (enough : ({} : Slots).Enough PC.program changes (fun _ => true))
    {E : Type} (decode : E → SystemLink.Slot × SystemLink.Key)
    {entries : List E} (empty : entries = []) :
    inventory decode entries = {} ∧
    (inventory decode entries).Enough (PC.program.grown extra) changes
      (fun s => w.base[s]?.isSome) := by
  rw [empty,restored allowed]
  exact ⟨rfl,fun atom mem _ => enough atom mem rfl⟩

#print axioms placed
end LinkReference.Equivalence.DriverImageSlots
