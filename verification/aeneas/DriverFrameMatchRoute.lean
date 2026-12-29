import DriverFrameRouteWalk
import DriverFrameMatchScan

namespace LinkReference.Equivalence.DriverFrameMatch
open DriverFrameStorage DriverFrameRoute SystemLink DriverGnuDomain
open LinkRoutes DriverProductionObserve DriverEmptyUnwind

variable {T : Types} {ε G P R U L D F S B E : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {b : T.Binding}
  {k : T.Classes} {live : Nat → Nat → Bool}
  {r : Sites T ε G P R U L} {d : U} {native : L}
  {plan : Layout c x us b k live} {m : WriterShortcut.Fields D F S}
  {site : FrameSite plan m} {t : Tail B E S}

/-- Placement evidence is for the edited table reborrowed at prepare_tail.
Size is the independent default/empty collection fact. The two conclusions
supply Output.frames and the writer guard respectively. Only the latter
uses FrameSite.copy. -/
theorem ordinary {disk args selection} {initial rows : Table} {ops : List (Index × Edit)}
    (ask : AsksSystemFor inv disk args selection)
    (files : ∀ file ∈ selection.link.source.files,
      Direct disk file.path ∧ disk.read file.path = some file.bytes)
    (made : Produced selection.link.source initial)
    (run : ops.foldlM edit initial = some rows)
    (js : List Index) (slow : Unit → Option Bool)
    (scan : site.referenced = referenced rows js slow)
    (h : Bridge r d site t) (assigned : r.layout d = .ok native)
    (empty : t.eh.size = 0)
    (base : ∀ body n, t.assign body (none,none) = some n → n = t.eh.base) :
    r.frames native = plan.frames ∧ m.eh_sec = none := by
  have absent := scan.trans (miss (final_table ask files made run).1 js slow)
  exact ⟨frames h assigned empty absent base,site.guard (h.size.trans empty) absent⟩

#print axioms ordinary
end LinkReference.Equivalence.DriverFrameMatch
