import DriverEmptyUnwindLayout

/-! Compare the whole shape observed by Output.frames. In prepare_tail the
frame record is taken out and restored after the other sections settle.
Assignment copies both IDs and replaces the base (bald-layout-assign-sections).
Keep every other field, including the wide hint, in the opaque payload E.
The no-script path needs the same base. A skipped writer cannot establish it. -/
namespace LinkReference.Equivalence.DriverFrameMatch
open LinkRoutes DriverProductionObserve DriverEmptyUnwind

structure Record (E : Type) where
  size : UInt64
  base : UInt64
  data : E
  deriving DecidableEq

structure Returned (B E S : Type) where
  body : B
  eh : Record E
  ids : Ids S
  deriving DecidableEq

variable {B E S : Type}

/-- B carries the remaining shape after trim, sframe and place_after.
The assignment continuation can still fail. It supplies the block base. -/
structure Tail (B E S : Type) where
  eh : Record E
  finish : Ids S → Option B
  assign : B → Ids S → Option UInt64

/-- Ordinary address assignment (bald-layout-assign-addresses/ordinary.rs)
uses BlockBases::default. Keep the fallible assignment and discard only
its other outputs. The default, unregistered frame record starts at zero.
No statement about the contents of E follows from those two zeroes. -/
def plain {A : Type} (data : E) (finish : Ids S → Option B)
    (assign : B → Ids S → Option A) : Tail B E S :=
  ⟨⟨0,0,data⟩,finish,fun body ids => (assign body ids).map (fun _ => 0)⟩

theorem plain_base {A : Type} (data : E) (finish : Ids S → Option B)
    (assign : B → Ids S → Option A) (body : B) (n : UInt64)
    (ok : (plain data finish assign).assign body (none,none) = some n) :
    n = (plain data finish assign).eh.base := by
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
  exact eq.symm

def returned (t : Tail B E S) (checked : Bool) (refs : Option Bool)
    (allocate : Unit → S) : Option (Returned B E S) := do
  let ids ← attach checked none false t.eh.size
  let actual ← deliver ids refs allocate
  let body ← t.finish actual
  let base ← t.assign body actual
  return ⟨body,{t.eh with base},actual⟩

variable {T : Types} {ε G P R U L D F : Type}
  {c : Calls T} {x : T.Settings} {us : List T.Object} {b : T.Binding}
  {k : T.Classes} {live : Nat → Nat → Bool}
  {r : Sites T ε G P R U L} {d : U} {native : L}
  {plan : Layout c x us b k live} {m : WriterShortcut.Fields D F S}

/-- Local projections for a single layout call. The shape decoder is
uniform over layouts. Neither projection mentions the planned result.
The two continuations share the pre-assignment body, not its success. -/
structure Bridge (r : Sites T ε G P R U L) (d : U) (site : FrameSite plan m)
    (t : Tail B E S) where
  read : L → Returned B E S
  describe : Returned B E S → T.Shape
  project : ∀ l, r.frames l = describe (read l)
  size : site.size = t.eh.size
  finish : ∀ ids, site.finish ids =
    (t.finish ids).map (fun body => describe ⟨body,t.eh,ids⟩)
  layout : (r.layout d).toOption.map read =
    returned t site.checked site.referenced site.allocate

variable {site : FrameSite plan m} {t : Tail B E S}

/-- Before requiring base agreement, recover the exact record on both
sides. In particular the description is determined even if the caller
never issues any jobs. -/
theorem split (h : Bridge r d site t) (assigned : r.layout d = .ok native)
    (empty : t.eh.size = 0) (miss : site.referenced = some false) :
    ∃ body base, t.finish (none,none) = some body ∧
      t.assign body (none,none) = some base ∧
      h.read native = ⟨body,{t.eh with base},(none,none)⟩ ∧
      plan.frames = h.describe ⟨body,t.eh,(none,none)⟩ := by
  have path := site.frame.symm.trans plan.hframes
  rw [h.size,empty,attached,miss] at path
  change site.finish (none,none) = some plan.frames at path
  rw [h.finish] at path
  obtain ⟨body,done_,eq⟩ := Option.map_eq_some_iff.mp path
  have run := h.layout.symm
  rw [assigned,returned,empty,attached,miss] at run
  change (t.finish (none,none) >>= fun y =>
    t.assign y (none,none) >>= fun base =>
    some (Returned.mk y {t.eh with base} (none,none))) = some (h.read native) at run
  rw [done_] at run
  obtain ⟨base,atBase,same⟩ := Option.bind_eq_some_iff.mp
    (show (t.assign body (none,none) >>= fun base =>
      some (Returned.mk body {t.eh with base} (none,none))) = some (h.read native) from run)
  exact ⟨body,base,done_,atBase,(Option.some.inj same).symm,eq.symm⟩

theorem frames (h : Bridge r d site t) (assigned : r.layout d = .ok native)
    (empty : t.eh.size = 0) (miss : site.referenced = some false)
    (ordinary : ∀ body base, t.assign body (none,none) = some base → base = t.eh.base) :
    r.frames native = plan.frames := by
  obtain ⟨body,base,_,placed,read,planned⟩ := split h assigned empty miss
  rw [h.project,read,ordinary body base placed,planned]

#print axioms split
#print axioms frames
end LinkReference.Equivalence.DriverFrameMatch
