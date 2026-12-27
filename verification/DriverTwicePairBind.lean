import DriverTwicePair
import LinkBindingMir

/-! Follow regular offers in command order through the ordinary binding
projection. A retained winner does not imply a clean diagnostic state. -/
namespace LinkReference.Equivalence.DriverTwicePair
open CoreLink DriverGnuDomain DriverGnuDomain.Clash LinkBinding.Mir LinkRoutes
open DriverRouteEvidence.Witness (args o1)
open SystemExample (b)
set_option maxRecDepth 100000

abbrev Rows := List (List (Offer SystemLink.Claim))

structure Walk where
  rank : Rank := .undef
  winner : Option (Nat × Nat) := none
  collision : Bool := false
  deriving DecidableEq

/-- A single interned name, no archive extraction, earlier rows first.
Only the regular arm is in scope. -/
def visit (allow : Bool) (name : String) (file : Nat) (s : Walk)
    (o : Offer SystemLink.Claim) : Walk :=
  match o.claim with
  | .regular weak =>
    if o.name != name then s else
    let u := select s.rank weak false allow false false false
    ⟨if u.rank == 3 then .strong else .weak,
      if u.incoming then some (file,o.symbol) else s.winner,
      s.collision || u.collision.isSome⟩
  | _ => s

def walk (allow : Bool) (rows : Rows) (name : String) : Walk :=
  rows.zipIdx.foldl (fun s p => p.1.foldl (visit allow name p.2) s) {}

def rows (us : List SystemLink.ObjectFile) : Rows :=
  us.map fun u => (u.summary {}).offers.toList

theorem observed : rows [a,b] =
    [[⟨"f",1,.regular false⟩],[⟨"f",1,.regular false⟩]] := by
  simp only [rows,List.map_cons,List.map_nil,pair_offers.1,pair_offers.2]

theorem collision : walk o1.multiple (rows [a,b]) "f" = ⟨.strong,some (0,1),true⟩ := by
  rw [ordinary.2.2.2.2,observed]; rfl

theorem allowed : walk true (rows [a,b]) "f" = ⟨.strong,some (0,1),false⟩ := by
  rw [observed]; rfl

def clean (rs : Rows) (w : String → Walk) : Bool :=
  rs.all fun os => os.all fun o => !(w o.name).collision

/-- Transfer to other drivers. Only successful reads need expose the
regular rows, and successful binding must have cleared the collision
check. No selected program, binding result or winner is supplied. -/
theorem driven_refused {i : Between} (c : Calls i.types)
    (offers : i.Object → List (Offer SystemLink.Claim))
    (reads : ∀ us, Ideal.objects c files args = some us → us.map offers = rows [a,b])
    (binds : ∀ x xs, Ideal.command c files args = some (x,xs) → ∀ us,
      (Stage.bind c x us).isSome = true →
      clean (us.map offers) (walk o1.multiple (us.map offers)) = true) :
    (driven c).link files args = none := by
  rw [driven_link]
  apply link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro p ok
  obtain ⟨⟨xs,cmd⟩,parsed,bound,_⟩ := known ok
  have success : Stage.bind c p.settings p.files = some p.binding := by
    simp only [Ideal.binding,Ideal.winners,Ideal.dropped,Ideal.shards,cmd,parsed,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def] at bound
    unfold Stage.bind
    cases hd : c.comdat p.settings p.files <;> cases hg : c.globals p.settings p.files <;>
      simp [hd,hg] at bound ⊢ <;> exact bound
  have okRows := binds _ _ cmd _ (by rw [success]; rfl)
  rw [reads _ parsed,observed,ordinary.2.2.2.2] at okRows
  cases okRows

#print axioms collision
#print axioms allowed
#print axioms driven_refused
end LinkReference.Equivalence.DriverTwicePair
