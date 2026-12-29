import DriverMissingWalkWork

/-! Exercise the bounds and file-relative numbering independently of
the diagnostic. Number the provider before both caller rows. -/
namespace LinkReference.Equivalence.DriverMissingWalk.Controls

private def route (_ : String) := 7
private abbrev Row := Key × Bool

private def collision : Data Row Row where
  rows s := if s = 7 then [(provider,false),(missing,true),(entry,false)] else []
  number f i := match f,i with
    | 0,1 => some 2
    | 0,2 => some 1
    | 1,1 => some 0
    | _,_ => none
  copy := id
  name := Prod.fst
  zero := Prod.snd
  probe n := if n = entry then some 2 else if n = provider then some 0 else some 1

theorem colliding : collision.Ready route := by
  apply Data.ready
  · intro s _
    by_cases eq : s = 7
    · subst s; decide
    · simp [expected,route,collision,eq,Ne.symm eq]
  · exact ⟨2,_,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨1,_,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨0,_,rfl,rfl,rfl,rfl,rfl⟩

theorem wrongFile :
    ¬ collision.Recorded 7 1 2 missing true ∧
    ¬ collision.Recorded 7 0 1 provider false := by
  constructor
  · rintro ⟨n,_,num,_⟩; cases num
  · rintro ⟨n,h,num,here,named,_⟩
    cases num
    have atH : some (entry,false) = some h := here
    cases atH
    exact absurd named (by decide)

theorem wrongProbe :
    collision.probe [120] = some 1 ∧ collision.look [120] = none ∧
    ¬ Hit collision.name collision.zero collision.globals (fun _ => some 0) missing true := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨i,g,probe,slot,named,_⟩
  cases probe
  have atG : some (provider,false) = some g := slot
  cases atG
  exact absurd named (by decide)

theorem extra {α β : Type} (d : Data α β) (big : 3 < d.globals.length)
    (r : String → Nat) :
    ¬ ∀ s, s < 16 → (d.rows s).length ≤ (expected r s).flatten.length := by
  intro bound
  exact Nat.not_le_of_lt big (capacity _ _ bound)

/-- Even a fully answered final table can satisfy Work. The stale
candidate remains in the gathered prefix, never in the GNU suffix. -/
theorem stale :
    Data.Work [(provider,false),(missing,false),(entry,false),([120],false)] [1]
      (fun g : Row => g.2 = false) (fun g => g.1 = missing) := by
  have quiet : ∀ (i : Nat) (h : Row),
      [(provider,false),(missing,false),(entry,false),([120],false)][i]? = some h →
      h.2 = false := by
    intro i h atH
    have mem := List.mem_of_getElem? atH
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rfl
  refine (Data.work colliding (start := [1]) (final := collision.look)
    (beforeOK := fun g => g.1 = missing) (by decide) rfl
    (Data.beforeFields colliding (clean := fun g => g.1 = missing)
      ⟨1,(missing,true),rfl,rfl,rfl⟩ (fun _ same => same)) ?_ (fun _ eq => eq)
    (fun i _ h _ atH _ => quiet i h atH) (fun i h _ => quiet i h)).1
  exact fun _ _ _ => ⟨(missing,false),rfl,rfl⟩

#print axioms colliding
#print axioms wrongFile
#print axioms wrongProbe
#print axioms extra
#print axioms stale
end LinkReference.Equivalence.DriverMissingWalk.Controls
