import DriverMissingWalkData

/-! Candidate work after GNU settlement. Use the two field conclusions
of DriverRefusalWork.beforeFields and settle at g only. Retained definitions
and new bounds must be quiet, as follows from nonzero rank. There
is no requirement that g remain unanswered or that diagnosis fail. -/
namespace LinkReference.Equivalence.DriverMissingWalk.Data
variable {α β γ : Type} {d : Data α β} {route : String → Nat}

/-- Project the three fields of DriverRefusalReturns.Work. 'ordinary'
can be instantiated with the visibility and lost-copy conjunction. -/
structure Work (after : List γ) (indices : List Nat) (quiet ordinary : γ → Prop) : Prop where
  valid : ∀ i ∈ indices, i < after.length
  unique : indices.Nodup
  ordinaryAt : ∀ (k : Nat) g, after[k]? = some g → ¬ quiet g →
    ordinary g ∧ ∀ (i : Nat) h, after[i]? = some h → ¬ quiet h → i = k

/-- If the walk supplies the two ordinary fields just at file 0,
symbol 2, there is no need to quantify over every pre-settlement row.
The probe and the physical number identify the same slot. -/
theorem beforeFields (ready : d.Ready route) {clean : α → Prop} {beforeOK : β → Prop}
    (walk : ∃ n h, d.number 0 2 = some n ∧ shown d.rows (route "g") n = some h ∧ clean h)
    (copy : ∀ h, clean h → beforeOK (d.copy h))
    (i : Nat) g (atG : d.globals[i]? = some g) (named : d.name g = missing) :
    beforeOK g := by
  obtain ⟨k,physical,lookup,_,_⟩ := ready.candidate
  have same := (ready.tabled _ _).mpr ⟨g,atG,named⟩
  cases Option.some.inj (lookup.symm.trans same)
  obtain ⟨n,h,num,atH,ok⟩ := walk
  rw [absolute,num,Option.map_some] at physical
  have read : d.globals[base d.rows (route "g") + n]? = some g := by
    rw [Option.some.inj physical]
    exact atG
  exact ready.copies (fun u v => clean u → beforeOK v) copy _ _ _ _ atH read ok

/-- indices is the published ID projection. gather is candidates_exact
at zero, unchanged is the cursor equality from settle. The last two
premises describe ranks through assignment and publication, independently
of the missing lookup. They allow a stale ID for a now-defined global. -/
theorem work (ready : d.Ready route)
    {beforeOK : β → Prop} {ordinary quiet : γ → Prop}
    {after : List γ} {final : Key → Option Nat} {start indices : List Nat}
    (gather : start = ids d.zero d.globals) (unchanged : indices = start)
    (fields : ∀ (i : Nat) g, d.globals[i]? = some g → d.name g = missing → beforeOK g)
    (stays : ∀ g, (d.look missing).bind (d.globals[·]?) = some g → beforeOK g →
      ∃ h, (final missing).bind (after[·]?) = some h ∧ ordinary h)
    (preserved : ∀ k, d.look missing = some k → final missing = some k)
    (retained : ∀ (i : Nat) g h, d.globals[i]? = some g → after[i]? = some h →
      d.zero g = false → quiet h)
    (appended : ∀ (i : Nat) h, d.globals.length ≤ i → after[i]? = some h → quiet h) :
    Work after indices quiet ordinary ∧
    ∃ k, indices = [k] ∧ d.absolute (route "g") 0 2 = some k ∧
      final missing = some k ∧ ∃ h, after[k]? = some h ∧ ordinary h := by
  obtain ⟨k,physical,lookup,_,one⟩ := ready.candidate
  obtain ⟨g,slot,named⟩ := (ready.tabled _ _).mp lookup
  obtain ⟨h,found,ok⟩ := stays g (by rw [lookup]; exact slot) (fields k g slot named)
  have last := preserved k lookup
  rw [last,Option.bind_some] at found
  have equal : indices = [k] := unchanged.trans (gather.trans one)
  have only (i : Nat) (u : γ) (here : after[i]? = some u) (loud : ¬ quiet u) : i = k := by
    have inside : i < d.globals.length := by
      apply Nat.lt_of_not_ge
      exact fun le => loud (appended i u le here)
    have row := List.getElem?_eq_getElem inside
    have mem : i ∈ ids d.zero d.globals := by
      refine member.mpr ⟨_,row,?_⟩
      cases hz : d.zero d.globals[i] with
      | true => rfl
      | false => exact False.elim (loud (retained i _ u row here hz))
    simpa [one] using mem
  refine ⟨⟨?_,by simp [equal],?_⟩,k,equal,physical,last,h,found,ok⟩
  · intro i mem
    have eq : i = k := by simpa [equal] using mem
    rw [eq]
    exact (List.getElem?_eq_some_iff.mp found).1
  · intro i u atU loud
    cases only i u atU loud
    cases Option.some.inj (atU.symm.trans found)
    exact ⟨ok,only⟩

#print axioms beforeFields
#print axioms work
end LinkReference.Equivalence.DriverMissingWalk.Data
