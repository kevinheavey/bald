import TracesStage

/-! Stream 129. A sufficient check for the untraced path on a selected program and
an opened file. Reject even a malformed PT_GNU_SFRAME that the table reader
would return as `none`. No assumptions about addresses or other stages. -/
namespace TraceCoverage
open SystemLink SystemLink.Meaning LinkReference.Equivalence

def quiet (c : Case) : Bool :=
  (Live.places c.link.source).all fun s => !c.takesPart s

def bare (v : View) : Bool :=
  v.segments.all fun s => s.kind != 0x6474e554

theorem quiet_iff (c : Case) : quiet c = true ↔ c.Untraced := by
  simp [quiet, Case.Untraced, Case.takesPart]
  grind

theorem absent {c : Case} (h : bare c.view = true) : c.traces = none := by
  have missing : c.view.segments.find? (·.kind == 0x6474e554) = none := by
    simpa [List.find?_eq_none, bare] using h
  unfold Case.traces
  rw [missing]
  rfl

theorem delivers {c : Case} (inputs : quiet c = true) (output : bare c.view = true) :
    Delivers Stage.traces c :=
  Case.delivers_traces (Case.traceable_of_untraced ((quiet_iff c).mp inputs) (absent output))

/-- The obligation actually tests this bit, including on mismatched files. -/
theorem delivers_iff (c : Case) : Delivers Stage.traces c ↔ c.traceable = true := by
  refine ⟨fun h => h ("stack traces",c.traceable) ?_ (by change owner "stack traces" = .traces; decide), Case.delivers_traces⟩
  simp [Case.conditions]

/-- With no input traces, even a sorted single row is wrong if it covers
the start of a nonempty code contribution. -/
theorem unexpected {c : Case} {a p i base : Nat} {t : Traces.Table} {r : Case.Trace}
    (inputs : c.Untraced) (found : c.traces = some (a,p,t))
    (row : c.said a p t = [r]) (live : (i,base) ∈ c.present)
    (code : (c.data i).code = true) (size : (c.data i).size ≠ 0)
    (covers : r.1 ≤ base ∧ base < r.1 + r.2.1) :
    ¬ Delivers Stage.traces c := by
  intro delivered
  have ok := (delivers_iff c).mp delivered
  unfold Case.traceable at ok
  rw [Case.traced_of_untraced inputs] at ok
  unfold Case.said at row
  cases sorted : t.sorted <;>
    simp [found, sorted, row, guard, Std.HashSet.contains_ofList] at ok
  · cases ok
  have disjoint := ok i base live
  simp [code, size] at disjoint
  omega

end TraceCoverage
