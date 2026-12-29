import DriverFinishGate

/-! Compare the normal-return projection with the DriverPaths words.
The words alone forget the residual payload. Conversely, equal result
bytes (or equal errors) do not imply that a suffix was skipped. -/
namespace LinkReference.Equivalence.DriverFinishGate
open LinkRoutes
open DriverProductionObserve (Sites Prepared Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Check every word mentioning this gate, including both write routes,
early foreign exits after success, and all three pre-layout states. -/
def checks (site : Step) (prior : List Step) (w : Path) : Bool :=
  !w.events.contains site ||
    (w.events == prior ++ [site] && !w.ok)

def runJoin (s : LinkRoutes.Ready) := (both (.resolve .off) (.classify s)).good
def finishJoin := (both .comdat (.beside .off)).good

theorem exits (s : LinkRoutes.Ready) :
    (table .bind).all (checks (.call .bind (some false)) []) = true ∧
    (table (.run .off s)).all (checks (.enter .bind (some false)) [runJoin s]) = true ∧
    (table (.finish .off s)).all
      (checks (.enter (.run .off s) (some false)) [finishJoin]) = true := by
  cases s <;> decide

/-- These are actual terminating words, not merely forbidden suffixes. -/
theorem words (s : LinkRoutes.Ready) :
    ⟨[.call .bind (some false)],false⟩ ∈ table .bind ∧
    ⟨[runJoin s,.enter .bind (some false)],false⟩ ∈ table (.run .off s) ∧
    ⟨[finishJoin,.enter (.run .off s) (some false)],false⟩ ∈ table (.finish .off s) := by
  cases s <;> decide

variable {T : Types} {ε G P R D L O : Type} {r : Sites T ε G P R D L}
  {l : Leaves T ε P R O} {pop : P} {c : Calls T}
  {fs : T.Files} {args : T.Args} {g : G}

/-- Specialize the caller to the two occurrences, including repeats.
The caller may capture disk-dependent context in run and expanded, as in
DriverScopeJoin. No settings, path or object injectivity is required. -/
theorem pair {left right : T.Object}
    (files : r.objects pop = [left,right])
    (full : T.Files → T.Args → Except ε ByteArray) (expanded : G → Except ε ByteArray)
    (entry : Entry {project r l with run := full, expanded := expanded} fs args g pop)
    {prep : Prepared c (r.settings g) (r.objects pop)}
    (h : Ready r l pop prep) (cut : Split r pop (l.tail pop prep.winners prep.classes))
    (binding : c.bind (r.settings g) (r.objects pop) prep.dropped prep.winners =
      (r.bind pop).toOption.map r.binding) :
    full fs args = (r.bind pop).bind (r.bound pop) ∧
    (c.bind (r.settings g) [left,right] prep.dropped (r.winners pop) = none ↔
      ∃ e, r.bind pop = .error e ∧ full fs args = .error e ∧
        execute r l pop = ([.callMut,.runResidual,.finishResidual],.error e)) := by
  have start : full fs args = (project r l).finish pop := entry.result
  have eq := start.trans (finish h cut)
  refine ⟨eq,?_⟩
  rw [← files,h.winners,binding]
  cases ret : r.bind pop with
  | error e => exact ⟨fun _ => ⟨e,rfl,by rw [eq,ret]; rfl,shortCircuit h ret⟩,fun _ => rfl⟩
  | ok a =>
    constructor
    · intro no; cases no
    · rintro ⟨_,bad,_⟩; cases bad

/-- The two-file caller using the native observations. No finish or
continuation equation is an input. The only bind equation compares the
table with the returned closure value, as required by Gates.bind. -/
theorem nativePair (b : Resolver T ε P R) {left right : T.Object}
    (files : r.objects pop = [left,right])
    (full : T.Files → T.Args → Except ε ByteArray) (expanded : G → Except ε ByteArray)
    (entry : Entry {native r l b with run := full, expanded := expanded} fs args g pop)
    {prep : Prepared c (r.settings g) (r.objects pop)}
    (h : Ready r l pop prep)
    (binding : c.bind (r.settings g) (r.objects pop) prep.dropped prep.winners =
      ((native r l b).bind pop).toOption.map r.binding) :
    full fs args = ((native r l b).bind pop).bind ((native r l b).bound pop) ∧
    (c.bind (r.settings g) [left,right] prep.dropped (r.winners pop) = none ↔
      ∃ e, b.resolve pop prep.winners = .error e ∧ full fs args = .error e ∧
        execute (sites r l b) l pop = ([.callMut,.runResidual,.finishResidual],.error e)) := by
  obtain ⟨runEq,failed⟩ := pair (r := sites r l b) files full expanded entry
    (h.sitesReady b) (nativeSplit h b) binding
  refine ⟨runEq,failed.trans ?_⟩
  simp only [sites,h.winners]
  cases b.resolve pop prep.winners <;> simp [closure,branch]

#print axioms nativePair
#print axioms exits
#print axioms words
#print axioms pair
end LinkReference.Equivalence.DriverFinishGate
