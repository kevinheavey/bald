import LinkSelectionKinds

/-! Replay physical types before normalization. The only type state
is the low nibble associated with the first installed COMMON. -/
open Aeneas Aeneas.Std Result
open LinkResolve LinkObjects LinkReference.Extracted
namespace LinkReference.Interleaved
open Selector
set_option maxHeartbeats 2500000

def Bounded (ds : List Defn) (k : Nat) := ∀ d ∈ rows ds k, Fits (canonical d)

def rawAfter (p : Inputs) (k : Nat) (ds : List Defn) :=
  represent p (summary ds k) (installed ds k) (firstKind ds k)

variable {ds : List Defn} {k : Nat}

theorem Bounded.valid (fit : Bounded ds k) : ∀ d ∈ rows (ds.map canonical) k, Fits d := by
  rw [row_map]
  simpa [Bounded] using fit

theorem Bounded.bounds (fit : Bounded ds k) :
    (summary ds k).size < 2^64 ∧ (summary ds k).alignment < 2^64 := by
  rw [← (insensitive ds k).1]
  exact fits fit.valid

theorem Bounded.input {r : Request} {j : Job} (ready : prepare r = .ok j)
    (source : ds.map canonical = unmasked j.source.input) : Bounded ds k := by
  intro d hit
  apply inputs (k := k) ready
  rw [← source,row_map]
  exact List.mem_map_of_mem hit

theorem raw_step (p : Inputs) (k : Nat) (before : List Defn) (d : Defn)
    (fit : Bounded before k) (next : d.key = k → Fits (canonical d)) :
    (if d.key = k then update p (rawAfter p k before) d else ok (rawAfter p k before)) =
      ok (rawAfter p k (before ++ [d])) := by
  rw [rawAfter,rawAfter,Selector.append,append_installed,append_kind]
  by_cases key : d.key = k
  · simp only [key,ite_true,true_and]
    by_cases yes : d.common = none
    · simp [ordinary_update _ _ _ d yes _,yes]
    have request := Option.isSome_iff_ne_none.mpr yes
    have enough : d.size < 2^64 ∧ d.value ∣ maxAlignment := by
      simpa [Fits,canonical,request,yes] using next key
    rw [common_tag _ _ _ d yes enough.1 enough.2 _ fit.bounds uninstalled]
    simp [request]
  · simp [key]

theorem raw_resumed (p : Inputs) (k : Nat) (before ds : List Defn)
    (fit : Bounded (before ++ ds) k) :
    replay p k ds (rawAfter p k before) = ok (rawAfter p k (before ++ ds)) := by
  induction ds generalizing before with
  | nil => simp [replay]
  | cons d ds ih =>
    have rest := ih (before ++ [d]) (by simpa using fit)
    rw [List.append_assoc,List.singleton_append] at rest
    have prior : Bounded before k := by
      intro x m
      apply fit
      simp [rows] at m ⊢
      exact .inl m
    have current : d.key = k → Fits (canonical d) := fun key =>
      fit d (List.mem_filter.mpr ⟨by simp, by simp [key]⟩)
    rw [replay,raw_step _ _ _ _ prior current,bind_ok,rest]

theorem raw_replay (p : Inputs) (fit : Bounded ds k) :
    replay p k ds (false,false,start p.initial) = ok (rawAfter p k ds) := by
  have run := raw_resumed p k [] ds (by simpa using fit)
  rw [List.nil_append] at run
  exact run

theorem raw_select (p : Inputs) (fit : Bounded ds k) :
    select p k ds = select p k (ds.map canonical) := by
  rw [select,select,raw_replay p fit,replay_ok _ _ _ fit.valid,bind_ok,bind_ok,rawAfter,after,
    (insensitive ds k).1,decision_ok _ _ _ _ fit.bounds _,decision_ok _ _ _ _ fit.bounds]

end LinkReference.Interleaved
