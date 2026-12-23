import LinkArchiveDemand

/-! Replay extraction in the reference probe order. Regular objects
publish first. Each chosen member populates its definition cells
before the next probe. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkResolve
open LinkReference.Selection
namespace LinkReference.Archive
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

def search (f : Hashes) (table : LazyTable) (mode : ArchiveMode) (s : State) :
    List (Demand × Object) → Result (Option Object)
  | [] => ok none
  | (d,o) :: rest => do
    let hit ← test f table mode s d o
    if hit then ok (some o) else search f table mode s rest

def walk (f : Hashes) (table : LazyTable) (mode : ArchiveMode) :
    Nat → List Object → List Object → State → Result (List Object × State)
  | 0, live, _, s => ok (live,s)
  | n+1, live, pool, s => do
    let found ← search f table mode s (probes mode live pool)
    match found with
    | none => ok (live,s)
    | some o =>
      let next ← record f table s o.defs
      walk f table mode n (live ++ [o]) (LinkResolve.remainder mode pool o) next

def extractWith (i : Input) (f : Hashes) (table : LazyTable) (count : Nat) :
    Result (List Object × State) := do
  let s ← record f table (states count) (i.regular.flatMap Object.defs)
  walk f table i.mode i.archive.length i.regular i.archive s

def extract (i : Input) (f : Hashes) (flags : Flags) (table : LazyTable) :=
  extractWith i f table (fromInput i f flags).capacity

variable {i : Input} {f g : Hashes} {count : Nat} {table : LazyTable} {s : State} {flags : Flags}
    {m : Table} {live pool : List Object}

private theorem searched (clear : Unambiguous i f) (fit : (fromInput i f flags).Fits)
    (read : Access (fromInput i f flags) f table g count) (sub : live ⊆ i.regular ++ i.archive)
    (rep : Mirrors i f (fromInput i f flags) count s m) (model : Represents m live)
    (names : Named i.mode live) (pairs : List (Demand × Object))
    (source : ∀ p ∈ pairs, p.1 ∈ demands i.mode live ∧ p.2 ∈ i.archive) :
    search g table i.mode s pairs = ok ((pairs.find? (eligible i.mode live)).map Prod.snd) := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨d,o⟩ := p
    obtain ⟨request,member⟩ := source (d,o) (by simp)
    have step := tested clear fit read sub rep model names request member
    have tail := ih (fun x h => source x (List.mem_cons_of_mem _ h))
    rw [search,step,bind_ok,List.find?_cons]
    cases eligible i.mode live (d,o)
    · exact tail
    · rfl

private theorem initial_subset (mode : ArchiveMode) (n : Nat) (xs ys : List Object) :
    xs ⊆ drain mode n xs ys := by
  induction n generalizing xs ys with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [drain]
    cases next mode xs ys with
    | none => exact List.Subset.refl _
    | some o =>
      exact List.Subset.trans (fun _ h => List.mem_append_left [o] h) (ih _ _)

theorem walking (clear : Unambiguous i f) (fit : (fromInput i f flags).Fits)
    (read : Access (fromInput i f flags) f table g count) (n : Nat)
    (sub : live ⊆ i.regular ++ i.archive) (remaining : pool ⊆ i.archive)
    (rep : Mirrors i f (fromInput i f flags) count s m) (model : Represents m live)
    (names : Named i.mode (drain i.mode n live pool)) :
    let os := drain i.mode n live pool
    ∃ out final, walk g table i.mode n live pool s = ok (os,out) ∧
      Mirrors i f (fromInput i f flags) count out final ∧ Represents final os := by
  induction n generalizing live pool s m with
  | zero => exact ⟨s,m,rfl,rep,model⟩
  | succ n ih =>
    have first : search g table i.mode s (probes i.mode live pool) = ok (next i.mode live pool) := by
      rw [next,choose_eq]
      apply searched clear fit read sub rep model (names.subset (initial_subset ..))
      intro p h
      obtain ⟨a,b⟩ := probes_iff.mp h
      exact ⟨a,remaining b⟩
    dsimp only
    rw [walk,first,bind_ok,drain]
    cases pick : next i.mode live pool with
    | none => exact ⟨s,m,rfl,rep,model⟩
    | some o =>
      have mem := List.mem_append_right i.regular (remaining (((next_iff ..).mp pick).member))
      have source : ∀ x ∈ o.defs, uses i x.key := fun x h => ⟨o,mem,.inl ⟨_,h,rfl⟩⟩
      obtain ⟨u,publish,added⟩ := extend model o
      obtain ⟨mid,run,state⟩ := rep.recorded clear fit read source publish
      have more : live ++ [o] ⊆ i.regular ++ i.archive := by
        intro y hit
        rcases List.mem_append.mp hit with h | h
        · exact sub h
        · exact (List.mem_singleton.mp h).symm ▸ mem
      have less : LinkResolve.remainder i.mode pool o ⊆ i.archive := fun _ h =>
        remaining (List.mem_of_mem_erase ((remainder_perm ..).mem_iff.mp h))
      simp only [run,bind_ok]
      rw [drain,pick] at names
      exact ih more less state added names

theorem extracted_with (names : Named i.mode (select i)) (clear : Unambiguous i f)
    (fit : (fromInput i f flags).Fits)
    (read : Access (fromInput i f flags) f table g count) :
    ∃ out final, extractWith i g table count = ok (select i,out) ∧
      Mirrors i f (fromInput i f flags) count out final ∧ Represents final (select i) := by
  obtain ⟨m,run,model⟩ := initial i.regular
  have source : ∀ x ∈ i.regular.flatMap Object.defs, uses i x.key := by
    intro x h
    obtain ⟨o,mem,row⟩ := List.mem_flatMap.mp h
    exact ⟨o,List.mem_append_left _ mem,.inl ⟨x,row,rfl⟩⟩
  obtain ⟨s,put,rep⟩ := (start i fit read).recorded clear fit read source run
  rw [extractWith,put,bind_ok,select]
  exact walking clear fit read _ (fun _ h => List.mem_append_left _ h) (List.Subset.refl _) rep model names

theorem extracted_files (names : Named i.mode (select i)) (clear : Unambiguous i f)
    (fit : (fromInput i f flags).Fits)
    (built : (fromInput i f flags).Built table) :
    let t := fromInput i f flags
    ∃ out final, extract i f flags table = ok (select i,out) ∧
      Mirrors i f t t.capacity out final ∧ Represents final (select i) :=
  extracted_with names clear fit (access fit built f)

end LinkReference.Archive
