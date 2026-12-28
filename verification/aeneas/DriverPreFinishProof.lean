import DriverPreFinishMir

namespace DriverPreFinish

/-- The environment value is ignored if the option was supplied. Otherwise
only absence and the two single-byte spellings are valid. True in the
result is the error discriminant. -/
theorem policy (requested : Bool) (env : Env) :
    incremental requested env =
      some (if requested ∨ env = none ∨ env = some [48] ∨ env = some [49] then false else true) := by
  cases requested
  · cases env with
    | none => rfl
    | some b =>
      by_cases zero : b = [48]
      · subst b; rfl
      by_cases one : b = [49]
      · subst b; rfl
      cases b with
      | nil => rfl
      | cons x xs =>
        cases xs <;> simp_all [incremental,envSwitch,readEnv,varName,switchValue,words,present,same,refused,
          List.find?]
        rw [beq_eq_false_iff_ne.mpr zero,beq_eq_false_iff_ne.mpr one]
        rfl
  · simp [incremental]

theorem filteePolicy (filterEmpty auxEmpty : Bool) :
    gnuFiltees filterEmpty auxEmpty =
      some (if !filterEmpty then 1 else if !auxEmpty then 2 else 0) := by
  cases filterEmpty <;> cases auxEmpty <;> rfl

/-- No assumption on the accumulated auxiliary hash. -/
def direct (hash : UInt64) : Columns where
  output := [111,117,116]
  hash := hash
  peLink := false
  ld64 := false
  outputOption := false
  emulation := false
  format := false
  verbose := false
  version := false
  filterEmpty := true
  auxEmpty := true
  requested := false
  stack := false
  heap := false
  deferredEmpty := true
  order := 0
  machEmpty := true
  pending := unbalanced
  installed := unbalanced
  profile := false

/-- Isolate the request column on the direct ELF path. -/
def elfOrder (request : Nat) : Option Bool :=
  (finishOrder { direct 0 with order := request }).map Prod.fst

theorem orderNoRead (request : Nat) (empty : Bool) :
    (elfOrder request = some true ∧ machoOrder empty = some true) ↔ request = 0 ∧ empty = true := by
  cases request with
  | zero => cases empty <;> decide
  | succ n =>
    simp [elfOrder,finishOrder,direct,unbalanced,usesMacho,takeElf,orderCleanup]
    split <;> simp
#print axioms orderNoRead

theorem continuation (hash : UInt64) (env : Env) :
    run (direct hash) env =
      some (if env = none ∨ env = some [48] ∨ env = some [49] then
        Exit.next (direct hash) else Exit.error .incremental) := by
  change (incremental false env).bind (fun e =>
    if e == false then finalGuards (direct hash)
    else if e == true then some (.error .incremental) else none) = _
  rw [policy]
  simp only [Bool.false_eq_true,false_or]
  split <;> rfl

/-- Both filtees in executable mode are invalid. -F has priority over
-f and either rejection precedes even malformed BALD_INCREMENTAL. -/
theorem rejectFiltees (h : UInt64) (env : Env) (aux : Bool) :
    run { direct h with filterEmpty := false, auxEmpty := aux } env = some (.error .filter) ∧
    run { direct h with auxEmpty := false } env = some (.error .auxiliary) := by
  cases aux <;> exact ⟨rfl,rfl⟩

theorem lastChecks (h : UInt64) :
    run { direct h with stack := true, deferredEmpty := false } none = some (.error .size) ∧
    run { direct h with heap := true } none = some (.error .size) ∧
    run { direct h with deferredEmpty := false, order := 3 } none = some (.error .deferred) ∧
    run { direct h with order := 3 } none = some (.error .elf) := ⟨rfl,rfl,rfl,rfl⟩

theorem path (h : UInt64) :
    run { direct h with output := [45] } none =
      some (.next { direct h with output := [46,47,45] }) := rfl

/-- Non-default settings are moved even if no order file is named. -/
theorem transfer (h : UInt64) (pending installed : Balance) :
    run { direct h with pending, installed } none =
      some (.next { direct h with installed := pending }) := by
  obtain ⟨empty,rest⟩ := pending
  cases empty <;> rfl

#print axioms transfer
#guard run { direct 42 with profile := true } none == none
#guard run { direct 42 with pending := ⟨false,false⟩, order := 2, profile := true } none ==
  some (.error .elf)
#guard run { direct 42 with pending := ⟨false,false⟩, order := 3 } none == some (.error .elf)
#guard run { direct 42 with pending := ⟨false,false⟩, order := 1 } none == none
#guard run (direct 42) none == some (.next (direct 42))
#guard run (direct 42) (some [255]) == some (.error .incremental)
#guard run (direct 42) (some []) == some (.error .incremental)
#guard run { direct 42 with requested := true } (some []) ==
  some (.next { direct 42 with requested := true })
#guard run { direct 42 with format := true } none == none
#guard run { direct 42 with verbose := true } none == none
#guard run { direct 42 with emulation := true } none == none
#guard run { direct 42 with order := 1 } none == none
#guard run { direct 42 with order := 2 } none == none
#guard run { direct 42 with machEmpty := false } none == none

#print axioms policy
#print axioms filteePolicy
#print axioms continuation
#print axioms rejectFiltees
#print axioms lastChecks
#print axioms path
end DriverPreFinish
