import LinkSelectionTable
import LinkSelectionCommon
import LinkComdatSelect

/-! Sequential replay of reference archive probes. The worklist's
translated test reads a shared table. Only the selected member's
definitions are published before the next probe, including on rescans. -/
open Aeneas Aeneas.Std Result LinkResolve LinkObjects
namespace LinkReference.Selection
set_option maxHeartbeats 2000000

def eligibleAt (mode : ArchiveMode) (t : Table) (p : Demand × Object) : Result Bool := do
  let d := p.1
  let o := p.2
  let needed ← (t d.ref.key).needs_provider d.upgrade
  ok (!d.ref.weak && needed && availableLater mode d o &&
    o.defs.any (fun x => answers d x && (!d.upgrade || mode != .gnu || x.kind != 2)))

theorem eligibleAt_ok {t : Table} {live : List Object} (rep : Represents t live)
    (mode : ArchiveMode) (p : Demand × Object) :
    eligibleAt mode t p = ok (eligible mode live p) := by
  obtain ⟨d,o⟩ := p
  have eq := rep d
  unfold settled at eq
  simp only [eligibleAt,pending,eq,bind_ok,eligible]

def scan (mode : ArchiveMode) (t : Table) : List (Demand × Object) → Result (Option Object)
  | [] => ok none
  | p :: rest => do
    let hit ← eligibleAt mode t p
    if hit then ok (some p.2) else scan mode t rest

private theorem scan_ok {t : Table} {live : List Object} (rep : Represents t live)
    (mode : ArchiveMode) (xs : List (Demand × Object)) :
    scan mode t xs = ok ((xs.find? (eligible mode live)).map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [scan,eligibleAt_ok rep,bind_ok,List.find?_cons]
    cases eligible mode live p
    · exact ih
    rfl

theorem first {t : Table} {live : List Object} (rep : Represents t live)
    (mode : ArchiveMode) (pool : List Object) :
    scan mode t (probes mode live pool) = ok (next mode live pool) := by
  rw [scan_ok rep,next,choose_eq]

def pull (mode : ArchiveMode) : Nat → List Object → List Object → Table → Result (List Object)
  | 0, live, _, _ => ok live
  | n+1, live, pool, t => do
    let found ← scan mode t (probes mode live pool)
    match found with
    | none => ok live
    | some o =>
      let u ← insert t o.defs
      pull mode n (live ++ [o]) (LinkResolve.remainder mode pool o) u

theorem pulled (mode : ArchiveMode) (n : Nat) (live pool : List Object)
    {t : Table} (rep : Represents t live) :
    pull mode n live pool t = ok (drain mode n live pool) := by
  induction n generalizing live pool t with
  | zero => rfl
  | succ n ih =>
    rw [pull,first rep,bind_ok,drain]
    cases found : next mode live pool with
    | none => rfl
    | some o =>
      obtain ⟨u,run,added⟩ := extend rep o
      simp only [run,bind_ok]
      exact ih _ _ added

def load (i : Input) : Result (List Object) := do
  let t ← insert empty (i.regular.flatMap Object.defs)
  pull i.mode i.archive.length i.regular i.archive t

theorem load_ok (i : Input) : load i = ok (select i) := by
  obtain ⟨t,run,rep⟩ := initial i.regular
  rw [load,run,bind_ok,pulled _ _ _ _ rep,select]

theorem trace (i : Input) (os : List Object) : load i = ok os ↔ i.extraction os := by
  rw [load_ok,← select_exact]
  simp

abbrev Eliminate := List Object → Result (List Defn)

/-- Feed exactly the selected object sequence to COMDAT elimination
and COMMON allocation, retaining the input order for weak ties. -/
def catalog (keep : Eliminate) (i : Input) : Result (List Defn × List Defn) := do
  let os ← load i
  let raw ← keep os
  let ds ← normalize raw
  ok (raw,ds)

theorem catalog_ok {r : Request} {j : Job} (ready : prepare r = .ok j) {keep : Eliminate}
    (masked : keep (select j.source.input) = ok (unmasked j.source.input)) :
    catalog keep j.source.input = ok (unmasked j.source.input,surviving j.source.input) := by
  rw [catalog,load_ok,bind_ok,masked,bind_ok,normalize_ok ready,bind_ok]


end LinkReference.Selection
