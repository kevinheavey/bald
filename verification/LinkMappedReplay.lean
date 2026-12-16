import LinkRollback
import RelrStore

/-! Mapped patch publication after stage_for_patch has moved the original
inode to a private name. The provisional guard discards an unsuccessful
patch, including a late failure to install a required archive ledger. -/
namespace LinkMapped
open Relr.Store LinkRollback

structure Services where
  required : Bool
  staged : Bool
  published : Bool
  saved : Bool

def install (s : Services) (written : Bool) :=
  written && (!s.required || s.staged) && s.published

def recorded (s : Services) (written : Bool) :=
  install s written && s.staged && s.saved

def success (s : Services) (written : Bool) :=
  install s written && (!s.required || recorded s written)

inductive Event where
  | spawn | write | join | stage | publish | cancel | failure | save
  | clear | stamp | unpublished | ok | discard
  deriving DecidableEq

-- Begin provisional MIR
def mir (s : Services) (parallel written : Bool) : List Event :=
  let bb30 : List Event := .discard :: []
  let bb17 : List Event := .failure :: bb30
  let bb15 : List Event := .cancel :: bb17
  let bb27 : List Event := .ok :: []
  let bb26 : List Event := (if s.staged && s.saved then .stamp else .unpublished) :: bb27
  let bb25 : List Event := .clear :: bb26
  let bb24 : List Event := .failure :: bb30
  let bb22 : List Event := if s.saved then bb25 else bb24
  let bb21 : List Event := if s.required then bb22 else bb25
  let bb20 : List Event := (if s.staged then .save else .cancel) :: bb21
  let bb13 : List Event := if !s.published then bb15 else bb20
  let bb11 : List Event := .publish :: bb13
  let bb10 : List Event := if !s.staged then bb15 else bb11
  let bb8 : List Event := if s.required then bb10 else bb11
  let bb7 : List Event := if !written then bb15 else bb8
  let bb1 : List Event := .spawn :: .write :: .join :: bb7
  let bb3 : List Event := .stage :: bb7
  let bb2 : List Event := .write :: bb3
  let bb0 : List Event := if parallel then bb1 else bb2
  bb0
-- End provisional MIR

def protocol (s : Services) (parallel written : Bool) : List Event :=
  let start : List Event := if parallel then [.spawn,.write,.join] else [.write,.stage]
  let attempted := written && (!s.required || s.staged)
  let publish : List Event := if attempted then [.publish] else []
  let state : Event := if install s written && s.staged then .save else .cancel
  let outcome : List Event := if success s written then
      [.clear,if recorded s written then .stamp else .unpublished,.ok]
    else [.failure,.discard]
  start ++ publish ++ state :: outcome

theorem projection (s : Services) (parallel written : Bool) :
    mir s parallel written = protocol s parallel written := by
  cases s with
  | mk required staged published saved =>
    cases required <;> cases staged <;> cases published <;> cases saved <;>
      cases parallel <;> cases written <;> rfl

/-- The guard's drop action, return value and choice of revision follow
the same branch conditions as the physical publication model. -/
theorem correspondence (s : Services) (parallel written : Bool) :
    let events := mir s parallel written
    events.contains .ok = success s written ∧
      events.contains .stamp = recorded s written ∧
      events.contains .discard = !success s written ∧
      events.contains .publish = (written && (!s.required || s.staged)) := by
  rw [projection]
  cases s with
  | mk required staged published saved =>
    cases required <;> cases staged <;> cases published <;> cases saved <;>
      cases parallel <;> cases written <;> decide

def vacant : Trace := [.stat,.statError,.install,.installed,.vacant]

def request (s : Services) (result : File × Bool) : Request File :=
  ⟨result.1,true,if install s result.2 then vacant else [],true,success s result.2⟩

def visible (s : Services) (old : File) (result : File × Bool) :=
  (finish (some old) (request s result) .quiet).visible

theorem published (s : Services) (old : File) (result : File × Bool) :
    visible s old result = if success s result.2 then some result.1 else none := by
  have good : Good (some old) (request s result) := by
    cases h : install s result.2 <;>
      simp [Good,Stable,initial,request,success,h,vacant,Mir.swap,installed]
  rw [visible,finish_exact good]
  cases h : success s result.2 <;> simp [request,initial,h]

/-- In particular a failing mapped copy can follow completed writes.
The working inode can contain those writes. Neither that partial result
nor the consumed generation remains at the public name on discard. -/
theorem interrupted (s : Services) (old : File) (size : Nat) (ws : List Write)
    {partialFile : File} (err : store size old ws = (partialFile,false)) :
    visible s old (store size old ws) = none ∧
    ∃ before a after, ws = before ++ a :: after ∧
      (∀ b ∈ before, stop b ≤ size) ∧ size < stop a ∧ partialFile = queue old before := by
  exact ⟨by rw [published,err]; rfl,(store_error size old ws _).mp err⟩

/-- For any permitted completion order, a visible file agrees with the
original serial requests. Bounds, required ledger and publication checks
are necessary and sufficient for visibility in this model. -/
theorem scheduled (s : Services) (size : Nat) (old : File) (ws : List Write)
    (order : List Nat) (perm : order.Perm (List.range (putAll ws).length))
    (sorted : Sorted (putAll ws) order) (stride : Nat) (pieces : List Write)
    (parallel : pieces.Perm (fast (putAll ws) order stride)) :
    let result := store size old (pieces ++ serial (putAll ws) order)
    visible s old result =
      if (∀ a ∈ ws, a.bytes ≠ [] → stop a ≤ size) ∧ s.published = true ∧
        (s.required = true → s.staged = true ∧ s.saved = true)
      then some (queue old ws) else none := by
  intro result
  rw [published]
  have ok : result.2 = true ↔ ∀ a ∈ ws, a.bytes ≠ [] → stop a ≤ size :=
    admission size old ws order perm sorted stride pieces parallel
  by_cases wrote : result.2 = true
  · have fit : ∀ a ∈ putAll ws, stop a ≤ size := by
      intro a mem
      have h := List.mem_filter.mp mem
      exact ok.mp wrote a h.1 (by simpa using h.2)
    have stored : result = (queue old ws,true) := by
      dsimp only [result]
      rw [store_scheduled size old _ _ perm sorted stride pieces parallel fit,
        commit_ok old fit,putAll_queue]
    simp only [← ok,stored]
    cases s with
    | mk required staged installed saved =>
      cases required <;> cases staged <;> cases installed <;> cases saved <;>
        simp [success,install,recorded]
  · simp only [← ok]
    simp [success,install,wrote]

/-- If neither rename nor unlink is permitted, the old name refers to
the same inode throughout the write. Model the failed removal separately
from a successful publication. -/
def publicName (direct : Bool) (s : Services) (old : File) (result : File × Bool) :=
  if direct then
    let named : Names File := ⟨some result.1,none⟩
    if success s result.2 then named.visible
    else (LinkRollback.reverse named .removeError).visible
  else visible s old result

theorem public_exact (direct : Bool) (s : Services) (old : File) (result : File × Bool) :
    publicName direct s old result =
      if direct || success s result.2 then some result.1 else none := by
  cases direct
  · simp [publicName,published]
  · cases e : success s result.2 <;> simp [publicName,e,LinkRollback.reverse]

theorem failed_direct (s : Services) (old : File) (size : Nat) (ws : List Write)
    {partialFile : File} (err : store size old ws = (partialFile,false)) :
    publicName true s old (store size old ws) = some partialFile ∧
    publicName false s old (store size old ws) = none ∧
    ¬ success s false := by
  rw [public_exact,public_exact,err]
  exact ⟨rfl,rfl,by simp [success,install]⟩

/-- A counterexample to equating a visible output with an intact old or
completed new generation. The first write succeeds, the second fails. -/
theorem partial_example (s : Services) :
    let old : File := fun _ => 165
    let ws : List Write := [⟨0,[42]⟩,⟨1,[7,8]⟩]
    let result := store 2 old ws
    (publicName true s old result).map (fun f => read f 0 2) = some [42,165] ∧
    read old 0 2 = [165,165] ∧ read (queue old ws) 0 2 = [42,7] ∧
    success s result.2 = false := by
  intro old ws result
  rw [public_exact]
  exact ⟨rfl,rfl,rfl,rfl⟩

def check : IO Unit := do
  let input ← IO.getStdin
  let mode := (← input.getLine).trim
  unless mode == "permissions 0" || mode == "permissions 1" do
    throw (IO.userError "missing directory permission probe")
  let mut count := 0
  let mut partials := 0
  let mut late := 0
  let mut exposed := 0
  for direct in [false,true] do
    if direct && mode == "permissions 0" then continue
    for parallel in [false,true] do
      for required in [false,true] do
        for block in [:4] do
          for len in [:9] do
            let old := fun _ : Nat => 165
            let ws : List Write := [⟨1,[34,34,34]⟩,⟨2,[51,51,51]⟩,⟨6,[68,68]⟩,⟨12,List.replicate len 85⟩]
            let result := replay 16 (2^21) old ws
            let s : Services := ⟨required,block != 1,block != 3,block != 2⟩
            let state := recorded s result.2
            let events := mir s parallel result.2
            let bits := [result.2,events.contains .ok,events.contains .stamp,state,(publicName direct s old result).isSome]
            let expected := [direct.toNat,parallel.toNat,required.toNat,block,len] ++ bits.map Bool.toNat ++
              read result.1 0 16
            let line ← input.getLine
            unless line.trim == String.intercalate " " (expected.map toString) do
              throw (IO.userError s!"mapped publication disagrees at trial {count}")
            if !result.2 && read result.1 0 16 != read old 0 16 then
              partials := partials + 1
              if direct then exposed := exposed + 1
            if install s result.2 && !success s result.2 then late := late + 1
            count := count + 1
  unless (← input.getLine).isEmpty && partials > 0 && late > 0 do
    throw (IO.userError "incomplete mapped publication cases")
  IO.println s!"Matched {count} mapped transactions, {partials} partial writes ({exposed} visible) and {late} late ledger failures."

end LinkMapped

def main : IO Unit := LinkMapped.check
