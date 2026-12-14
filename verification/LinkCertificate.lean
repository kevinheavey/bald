import LinkAudit
import LinkResolveTargets
import LinkLayoutClosure

/-!
An offline certificate for actual output traces. One success supplies the
current objects and one executable, with no separately linked reference,
no placements or edit list. One rejection supplies both snapshots.
-/
namespace LinkObjects
open LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Store

structure Inputs where
  regular : List ByteArray
  archive : List ByteArray
  gc : Bool
  setting : Option Nat

inductive Seen where
  | published (file : ByteArray)
  | rejected (prior after : ByteArray)

structure Attempt where
  source : Inputs
  seen : Seen
  external : Cache

def Inputs.read (i : Inputs) := parseInputs i.regular i.archive i.gc i.setting

def accept (c : Cache) (a : Attempt) : ResultOf (Cache × Option (Job × Output)) := do
  match a.seen with
  | .published file =>
    let j ← a.source.read
    let out ← audit j (a.external ++ c) file
    return (update j.source (a.external ++ c),some (j,out))
  | .rejected prior after =>
    let (i,_) ← decode a.source.regular a.source.archive a.source.setting
    need (!valid i && decide (prior.data = after.data)) "unjustified rejection or damaged output"
    return (c,none)

def Certified (a : Attempt) : Prop :=
  match a.seen with
  | .published file =>
    ∃ j o ref, a.source.read = .ok j ∧ placements j file = .ok o.layout ∧
      o.image.bytes = bytes file ∧ o.image.size = file.size ∧ Correct j.source o ∧
      rebuild j.source o.layout file.size = some ref ∧
      observations o = observations ref ∧
      (∀ f ∈ o.image.fields, read (bytes file) f.file f.width =
        read ref.image.bytes f.file f.width) ∧
      (∀ l size other, rebuild j.source l size = some other →
        observations o = observations other)
  | .rejected prior after =>
    prior = after ∧ ∃ i parts,
      decode a.source.regular a.source.archive a.source.setting = .ok (i,parts) ∧ ¬Sound i

theorem accept_sound {a : Attempt} {c : Cache} {result}
    (ok : accept c a = .ok result) : Certified a := by
  unfold accept at ok
  unfold Certified
  cases act : a.seen with
  | published file =>
    rw [act] at ok
    cases src : a.source.read with
    | error e => simp [src,Bind.bind,Except.bind] at ok
    | ok job =>
      cases r : audit job (a.external ++ c) file with
      | error e => simp [src,r,Bind.bind,Except.bind] at ok
      | ok out =>
        obtain ⟨pl,b,n,h⟩ := audited r
        obtain ⟨ref,full,obs,fields⟩ := direct r
        exact ⟨job,out,ref,rfl,pl,b,n,h,full,obs,fields,
          fun _ _ _ fresh => equivalent h (rebuild_correct h.resolved fresh)⟩
  | rejected prior after =>
    rw [act] at ok
    cases d : decode a.source.regular a.source.archive a.source.setting with
    | error e => simp [d,Bind.bind,Except.bind] at ok
    | ok pair =>
      obtain ⟨i,parts⟩ := pair
      simp only [d,Bind.bind,Except.bind,need] at ok
      by_cases test : (!valid i && decide (prior.data = after.data)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at test
        have same := test.2
        refine ⟨?_,i,parts,rfl,?_⟩
        · cases prior; cases after; simp_all
        · intro sound
          have yes := (valid_exact i).mpr sound
          simp [yes] at test
      · simp [test] at ok

def replay : Cache → List Attempt → ResultOf Cache
  | c, [] => .ok c
  | c, a::rest => do
    let next ← accept c a
    replay next.1 rest

/-- Includes edits, reversions, full-link retries and failures in any
order. Neither the initial cache nor any later supplied row is trusted. -/
theorem from_bytes {initial final : Cache} {xs : List Attempt}
    (ok : replay initial xs = .ok final) : ∀ a ∈ xs, Certified a := by
  induction xs generalizing initial with
  | nil => simp
  | cons a rest ih =>
    rw [replay] at ok
    cases step : accept initial a with
    | error e => simp [step,Bind.bind,Except.bind] at ok
    | ok next =>
      rw [step] at ok
      exact List.forall_mem_cons.mpr ⟨accept_sound step, ih ok⟩

/-- Any producer's choice of cached fields is admissible exactly when
every omitted field already has its required new representation. -/
theorem omissions {a : Attempt} (h : Certified a) {file : ByteArray}
    (event : a.seen = .published file) (old : File) (keep : Field → Bool) :
    ∃ j l, a.source.read = .ok j ∧ placements j file = .ok l ∧
      let fs := plan j.source l (oracle j.source.input)
      ((∀ f ∈ fs, read (queue old (writes keep fs)) f.file f.width =
          read (bytes file) f.file f.width) ↔ ∀ f ∈ fs, keep f → Holds old f) := by
  rw [Certified,event] at h
  obtain ⟨j,o,_,src,pl,b,_,cert,_⟩ := h
  refine ⟨j,o.layout,src,pl,?_⟩
  dsimp
  rw [← cert.fields,← b,← closure_iff old cert.valid.1.2]
  exact forall_congr' fun f => forall_congr' fun mem => by rw [cert.valid.2 f mem]; rfl

/-- A successful producer provides a feasible fallback placement.
Even an arbitrary prior image, cache, supplemental rows and proposed
placement cannot then lead to a refusal or to a different observation.
This is a property of the verified execution policy. -/
theorem replayable {a : Attempt} (h : Certified a) {file : ByteArray}
    (event : a.seen = .published file) :
    ∃ j o, a.source.read = .ok j ∧ placements j file = .ok o.layout ∧
      o.image.bytes = bytes file ∧ Correct j.source o ∧
      ∀ (old : State) proposal n reuse extra,
        let job : Revision := ⟨j.source,proposal,n,o.layout,file.size,reuse,extra⟩
        let result := step old job
        result.1 ≠ .refused ∧ Correct j.source result.2.out ∧
          observations result.2.out = observations o := by
  rw [Certified,event] at h
  obtain ⟨j,o,ref,src,pl,b,_,cert,full,_,_⟩ := h
  refine ⟨j,o,src,pl,b,cert,?_⟩
  intro old proposal n reuse extra job result
  have d : Decision old job result.1 result.2 := step_exact _ _
  cases r : result.1 with
  | refused =>
    rw [r] at d
    rcases d.2 with bad | no
    · exact False.elim (bad cert.resolved)
    · change rebuild j.source o.layout file.size = none at no
      rw [full] at no
      contradiction
  | patch | full =>
    rw [r] at d
    exact ⟨by decide, d.1, equivalent d.1 cert⟩

end LinkObjects
