import RelrProgramBounds
import RelrRelaStep

/-! Recheck the file and requested symbol rebuild on every step. Failures
before the editor opens are reported, without fabricating a RELR report. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay

/-- The caller supplies patch data. Bind it to the section directory in
the current snapshot, including after a previous queue changed the file. -/
structure Update extends Replay.Request where
  settings : Changes.Settings
  exports : Option Changes.Candidates.Patch

def Update.bind (u : Update) (parts : Option Directory.Parts) : Option Bound :=
  (parts.bind (Changes.resolve u.settings u.exports)).map fun plan => ⟨u.toRequest, plan⟩

private theorem boundPlt (s : Bytes) (u : Update) (e : Bound)
    (small : s.val.length < 2^64) (bound : u.bind (Directory.expected s) = some e) :
    Changes.TableRoom (lazyRows e.plan.plt) := by
  cases dir : Directory.spec s with
  | none => simp [Update.bind, Directory.expected, dir] at bound
  | some t =>
    have room : Changes.TableRoom (lazyRows (Directory.parts s t).plt) :=
      pltRoom s _ small
    simp only [Update.bind, Directory.expected, dir, Option.map_some, Option.bind_some,
      Option.map_eq_some_iff] at bound
    obtain ⟨plan, h, rfl⟩ := bound
    cases patch : Changes.requested (Directory.parts s t) u.exports <;>
      simp [Changes.resolve, patch] at h
    · subst plan
      exact room
    · obtain ⟨_, _, rfl⟩ := h
      exact room

def HeaderOK (s : Bytes) : Prop :=
  identityOK s ∧ 64 ≤ s.val.length ∧ Sections.extent s (field s 40 8) (field s 60 2)

instance (s : Bytes) : Decidable (HeaderOK s) := by
  unfold HeaderOK identityOK Sections.extent
  split <;> infer_instance

-- shstrndx is the last required read even for an ELF without sections.
def checkHeader (s : Bytes) : Result Bool := do
  let identity ← identify s
  if identity.isSome then
    let index ← u16_at s 62#usize
    if index.isSome then Sections.headers s else ok false
  else ok false

theorem checkHeaderEq (s : Bytes) : checkHeader s = ok (decide (HeaderOK s)) := by
  obtain ⟨o, run, eq⟩ := returned (elfIdentity s)
  cases o with
  | none =>
    have bad : ¬identityOK s := by simpa using eq.symm
    simp [checkHeader, run, HeaderOK, bad]
  | some u =>
    have good := eq.mp (by cases u; rfl)
    by_cases header : 64 ≤ s.val.length
    · obtain ⟨i, index, _⟩ := read16 s 62#usize (by simp; omega)
      obtain ⟨v, check, h⟩ := returned (sectionBounds s header)
      simp only [checkHeader, run, index, check, bind_ok, Option.isSome_some, ite_true, ok.injEq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, h]
      simp [HeaderOK, good, header]
    · simp [checkHeader, run, short16 s 62#usize (by simp; omega), HeaderOK, header]

#print axioms checkHeaderEq

def android : Option decode.Dynamic → Bool
  | none => false
  | some d => (entry d 0x6000000f#u64).isSome || (entry d 0x60000011#u64).isSome

theorem supportedEq (d : Option decode.Dynamic) :
    supported d = ok (if android d then .Err (toStr "packed dynamic relocations are not re-placed")
      else .Ok ()) := by
  cases d with
  | none => simp [supported, android, core.option.Option.as_ref, core.option.Option.is_some_and]
  | some d =>
    simp [supported, android, core.option.Option.as_ref, core.option.Option.is_some_and,
      supported.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DynamicBool.call_once, dynamicGet]
    split <;> simp_all
    split <;> rfl

def OpenOK (s : Bytes) : Prop :=
  HeaderOK s ∧ (ProgramOK s ∧ directoryReadable s (programs s)) ∧
    android (imageFromBytes s).parsed.dynamic = false

instance (s : Bytes) : Decidable (OpenOK s) := by unfold OpenOK; infer_instance

def checkImage (s : Bytes) : Result Bool := do
  let valid ← checkHeader s
  let opened ← if valid then reopen s else ok none
  match opened with
  | none => ok false
  | some img =>
    let check ← supported img.parsed.dynamic
    match check with
    | .Ok _ => ok true
    | .Err _ => ok false

theorem checkImageEq (s : Bytes) (space : HeaderOK s → s.val.length + 8 ≤ Std.Usize.max)
    (room : HeaderOK s → ProgramOK s → ScanRoom (programs s)) :
    checkImage s = ok (decide (OpenOK s)) := by
  by_cases valid : HeaderOK s
  · obtain ⟨_, read, rfl⟩ := returned (reopenExact s valid.2.1 (space valid) (room valid))
    by_cases good : ProgramOK s ∧ directoryReadable s (programs s)
    · simp only [checkImage, checkHeaderEq, decide_eq_true valid, bind_ok, ite_true, read,
        ite_eq_left good, supportedEq]
      cases h : android (imageFromBytes s).parsed.dynamic <;> simp [OpenOK, valid, good, h]
    · simp [checkImage, checkHeaderEq, valid, read, OpenOK, good]
  · simp [checkImage, checkHeaderEq, valid, OpenOK]

#print axioms supportedEq
#print axioms checkImageEq

inductive Admission where
  | invalidElf
  | rejectedPlan
  | ready (e : Bound)

def preflight (s : Bytes) (u : Update) : Admission :=
  if OpenOK s then
    if (Changes.Refills.spec u.settings.refills).isSome then
      (u.bind (Directory.expected s)).elim .rejectedPlan .ready
    else .rejectedPlan
  else .invalidElf

noncomputable def inspect (s : Bytes) (u : Update) : Result Admission := do
  let valid ← checkImage s
  if valid then
    -- A slot allocation can fail before even a packed-only edit starts.
    let slots ← Changes.Refills.build u.settings.refills
    if slots.isSome then
      let dir ← Directory.locate s
      match dir with
      | none => ok .rejectedPlan
      | some parts =>
        let plan ← Changes.resolveRust u.settings u.exports parts
        match plan with
        | none => ok .rejectedPlan
        | some p => ok (.ready ⟨u.toRequest, p⟩)
    else ok .rejectedPlan
  else ok .invalidElf

theorem inspectEq (s : Bytes) (u : Update)
    (space : HeaderOK s → s.val.length + 8 ≤ Std.Usize.max)
    (room : HeaderOK s → ProgramOK s → ScanRoom (programs s)) :
    inspect s u = ok (preflight s u) := by
  by_cases valid : OpenOK s
  · simp only [inspect, checkImageEq s space room, decide_eq_true valid, bind_ok, ite_true,
      preflight, ite_eq_left valid, Changes.Refills.buildEq]
    by_cases slots : (Changes.Refills.spec u.settings.refills).isSome
    · simp only [ite_eq_left slots, Directory.locateEq s valid.1.2.1 valid.1.2.2, bind_ok, Update.bind]
      cases Directory.expected s with
      | none => rfl
      | some parts =>
        simp only [Changes.resolveEq, bind_ok, Option.bind_some]
        cases Changes.resolve u.settings u.exports parts <;> rfl
    · simp [slots]
  · simp [inspect, checkImageEq s space room, preflight, valid]

theorem admitted (s : Bytes) (u : Update) (e : Bound)
    (yes : preflight s u = .ready e) : OpenOK s ∧
      (s.val.length < 2^64 → Changes.TableRoom (lazyRows e.plan.plt)) := by
  unfold preflight at yes
  split at yes
  · rename_i ok
    split at yes <;> try contradiction
    cases bound : u.bind (Directory.expected s) with
    | none => rw [bound] at yes; contradiction
    | some x =>
      rw [bound] at yes
      cases yes
      exact ⟨ok, fun small => boundPlt s u _ small bound⟩
  · contradiction

#print axioms inspectEq
end Relr.Extracted.Mixed
