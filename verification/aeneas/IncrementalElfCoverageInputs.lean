import RelinkCalls

/-! Keep the correspondence of file checks to the actual changed inputs handed to
replacement. Membership alone would allow a single patch to cover two checks. -/
open Aeneas Aeneas.Std Result ParseRun
open bald_fast_relink_cache
open bald_fast_relink_plan (ChangedInput)
open bald_fast_relink_plan.input (FileCheck InputManifest)
open bald_fast_relink_inspect (Build Inspected)
open RelinkSweep RelinkInspect
namespace IncrementalElfCoverage

variable {σ : Type} [Foreign σ] [Calls σ]

/-- A rename has both a recorded and a current path. -/
abbrev Key := List Std.U8 × List Std.U8

def recorded (c : FileCheck) : Key := (c.cache_path.val,c.path.val)

def returned (p : ChangedInput) : Key :=
  (alloc.string.String.bytes p.cache_path,alloc.string.String.bytes p.path)

/-- In the translation, the callback has no body and copies both paths in
`bald_fast_relink_inspect::new_bytes`. Only successful calls matter. -/
def Copies (build : Build ChangedInput) : Prop :=
  ∀ {par c data hash time p}, build.patch par c data hash time = ok (.Ok p) →
    returned p = recorded c

open Classical in
noncomputable def edits (diff : Key → Prop) (checks : List FileCheck) : List Key :=
  checks.filterMap fun c => if diff (recorded c) then some (recorded c) else none

/-- Refine the two ordered passes together, consuming one inspection precisely
when the sweep produces a candidate. Repairs of metadata consume no patch. -/
private theorem ordered {closed fixed elf} {build : Build ChangedInput} {checks verdicts items}
    {diff : Key → Prop} (copies : Copies build)
    (stable : ∀ c ∈ checks, Checked closed build [] fixed elf c → ¬diff (recorded c))
    (all : List.Forall₂ (fun c v => bald_fast_relink_sweep.file_verdict c fixed elf = ok (some v))
      checks verdicts)
    (settled : List.Forall₂ (Settled closed build) ((checks.zip verdicts).filterMap candidate) items) :
    (edits diff checks).Sublist ((patches items).map returned) := by
  classical
  induction all generalizing items with
  | nil => exact List.nil_sublist _
  | @cons c v cs vs judge _ ih =>
    have quiet := stable c (by simp)
    have rest {items} := ih (items := items) (fun x hx => stable x (by simp [hx]))
    obtain ⟨v,seen⟩ := v
    simp only [List.zip_cons_cons,List.filterMap_cons,candidate] at settled
    simp only [edits,List.filterMap_cons]
    cases v with
    | Unchanged =>
      rw [ite_eq_right (quiet (.swept judge))]
      exact rest settled
    | Candidate kind =>
      dsimp only at settled
      cases settled with
      | cons first tail =>
        have next := rest tail
        cases first with
        | patched free got hash built =>
          simp only [patches,List.filterMap_cons,List.map_cons,copies built]
          by_cases h : diff (recorded c)
          · rw [ite_eq_left h]
            exact .cons_cons _ next
          · rw [ite_eq_right h]
            exact .cons _ next
        | @streamed repair _ _ kind same =>
          rw [ite_eq_right (quiet (.read (item := .Repair repair) rfl (.streamed kind same) (by simp)))]
          exact next
        | @hashed repair _ _ kind got view size hash =>
          rw [ite_eq_right (quiet (.read (item := .Repair repair) rfl (.hashed kind got view size hash) (by simp)))]
          exact next

/-- Each semantically edited occurrence appears in order in the returned vector.
The filesystem and interpretation premises apply only to this manifest.
In particular, metadata or digest equality is not a theorem about bytes. -/
theorem inputs (order : InOrder σ) {par cache loaded} {manifest : InputManifest}
    {reads retry} {build : Build ChangedInput} {plan files}
    {hashes cached now moved} {diff : Key → Prop}
    (run : prove_inputs par cache loaded manifest reads retry build = ok (.Ok (plan,files)))
    (copies : Copies build)
    (disk : Present hashes cached now moved loaded manifest)
    (same : ∀ c ∈ manifest.files.val, ∀ seen, now c.path = some seen →
      RelinkAllowed.Same hashes (note c) seen → ¬diff (recorded c)) :
    (edits diff manifest.files.val).Sublist (files.val.map returned) := by
  unfold prove_inputs at run
  peel run with o found
  peel run with r supplied
  pass run with output is
  subst is
  cases ParseRun.supplied supplied
  peel run with bad refused
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with r1 into
    simp at run
  peel run with r1 kept
  pass run with copied is
  subst is
  peel run with _u told
  peel run with fixed asked
  peel run with plain chosen
  peel run with elf given
  peel run with o2 swept
  peel run with r2 supplied
  pass run with candidates is
  subst is
  cases ParseRun.supplied supplied
  peel run with _u told
  peel run with inspected looked
  cases inspected with
  | Err miss =>
    dsimp only at run
    peel run with keep wanted
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with read left
      simp at run
    · simp at run
  | Ok inspection =>
    dsimp only at run
    peel run with i sliced
    peel run with m mapped
    peel run with v copied
    peel run with plan made
    cases ParseRun.same run
    obtain ⟨_,vs,all,selected⟩ := sweep_known swept
    obtain ⟨items,settled,collected⟩ := RelinkInspect.inspected order looked
    simp [alloc.vec.Vec.deref,selected] at settled
    rw [collected.patches]
    refine ordered copies ?_ all settled
    intro c mem checked
    obtain ⟨seen,here,equal⟩ | ⟨_,p,hp,_⟩ := input_allowed disk mem checked
    · exact same c mem seen here equal
    · simp at hp

#print axioms inputs
end IncrementalElfCoverage
