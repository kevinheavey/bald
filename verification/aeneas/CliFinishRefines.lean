import CliFinish
import CliInputsRefines
import CliArchiveRefines

/-! The final output kind applies to the entire slice of parsed inputs.
The loop is extracted with an arbitrary kind payload. We connect its
records field by field to those constructed by the parser. -/
open Aeneas Aeneas.Std Result cli_finish
namespace CliFinish.Extracted

variable {K : Type}

private def force (x : Input K) := { x with link_static := true }

private theorem update (inputs : Slice (Input K)) :
    finish_library_search_loop ⟨inputs, 0⟩ (fun it => it) ⦃ out =>
      out.slice.val = inputs.val.map force ⦄ := by
  unfold finish_library_search_loop
  cases contents : inputs.val with
  | nil =>
    rw [loop.eq_1]
    simp [finish_library_search_loop.body, core.slice.iter.IteratorIterMut.next, contents, WP.spec_ok]
  | cons x xs =>
    rw [← contents]
    let _ : Inhabited (Input K) := ⟨x⟩
    apply WP.spec_mono (core.slice.iter.IterMut.loop_updateBody.spec
      (fun row => ok (force row)) (fun _ row y => y = force row)
      finish_library_search_loop.body ⟨inputs, 0⟩ rfl (fun _ _ => by simp [WP.spec_ok]) (by
        intro it back
        unfold finish_library_search_loop.body core.slice.iter.IterMut.updateBody
        fcongr 1
        funext ⟨option, _, _⟩
        cases option <;> simp [uncurry, force]))
    rintro out ⟨len, each⟩
    change out.slice.val.length = inputs.val.length at len
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    simp only [List.length_map] at hj
    simpa only [List.getElem_map, getElem!_pos out.slice.val i hi, getElem!_pos inputs.val i hj] using each i hj

theorem finish (inputs : Slice (Input K)) (relocatable : Bool) :
    finish_library_search inputs relocatable ⦃ out =>
      out.val = inputs.val.map (fun x => { x with link_static := relocatable || x.link_static }) ⦄ := by
  cases relocatable
  · simp [finish_library_search, WP.spec_ok]
  · simp only [finish_library_search, ↓reduceIte, MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      core.slice.Slice.iter_mut, bind_ok]
    apply WP.spec_bind (update inputs)
    intro out post
    simp [post, WP.spec_ok, force]

open bald_args_state
variable {σ : Type} [Payloads σ]

private abbrev Original := bald_args_common.Input
private abbrev Row := cli_finish.Input bald_args_common.InputKind

def pack (x : Original) : Row :=
  ⟨x.kind, x.direct, x.script_applied, x.as_needed, x.copy_needed, x.whole_archive, x.weak, x.lazy,
   x.binary, x.link_static, x.group⟩

def unpack (x : Row) : Original :=
  ⟨x.kind, x.direct, x.script_applied, x.as_needed, x.copy_needed, x.whole_archive, x.weak, x.lazy,
   x.binary, x.link_static, x.group⟩

theorem records (inputs : Slice Original) (relocatable : Bool) :
    finish_library_search (Slice.from (inputs.val.map pack) (by simp)) relocatable
      ⦃ out => out.val.map unpack =
        inputs.val.map (fun x => { x with link_static := relocatable || x.link_static }) ⦄ := by
  apply WP.spec_mono (finish _ _)
  intro out post
  rw [post, Slice.from_val, List.map_map, List.map_map]
  rfl

/-! From local snapshots to final parser records. The snapshots supply
the other positional flags. The delimiter state supplies both the group
and lazy bits, and finalization supplies the one retroactive override. -/
open CliArchive.Extracted

structure Request where
  state : InputState
  direct : Bool
  kind : bald_args_common.InputKind
  archive : CliArchive.State

def Request.valid (x : Request) :=
  x.state.groups = groups x.archive ∧ Bounded x.archive

def Request.read (x : Request) := InputState.input x.direct x.state x.kind

def record (relocatable : Bool) (x : Request) : bald_args_common.Input :=
  { kind := x.kind, direct := x.direct, script_applied := false
    as_needed := x.state.as_needed, copy_needed := x.state.copy_needed
    whole_archive := x.state.whole_archive, weak := false, lazy := x.archive.lazyInput
    binary := x.state.binary_format, link_static := relocatable || x.state.link_static
    group := counter x.archive.operand }

theorem capture (x : Request) (h : x.valid) : x.read = ok (record false x) := by
  simp [Request.read, InputState.input, h.1, lazyOperand, (stamp _ h.2).1, record]

private theorem reachable {s t : CliArchive.State} (h : Bounded s)
    (es : List CliArchive.Edge) (hs : decisions s es = .ok t) : Bounded t := by
  induction es generalizing s with
  | nil => cases hs; exact h
  | cons e es ih =>
    rw [decisions] at hs
    cases he : CliArchive.advance s e with
    | error f => simp [he, Except.bind] at hs
    | ok u =>
      rw [he] at hs
      exact ih (bounded s u e h he) hs

/-- Apply only the delimiter events preceding one operand. GNU can
stop at an immediate error. A deferred error does not prevent stamping. -/
def inputAt (lld : Bool) (es : List CliArchive.Edge) (base : InputState)
    (direct : Bool) (kind : bald_args_common.InputKind) :
    Result (Except Str bald_args_common.Input) := do
  let start ← bald_args_brackets.InputGroups.new lld
  let result ← execute start es
  match result with
  | .error msg => ok (.error msg)
  | .ok g =>
    let x ← InputState.input direct { base with groups := g } kind
    ok (.ok x)

theorem afterPrefix (lld : Bool) (es : List CliArchive.Edge) (base : InputState)
    (direct : Bool) (kind : bald_args_common.InputKind) :
    inputAt lld es base direct kind = ok
      (match decisions (CliArchive.initial lld) es with
       | .error f => .error (reason f)
       | .ok s => .ok (record false ⟨base, direct, kind, s⟩)) := by
  have initial : Bounded (CliArchive.initial lld) := by cases lld <;> simp [Bounded, CliArchive.initial]
  rw [inputAt, start, bind_ok, sequence _ _ initial, bind_ok]
  cases he : decisions (CliArchive.initial lld) es with
  | error => rfl
  | ok s =>
    have h := reachable initial es he
    simp [expected, InputState.input, lazyOperand, (stamp _ h).1, record]

theorem prepare (xs : List Request) (relocatable : Bool) (fits : xs.length ≤ Std.Usize.max)
    (h : ∀ x ∈ xs, x.valid) :
    ∃ inputs : Slice bald_args_common.Input, xs.mapM Request.read = ok inputs.val ∧
      cli_finish.finish_library_search (Slice.from (inputs.val.map pack) (by simp)) relocatable
        ⦃ out => out.val.map unpack = xs.map (record relocatable) ⦄ := by
  refine ⟨Slice.from (xs.map (record false)) (by simpa using fits), ?_, ?_⟩
  · rw [Slice.from_val]
    clear fits
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at h
      simp [List.mapM_cons, capture x h.1, ih h.2]
      rw [map_eq_bind_pure_comp]
      simp [pure]
  · apply WP.spec_mono (records _ _)
    intro out post
    rw [post, Slice.from_val, List.map_map]
    rfl

end CliFinish.Extracted
