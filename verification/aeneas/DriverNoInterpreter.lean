import DriverNoInterpreterLookup
import DriverRoutePagesHeaders
import Addressed

/-! Project prepare's calls at the interpreter and header_table sites.
Only overwrite the two header decisions and the returned count. The
other fields of the layout, including the dynamic plan, are independent
inputs. The large record constructors are not functionally translated.
See DriverNoInterpreterSites for the corresponding MIR operations. -/
open Aeneas Aeneas.Std Result
open LoadStage LayoutFinished HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open bald_layout_script_phdr_members (interpreter_section)
open bald_layout_section_overlap (header_table)
open bald_layout_section_overlap.bald_layout_segments.headers (has_interp_header has_phdr_header)
namespace DriverNoInterpreter

abbrev Segments := Slice bald_layout_section_overlap.bald_layout_placement.Segment
abbrev Magic := bald_layout_section_overlap.bald_args_elf.Magic
abbrev Plans := alloc.vec.Vec (bald_layout_script_phdr_members.bald_layout_script_types.ScriptSecPlan (σ := Unit))

variable {σ : Type} [bald_output_header_layout.Foreign σ]

/-- The two fields needed by DriverAddressPass.Stores.interp and
DriverRoutePages.Copies.phdr. The input count is the one just before
header_table. In particular we do not assume its output count. -/
def install (x : Layout (σ := σ)) (id : Option From.Id) (table : Bool × Std.U64) : Layout (σ := σ) :=
  { x with synthetic := {x.synthetic with interp_phdr := id},
           image := {x.image with phdr := table.1, phnum := table.2} }

/-- Functional calls on the GNU branch. The unextracted record moves
are the section and plan vectors, the name index and the fields of x.
The dynamic plan contributes its actual candidate, if present. -/
def prepare (x : Layout (σ := σ)) (xs : Slice Step.Section) (names : interpreter_section.closure)
    (plans : Plans) (magic : Magic) (headerless : Bool) (segments : Segments)
    (ends : Std.U64 × Std.U64) (required : Bool) : Result (Layout (σ := σ)) := do
  let picked ← interpreter_section (σ := Unit) (over readSection xs) names plans.slice
    (x.dynamic.info.bind fun d => d.layout.interp_phdr)
  let kept ← match picked with
    | none => ok none
    | some i => do
      let keep ← has_interp_header x.target.lld magic headerless
      ok (if keep then some i else none)
  let phdr ← has_phdr_header kept.isSome x.target.lld magic headerless
  let table ← header_table segments ends (phdr,required) x.image.phnum
  ok (install x kept table)

variable {x : Layout (σ := σ)} {xs : Slice Step.Section} {out : OutSecs}
  {magic : Magic} {headerless required : Bool} {segments : Segments} {ends : Std.U64 × Std.U64}

/-- No hard-coded decision for a static link. A named input with
SHF_ALLOC and bytes really does survive both GNU header tests. -/
theorem decideHeaders (t : OutputLookup.Table out) (same : Preserved out xs)
    (gnu : x.target.lld = false) (info : x.dynamic.info = none) (plans : Plans) (empty : plans.val = [])
    (magic : Magic) (headerless : Bool) (segments : Segments) (ends : Std.U64 × Std.U64) (required : Bool) :
    let id := DriverAddressPass.interpreter xs (OutputLookup.bound out literal)
    id.isSome = true → required = true →
      prepare x xs out.by_name plans magic headerless segments ends required =
        ok (install x id (true,x.image.phnum)) := by
  intro id present req
  have e := translated t same plans.slice (by rw [slice_val,empty])
  change _ = ok id at e
  unfold prepare
  rw [gnu,info,Option.bind_none,e,bind_ok,req]
  obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp present
  rw [hit]
  obtain ⟨phdr,table⟩ := Addressed.loader_kept magic headerless segments ends x.image.phnum
  have allow : has_interp_header false magic headerless = ok true := by simp [has_interp_header]
  simp only [allow,bind_ok,ite_true,Option.isSome_some,phdr,table]

/-- A scriptless serial bin supplies Vec::new. For any later plan vector
copied from it, the call to any on plans cannot execute has_input_bytes.
The dynamic plan's absence belongs to the dynamic-layout proof. -/
theorem static (b : Bins out) (xs : Slice Step.Section) (gnu : x.target.lld = false) (info : x.dynamic.info = none)
    (magic : Magic) (headerless : Bool) (segments : Segments) (ends : Std.U64 × Std.U64) (required : Bool) :
    prepare x xs out.by_name (.new _) magic headerless segments ends required =
      ok (install x none (false,x.image.phnum)) := by
  have e := absent b xs (alloc.vec.Vec.new _ : Plans).slice (by rw [slice_val]; rfl)
  unfold prepare
  rw [gnu,info,Option.bind_none,e]
  rcases ends with ⟨a,b'⟩
  simp [has_phdr_header,has_interp_header,header_table]

/-- The actual result, even if the incoming record had a stale id.
These are the two missing fields and the name condition of
DriverRoutePages.pass, plus the writer projection for every property. -/
theorem delivered (b : Bins out) (same : Preserved out xs) (gnu : x.target.lld = false) (info : x.dynamic.info = none)
    {y : Layout (σ := σ)}
    (run : prepare x xs out.by_name (.new _) magic headerless segments ends required = ok y) :
    OutputLookup.bound out literal = none ∧
    (∀ s ∈ xs.val, NameBytes.bytes s.name ≠ keyBytes) ∧
    y.synthetic.interp_phdr = DriverAddressPass.interpreter xs none ∧
    y.synthetic.interp_phdr = none ∧ y.image.phdr = false ∧ y.image.phnum = x.image.phnum ∧
    (∀ found, HeaderKinds.interpreter (writer y found) = none) ∧
    (HeaderSections.Whole y → ∃ found, bald_output_header_layout.of y = ok (HeaderSections.passed y found) ∧
      (writer y found).dynamic = none ∧ ∀ r, ¬ HeaderKinds.interpreterRow (writer y found) r) := by
  obtain rfl := DefaultStage.inj (run.symm.trans (static b xs gnu info magic headerless segments ends required))
  obtain ⟨miss,no⟩ := missing b same
  refine ⟨miss,no,rfl,rfl,rfl,rfl,fun found => HeaderSections.interpreter_is _ found,fun whole => ?_⟩
  obtain ⟨found,of_,_⟩ := HeaderSections.all whole
  refine ⟨found,of_,?_,?_⟩
  · simp [writer,given,HeaderSections.passed,HeaderSections.tables,install,info]
  · intro r h
    obtain ⟨id,eq,_⟩ := h
    rw [writer,HeaderSections.interpreter_is] at eq
    cases eq

/-- The only assignment to by_name after materialize is in the Some arm
of Iterator::next at prepare block 132. Any body, even one which inserts
a new key, is skipped. -/
theorem noRename {pairs : Renames} (source : Origin pairs) :
    alloc.vec.IntoIteratorSharedVec.into_iter pairs = ok ⟨pairs.deref,0⟩ ∧
    core.slice.iter.IteratorSliceIter.next ⟨pairs.deref,0⟩ = ok (none,⟨pairs.deref,0⟩) := by
  exact ⟨rfl,by simp [core.slice.iter.IteratorSliceIter.next,alloc.vec.Vec.deref,aliases source]⟩

/-- Use the two real arguments to the lookup. The input map is the map
of the binner. The residual copy obligation concerns the name table as a
whole when the rename loop has no iterations. The plan vector can be
changed through mutable slices, which preserve the length of Vec::new.
No premise on lookup, section flags or the incoming synthetic header. -/
theorem handoff (b : Bins out) (xs : Slice Step.Section)
    {pairs : Renames} (source : Origin pairs) {names : interpreter_section.closure}
    (copy : core.slice.iter.IteratorSliceIter.next ⟨pairs.deref,0⟩ = ok (none,⟨pairs.deref,0⟩) →
      names = out.by_name)
    {plans : Plans} (length : plans.val.length = (alloc.vec.Vec.new _ : Plans).val.length)
    (gnu : x.target.lld = false) (info : x.dynamic.info = none)
    (magic : Magic) (headerless : Bool) (segments : Segments) (ends : Std.U64 × Std.U64) (required : Bool) :
    ∃ y, prepare x xs names plans magic headerless segments ends required = ok y ∧
      Interpreter.by_name (σ := Unit) names = ok none ∧
      y.synthetic.interp_phdr = DriverAddressPass.interpreter xs (OutputLookup.bound out literal) ∧
      y.synthetic.interp_phdr = none ∧ y.image.phdr = false ∧
      y.image.phnum = x.image.phnum ∧ ∀ found, HeaderKinds.interpreter (writer y found) = none := by
  have eq : plans = .new _ := (alloc.vec.Vec.eq_iff _ _).mpr (List.length_eq_zero_iff.mp length)
  rw [copy (noRename source).2,eq,miss b]
  exact ⟨_,static b xs gnu info magic headerless segments ends required,
    (lookup _).trans (congrArg ok (miss b)),rfl,rfl,rfl,rfl,fun found => HeaderSections.interpreter_is _ found⟩

#print axioms noRename
#print axioms handoff
#print axioms decideHeaders
#print axioms static
#print axioms delivered
end DriverNoInterpreter
