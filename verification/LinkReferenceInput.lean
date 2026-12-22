import LinkReferenceLoad
import LinkReferenceOrdinary
import LinkReferenceThin
import LinkReferenceOrigin

/-! Closed, ordered inputs to the Linux x86-64 reference link. Reject
unsupported semantics rather than silently omit a live contribution. -/
namespace LinkReference
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Empty array and IPLT positions must use one convention throughout
an image. The writer uses code. Only the external audit tries the
other placements when a producer emits different empty ranges. -/
inductive ArrayAnchor where
  | code | data | header | afterInit

structure Request where
  regular : List ByteArray
  archives : List Archive := []
  gc : Bool := false
  options : LinkOptions := {}
  arrayAnchor : ArrayAnchor := .code

/-- Reject unsupported allocated sections and executable stack requests
in every regular input and every extracted archive member. -/
def inspectSections (b : ByteArray) (f : FileInfo) (rs : Packing.ScriptLayout.Rules := some ([],false))
    (exceptions := false) : ResultOf Unit := do
  need (f.symbols.toList.all fun sym => !isCommon sym.sect || sym.binding == 1)
    "expected global COMMON declaration"
  let some strings := f.sections[sectionNames b]? | throw "no section names"
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "bad section names"
  let mut members : Std.HashSet Nat := {}
  for s in f.sections do
    let atHeader := number b 40 8 + s.index*64
    let name ← nameAt b strings (number b atHeader 4)
    if name == ".note.GNU-stack".toList.map Char.toNat then
      need (s.flags == 0 && s.size == 0) "unsupported stack request"
    if s.kind == 17 then
      need (s.flags == 0 && s.stride == 4) "invalid section group header"
      for i in [1:s.size/4] do
        let id := number b (s.start+i*4) 4
        let some t := f.sections[id]? | throw "bad member"
        need (id > s.index && t.flags &&& 0x200 != 0 && !members.contains id) "invalid group membership"
        members := members.insert id
    if name == LinkProperty.name then need (s.kind == 7) "invalid GNU property section"
    if LinkProperty.note s name then
      let _ ← LinkProperty.read b f strings
    else if name == LinkNote.buildId && s.flags &&& 2 != 0 then
      need (LinkNote.previousId b f s) "invalid input build ID"
    else if !excluded s && s.flags &&& 2 != 0 && (s.size > 0 || emptyAnchor b strings f s) then
      let a := number b (atHeader+48) 8
      need (ordinarySection rs name s.flags s.kind (number b 18 2) ||
        (exceptions && (s.flags == 2 || s.flags == 0x202) && s.kind == 1 && isExceptionTable name))
        "expected ordinary code, data, .eh_frame, TLS or a compatible script-selected input"
      need (a == 0 || maxAlignment % a == 0) "invalid section alignment"
      if number b 18 2 == 62 && startup name s.flags then
        need (a ≤ page && s.flags &&& outputMask == 6) "unsupported startup fragment layout"
    if s.relocations then
      need (s.info > 0 && s.info < f.sections.size) "bad relocation target"

  need (f.sections.toList.all fun s => s.flags &&& 0x200 == 0 || members.contains s.index)
    "section without group"

def inspect (b : ByteArray) (rs : Packing.ScriptLayout.Rules := none) : ResultOf Unit := do
  inspectSections b (← readInfoAs 8 1 b) rs

namespace Sequence

def inspectAll (rs : Packing.ScriptLayout.Rules) : List ByteArray → ResultOf Unit
  | [] => pure ()
  | b :: tail => do
    inspect b rs
    inspectAll rs tail

theorem inspectAll_exact {files : List ByteArray} {rs : Packing.ScriptLayout.Rules} :
    inspectAll rs files = .ok () ↔ ∀ f ∈ files, inspect f rs = .ok () := by
  induction files with
  | nil => simp [inspectAll,pure,Except.pure]
  | cons f fs ih =>
    cases h : inspect f rs <;> simp [inspectAll,h,Bind.bind,Except.bind,ih]

end Sequence

/-- Membership is decided by the selected physical slots. Comparing
names or payload bytes would conflate repeated archive members. -/
def selectedMembers (base : Nat) (files : List ByteArray) (i : Input) :=
  let slots := (select i).filterMap Object.fileSlot
  files.indexed.filterMap fun (n,b) => if slots.contains (base+n) then some b else none

theorem selected_member_slot {base files i b} : b ∈ selectedMembers base files i ↔
    ∃ n, files[n]? = some b ∧ some (base+n) ∈ (select i).map Object.fileSlot := by
  simp only [selectedMembers,List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨⟨n,data⟩,here,chosen⟩
    split at chosen <;> try contradiction
    rename_i live
    cases chosen
    exact ⟨n,List.mk_mem_indexed_iff_getElem?.mp here,
      List.mem_filterMap.mp (List.contains_iff_mem.mp live)⟩
  · rintro ⟨n,here,live⟩
    refine ⟨(n,b),List.mk_mem_indexed_iff_getElem?.mpr here,?_⟩
    simp [List.mem_filterMap,live]

def Contained (j : Job) :=
  ∀ a ∈ sites j.source (oracle j.source.input),
    ∃ p ∈ j.parts, p.block.id = a.owner ∧ p.zeroFill = false ∧ a.offset + a.kind.form.width ≤ p.size

/-- Check only the parts with this owner ID. Keep all matches
so the result also agrees on malformed layouts with duplicate IDs. -/
def containedSites (j : Job) :=
  let owners := LinkBuckets.build (fun p : Part => p.block.id) j.parts
  (sites j.source (oracle j.source.input)).all fun a =>
    (LinkBuckets.get owners a.owner).any fun p =>
      !p.zeroFill && a.offset + a.kind.form.width ≤ p.size

theorem containedSites_iff (j : Job) : containedSites j ↔ Contained j := by
  simp [Contained,containedSites,LinkBuckets.exact_rows]

instance (j : Job) : Decidable (Contained j) :=
  decidable_of_iff _ (containedSites_iff j)

/-- A condition on the decoded source, checked before allocating an image. -/
def ScriptFit (j : Job) :=
  (Packing.proposed j).isSome = true ∧
  (∀ s ∈ outputs j, ∀ a ∈ s.placed.group.requested, s.placed.addr = a) ∧
  ScriptFill.Ready j

instance (j : Job) : Decidable (ScriptFit j) := by
  unfold ScriptFit
  infer_instance

def ProgramFit (j : Job) :=
  56 * phCount j ≤ 65536 ∧ ∀ r ∈ regions j, r.program.SafeTail

instance (j : Job) : Decidable (ProgramFit j) := by unfold ProgramFit; infer_instance

def Supported (j : Job) : Prop :=
  endAt j < 2^47 ∧
  (ProgramFit j ∧ (outputTables j).encodable = true ∧ ScriptFit j) ∧
  (∃ p ∈ j.parts, p.block.id = j.start.sectionId ∧
    partPermissions p = 5 ∧ p.zeroFill = false ∧ j.start.value < p.size) ∧
  (∀ p ∈ j.parts, (partPermissions p = 4 ∨ partPermissions p = 5 ∨ partPermissions p = 6) ∧
    max 1 p.alignment ∣ maxAlignment) ∧
  (directory j).size ≤ Relr.Mapping.limit ∧ Contained j

instance (j : Job) : Decidable (Supported j) := by
  unfold Supported
  infer_instance

/-- The final group of lazy archives is searched as one pool. Each
directory uses offsets relative to its own file. Object numbers continue
across archive boundaries, including members with no exports. -/
def archiveGroup (base : Nat) : List Archive → optParam ReadMode .reference →
    optParam Ar.Reader indexUnit → ResultOf (List ByteArray)
  | [], _, _ => pure []
  | b :: rest, mode, decode => do
    let files ← b.lazyMembers base mode decode
    let others ← archiveGroup (base + files.length) rest mode decode
    return files ++ others

def Request.members (r : Request) : ResultOf (List ByteArray) :=
  archiveGroup r.regular.length r.archives

def decodedJob (r : Request) : ResultOf Job := do
  need (r.options.definitions.all fun a =>
    a.value < 2^64 && a.index == r.options.assignmentIndex a.defn.key) "invalid assignment"
  let members ← r.members
  let rs := Packing.ScriptLayout.rules r.options
  Sequence.inspectAll rs r.regular
  let j ← parseWith r.regular members r.gc r.options .reference
  Sequence.inspectAll rs (selectedMembers r.regular.length members j.source.input)
  return j

def Packing.orderly (j : Job) : Bool :=
  j.options.script.isSome || validOrder [] (ordinary j.parts)

def prepare (r : Request) : ResultOf Job := do
  let j ← decodedJob r
  if Supported j then
    if Packing.orderly j then return j else throw "SHF_LINK_ORDER records cannot follow their owners"
  else throw (if r.options.script.isSome then "unsupported script or invalid executable placement"
              else "invalid executable entry or load limit")

theorem supported {r : Request} {j : Job} (ok : prepare r = .ok j) : Supported j := by
  cases h : decodedJob r with
  | error => simp [prepare,h,Bind.bind,Except.bind] at ok
  | ok job =>
    simp only [prepare,h,Bind.bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · split at ok
      · cases ok
        assumption
      · contradiction
    · contradiction

/-- The final layout keeps every link-order table in owner order. -/
theorem orderly {r : Request} {j : Job} (ok : prepare r = .ok j) : Packing.orderly j := by
  obtain ⟨job,_,next⟩ := bind_read ok
  split at next
  · split at next
    · cases next
      assumption
    · contradiction
  · contradiction

theorem assignment_index {r : Request} {j : Job} (ok : prepare r = .ok j) {a : Assignment}
    (h : a ∈ r.options.definitions) : a.index = r.options.assignmentIndex a.defn.key := by
  obtain ⟨job,parsed,_⟩ := bind_read ok
  obtain ⟨_,checked,_⟩ := bind_read parsed
  unfold need at checked
  split at checked <;> try contradiction
  rename_i pass
  exact eq_of_beq ((Bool.and_eq_true ..).mp (List.all_eq_true.mp pass a h)).2

theorem inspected_inputs {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ ms, r.members = .ok ms ∧ parseWith r.regular ms r.gc r.options .reference = .ok j ∧
      ∀ b ∈ r.regular ++ selectedMembers r.regular.length ms j.source.input,
        inspect b (Packing.ScriptLayout.rules r.options) = .ok () := by
  obtain ⟨job,parsed,next⟩ := bind_read ok
  split at next
  · split at next <;> try contradiction
    simp only [pure,Except.pure,Except.ok.injEq] at next
    subst job
    obtain ⟨_,_,more⟩ := bind_read parsed
    obtain ⟨ms,read,more⟩ := bind_read more
    obtain ⟨_,regular,more⟩ := bind_read more
    obtain ⟨job,input,more⟩ := bind_read more
    obtain ⟨_,archive,eq⟩ := bind_read more
    cases eq
    refine ⟨ms,read,input,?_⟩
    intro b h
    rcases List.mem_append.mp h with h | h
    · exact Sequence.inspectAll_exact.mp regular b h
    · exact Sequence.inspectAll_exact.mp archive b h
  · contradiction

theorem prepared_inputs {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ ms, r.members = .ok ms ∧ parseWith r.regular ms r.gc r.options .reference = .ok j := by
  obtain ⟨ms,read,input,_⟩ := inspected_inputs ok
  exact ⟨ms,read,input⟩

theorem prepared {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ ms, r.members = .ok ms ∧ j.parts.map Part.block = kept j.source (oracle j.source.input) ∧
      Accounted (r.regular ++ ms) j ∧
      ∀ p ∈ j.parts, Allocated j p ∨ ∃ idx b f s, Origin (r.regular ++ ms) p idx b f s := by
  obtain ⟨ms,read,input⟩ := prepared_inputs ok
  exact ⟨ms,read,parse_origin input⟩

def link (r : Request) : ResultOf ByteArray := do
  let j ← prepare r
  let some b := build j | throw "unrepresentable layout or relocation"
  return b

def check (r : Request) (b : ByteArray) : Bool :=
  match prepare r with
  | .error _ => false
  | .ok j => validate j b

def ValidLink (r : Request) (b : ByteArray) :=
  ∃ j, prepare r = .ok j ∧ Executable j b

theorem check_iff (r : Request) (b : ByteArray) :
    check r b = true ↔ ValidLink r b := by
  cases h : prepare r <;> simp [check,ValidLink,h,validate_iff]

set_option maxRecDepth 4096 in
theorem link_iff (r : Request) (b : ByteArray) :
    link r = .ok b ↔ ∃ j, prepare r = .ok j ∧ build j = some b := by
  unfold link
  generalize prepare r = result
  cases result with
  | error => simp [Bind.bind,Except.bind]
  | ok j =>
    simp only [Bind.bind,Except.bind,Except.ok.injEq,exists_eq_left']
    cases build j <;> simp [pure, Except.pure]

theorem link_correct {r : Request} {b : ByteArray} (ok : link r = .ok b) : ValidLink r b := by
  obtain ⟨j,h,w⟩ := (link_iff ..).mp ok
  exact ⟨j,h,build_correct w⟩

theorem link_complete (r : Request) :
    (∃ b, link r = .ok b) ↔ ∃ j, prepare r = .ok j ∧ Buildable j := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨j,h,w⟩ := (link_iff ..).mp h
    exact ⟨j,h,(build_iff j).mp ⟨b,w⟩⟩
  · rintro ⟨j,h,legal⟩
    obtain ⟨b,w⟩ := (build_iff j).mpr legal
    exact ⟨b,(link_iff ..).mpr ⟨j,h,w⟩⟩

end LinkReference
