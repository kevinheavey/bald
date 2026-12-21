import LinkReferenceLoad
import LinkReferenceScriptInputs
import LinkReferenceThin
import LinkReferenceOrigin

/-! Closed, ordered inputs to the Linux x86-64 reference link. Reject
unsupported semantics rather than silently omit a live contribution. -/
namespace LinkReference
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Placement convention for an absent ELF callback array. -/
inductive ArrayAnchor where
  | code | data

structure Request where
  regular : List ByteArray
  archives : List Archive := []
  gc : Bool := false
  options : LinkOptions := {}
  arrayAnchor : ArrayAnchor := .code

/-- Only ASCII C identifiers admit automatic section bounds. -/
def identifier : List Nat → Bool
  | [] => false
  | c :: cs =>
    let alpha := fun n : Nat => n == 95 || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)
    alpha c && cs.all fun n => alpha n || (48 ≤ n && n ≤ 57)

private def ordinary (rs : Packing.ScriptLayout.Rules) (n : List Nat) (flags kind : Nat) (machine : Nat) : Bool :=
  let riscv := machine == 243
  let name := String.ofList (n.map Char.ofNat)
  let family := fun (base : String) => name == base || name.startsWith (base ++ ".")
  let custom := (machine == 62 && identifier n) || (!n.isEmpty && Packing.ScriptLayout.named rs name)
  match flags &&& 0x407, kind with
  | 0x403, 1 => family ".tdata"
  | 0x403, 8 => family ".tbss"
  | 6, 1 => family ".text" || custom
  | 2, 1 => family ".rodata" || (riscv && family ".srodata") || isUnwind n || custom
  | 2, 0x70000001 => isUnwind n
  | 3, 1 => family ".data" || (riscv && family ".sdata") || custom
  | 3, 14 | 3, 15 | 3, 16 => machine == 62 && (LinkArrays.family n).any (·.kind == kind)
  | 3, 8 => family ".bss" || (riscv && family ".sbss") || custom
  | _, _ => false

def isExceptionTable (name : List Nat) :=
  name == ".gcc_except_table".toList.map Char.toNat ||
    (".gcc_except_table.".toList.map Char.toNat).isPrefixOf name

/-- Reject unsupported allocated sections and executable stack requests
even in archive members which a particular link does not extract. -/
def inspectSections (b : ByteArray) (f : FileInfo) (rs : Packing.ScriptLayout.Rules := [])
    (exceptions := false) : ResultOf Unit := do
  need (f.symbols.toList.all fun sym => sym.sect != shnCommon || sym.binding == 1)
    "expected global COMMON declaration"
  let some strings := f.sections[number b 62 2]? | throw "no section names"
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "bad section names"
  let mut members : List Nat := []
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
        members := id :: members
    if s.flags &&& 2 != 0 && s.size > 0 then
      let a := number b (atHeader+48) 8
      need (ordinary rs name s.flags s.kind (number b 18 2) ||
        (exceptions && s.flags == 2 && s.kind == 1 && isExceptionTable name))
        "expected ordinary code, data, .eh_frame, TLS or a compatible script-selected input"
      need (a == 0 || maxAlignment % a == 0) "invalid section alignment"
    if s.kind == 4 || s.kind == 9 then
      need (s.info > 0 && s.info < f.sections.size) "bad relocation target"

  need (f.sections.toList.all fun s => s.flags &&& 0x200 == 0 || members.contains s.index)
    "section without group"

def inspect (b : ByteArray) (rs : Packing.ScriptLayout.Rules := []) : ResultOf Unit := do
  inspectSections b (← readInfoAs 8 1 b) rs

def Contained (j : Job) :=
  ∀ a ∈ sites j.source (oracle j.source.input),
    ∃ p ∈ j.parts, p.block.id = a.owner ∧ p.zeroFill = false ∧ a.offset + a.kind.form.width ≤ p.size

instance (j : Job) : Decidable (Contained j) := by
  unfold Contained
  infer_instance

/-- A condition on the decoded source, checked before allocating an image. -/
def ScriptFit (j : Job) :=
  (Packing.proposed j).isSome = true ∧
  ∀ s ∈ outputs j, ∀ a ∈ s.placed.group.requested, s.placed.addr = a

instance (j : Job) : Decidable (ScriptFit j) := by
  unfold ScriptFit
  infer_instance

def Supported (j : Job) : Prop :=
  endAt j < 2^47 ∧
  (56 * ((batches j).length + 2) ≤ 65536 ∧ (outputs j).length + 4 < 0xff00 ∧ ScriptFit j) ∧
  (∃ p ∈ j.parts, p.block.id = j.start.sectionId ∧
    partPermissions p = 5 ∧ p.zeroFill = false ∧ j.start.value < p.size) ∧
  (∀ p ∈ j.parts, (partPermissions p = 4 ∨ partPermissions p = 5 ∨ partPermissions p = 6) ∧
    max 1 p.alignment ∣ maxAlignment) ∧
  (directory j).size ≤ Relr.Mapping.limit ∧ Contained j

instance (j : Job) : Decidable (Supported j) := by
  unfold Supported
  infer_instance

/-- The final group of GNU archives is searched as one pool. Each
directory uses offsets relative to its own file. Object numbers continue
across archive boundaries, including members with no exports. -/
def archiveGroup (base : Nat) : List Archive → optParam ReadMode .reference →
    optParam Ar.Reader (@unitFile) → ResultOf (List ByteArray)
  | [], _, _ => pure []
  | b :: rest, mode, decode => do
    let files ← b.lazyMembers base mode decode
    let others ← archiveGroup (base + files.length) rest mode decode
    return files ++ others

def Request.members (r : Request) : ResultOf (List ByteArray) :=
  archiveGroup r.regular.length r.archives

private def decode (r : Request) : ResultOf Job := do
  need (r.options.definitions.all fun a =>
    a.value < 2^64 && a.index == r.options.assignmentIndex a.defn.key) "invalid assignment"
  let members ← r.members
  let rs := Packing.ScriptLayout.rules r.options
  for b in r.regular ++ members do inspect b rs
  parseWith r.regular members r.gc r.options .reference

def prepare (r : Request) : ResultOf Job := do
  let j ← decode r
  if Supported j then return j
  else throw (if r.options.script.isSome then "unsupported script or invalid executable placement"
              else "invalid executable entry or load limit")

theorem supported {r : Request} {j : Job} (ok : prepare r = .ok j) : Supported j := by
  cases h : decode r with
  | error => simp [prepare,h,Bind.bind,Except.bind] at ok
  | ok job =>
    simp only [prepare,h,Bind.bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok
      assumption
    · contradiction

theorem assignment_index {r : Request} {j : Job} (ok : prepare r = .ok j) {a : Assignment}
    (h : a ∈ r.options.definitions) : a.index = r.options.assignmentIndex a.defn.key := by
  obtain ⟨job,parsed,_⟩ := bind_read ok
  obtain ⟨_,checked,_⟩ := bind_read parsed
  unfold need at checked
  split at checked <;> try contradiction
  rename_i pass
  exact eq_of_beq ((Bool.and_eq_true ..).mp (List.all_eq_true.mp pass a h)).2

theorem prepared_inputs {r : Request} {j : Job} (ok : prepare r = .ok j) :
    ∃ ms, r.members = .ok ms ∧ parseWith r.regular ms r.gc r.options .reference = .ok j := by
  obtain ⟨job,parsed,next⟩ := bind_read ok
  split at next
  · simp only [pure,Except.pure,Except.ok.injEq] at next
    subst job
    obtain ⟨_,_,more⟩ := bind_read parsed
    obtain ⟨ms,read,more⟩ := bind_read more
    obtain ⟨_,_,input⟩ := bind_read more
    exact ⟨ms,read,input⟩
  · contradiction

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
