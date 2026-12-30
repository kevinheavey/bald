import LinkReferenceTargets
import LinkReferenceOrigin

/-! A small ordinary link for the merged sections stage. Compute the reference
side separately so both translations can use the same kernel proof. -/
namespace MergeStageExample
open LinkObjects LinkReference LinkPlan
open LinkResolve hiding Demand
open LinkReference.Targets (blank)
set_option maxRecDepth 100000

/-- ELF64 relocatable object from clang's integrated assembler:
`.globl _start; _start: ret; .section .rodata.cst1,"aM",@progbits,1; .byte 42,42`. -/
def object : ByteArray :=
  let words : List Nat := [
    0x10102464c457f,0,0x1003e0001,0,0,0xa8,0x4000000000,0x1000500400000,
    0x2a2ac3,0,0,0,0x2001000000007,0,0,0x5f00747865742e00,0x732e007472617473,0x732e006261747274,
    0x722e006261746d79,0x73632e617461646f,0x3174,0,0,0,0,0,0,0,0,
    0x30000000e,0,0,0x78,0x2b,0,1,0,0x100000001,6,0,0x40,1,0,4,0,
    0x10000001e,18,0,0x41,2,0,1,1,0x200000016,0,0,0x48,0x30,0x100000001,8,0x18]
  ⟨(words.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w / 256^i)).toArray⟩

def demand : Equivalence.Demand :=
  ⟨.ordinary,{regular := [object],options := {archiveMode := .gnu,flavor := some .gnu}},false,[0]⟩

def matchesPart (p : Part) : Bool :=
  p.flags == 18 && p.alignment == 1 && p.size == 2 && p.stride == 1 && Sharing.eligible p &&
    p.block.sites.map Site.addend == [42,42]

def checked (j : Job) : Bool :=
  let u := Named.unframed j
  covers u.source (blank u (u.parts ++ [])) (oracle u.source.input) &&
    u.parts.any (fun p => p.block.id == 3) &&
    u.parts.all fun p => (p.block.sites.all fun a => a.key.isNone) && (p.block.id != 3 || matchesPart p)

def selected (x : Input × List Part × List Absolute) : Bool :=
  let opt := demand.request.options
  -- The only file is selected, after the names of the linker.
  (LinkResolve.select x.1).map LinkResolve.Object.fileSlot == [none,some 0] &&
  -- No part is a table of constructors, and no script gives one another alignment.
  (x.2.1.all fun p => (LinkArrays.legacy p.name).isNone && p.inputAlignment.isNone) &&
  (SectionBounds.requests opt x.1 x.2.1).isEmpty && !WeakDynamic.missing opt x.1 &&
    (Boundaries.missing demand.request x.1 x.2.1).isEmpty && (SectionBounds.Absent.find opt x.1 x.2.1 []).isEmpty &&
    ((selectParts false opt .reference x.1 x.2.1 x.2.2).toOption.map checked).getD false

theorem decoded : (decodeWith [object] [] demand.request.options .reference).toOption.map selected = some true := by
  decide +kernel

private theorem inspected : (Sequence.inspectAll (Packing.ScriptLayout.rules demand.request.options) [object]).isOk = true := by
  decide +kernel

private theorem job_of {r : Request} {j} (valid : r.options.definitions = []) (members : r.members = .ok [])
    (all_ : Sequence.inspectAll (Packing.ScriptLayout.rules r.options) r.regular = .ok ())
    (read : parseWith r.regular [] r.gc r.options .reference = .ok j) : decodedJob r = .ok j := by
  unfold decodedJob
  rw [valid,members]
  have no : Sequence.inspectAll (Packing.ScriptLayout.rules r.options) (selectedMembers r.regular.length [] j.source.input) = .ok () := rfl
  simp only [List.all_nil,Relr.Elf.need,ite_true,Bind.bind,Except.bind,pure,Except.pure,all_,read,no]

/-- The program, and what it was selected from. -/
theorem ordinary_read : ∃ j x, Named.Resolves demand.request {} j ∧ Sound j.source.input ∧ checked j = true ∧ decodeWith [object] [] demand.request.options .reference = .ok x ∧
    selectParts false demand.request.options .reference x.1 x.2.1 x.2.2 = .ok j ∧ (LinkResolve.select x.1).map LinkResolve.Object.fileSlot = [none,some 0] ∧
      ∀ p ∈ x.2.1, LinkArrays.legacy p.name = none ∧ p.inputAlignment = none := by
  have h := decoded
  cases read : decodeWith [object] [] demand.request.options .reference with
  | error => rw [read] at h; cases h
  | ok x =>
    rw [read] at h
    have h : selected x = true := Option.some.inj h
    simp only [selected,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨files,usual⟩,none_⟩,static⟩,plain⟩,absent⟩,made⟩ := h
    cases ran : selectParts false demand.request.options .reference x.1 x.2.1 x.2.2 with
    | error => rw [ran] at made; cases made
    | ok j =>
      rw [ran] at made
      have parsed : parseWith [object] [] false demand.request.options .reference = .ok j := by
        unfold parseWith; rw [read]; exact ran
      have plan := parsed_plan parsed
      obtain ⟨ps,same⟩ := plan.inputs
      have input : j.source.input = x.1 := congrArg Prod.fst (Except.ok.inj (same.symm.trans read))
      have look : ∀ {ε : Type} {a : Except ε Unit}, a.isOk = true → a = .ok () := by
        intro _ a ok; cases a with | error => cases ok | ok => rfl
      have job : decodedJob demand.request = .ok j := job_of rfl rfl (look inspected) parsed
      refine ⟨j,x,?_,plan.sound,made,rfl,ran,files,fun p mp => by simpa using List.all_eq_true.mp usual p mp⟩
      have dec : decodeWith [object] [] demand.request.options .reference = .ok (x.1,x.2.1,x.2.2) := read
      refine ⟨rfl,dec,static.symm,?_,rfl,dec,rfl,(fun _ no => nomatch no),plain.symm,job,by rw [input]⟩
      dsimp only
      rw [none_]
      exact ⟨rfl,absent.symm⟩

theorem ordinary : ∃ j, Named.Resolves demand.request {} j ∧ Sound j.source.input ∧ checked j = true :=
  let ⟨j,_,a,b,c,_⟩ := ordinary_read
  ⟨j,a,b,c⟩

/-- No edit is needed. -/
theorem stays : (match (({} : LinkFinish.Options).object "" false object).run {} with | .ok (none,_) => true | _ => false) = true := by decide +kernel

#print axioms ordinary
#print axioms stays
end MergeStageExample
