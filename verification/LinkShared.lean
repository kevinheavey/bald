import LinkReferenceEquivalence
import LinkReferenceTargets

/-! Two small objects that share `.text`, `.data` and `.bss`, and what the reference reads in them. A COMMON symbol joins `.bss`, and the empty `.bss` of
the second object is no part of the program. `ArrangeWitness` shows for this link that the assumptions of stage 83 hold together. This part is
apart because it takes gigabytes of memory, and is the same for every translation of Bald. -/
namespace LinkShared
open LinkObjects LinkReference LinkPlan
open LinkResolve hiding Demand
open LinkReference.Targets (blank)
set_option maxRecDepth 100000

def bytesOf (ws : List Nat) : ByteArray := ⟨(ws.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w / 256^i)).toArray⟩

/-- `_start` is a `ret`, `.data` and `.bss` have one byte each, and the symbol `c` has eight bytes in COMMON. -/
def first : ByteArray := bytesOf [
  0x10102464c457f,0,0x1003e0001,0,0,0x40,0x4000000000,0x5000600400000,0,0,0,0,0,0,0,0,0x10000000a,6,0,0x208,1,0,1,0,
  0x100000010,3,0,0x209,1,0,1,0,0x800000016,3,0,0x20a,1,0,1,0,0x20000001b,0,0,0x1c0,0x48,0x100000005,8,0x18,
  0x300000023,0,0,0x20a,0x2b,0,1,0,0,0,0,0x1001000000001,0,0,0xfff2001100000008,8,8,0x726174735f0005c3,
  0x7865742e00630074,0x617461642e0074,0x79732e007373622e,0x74732e006261746d,0x62617472]
/-- `f` is a `ret`, `.data` has one byte, and `.bss` is empty. -/
def second : ByteArray := bytesOf [
  0x10102464c457f,0,0x1003e0001,0,0,0x40,0x4000000000,0x5000600400000,0,0,0,0,0,0,0,0,0x100000003,6,0,0x1f0,1,0,1,0,
  0x100000009,3,0,0x1f1,1,0,1,0,0x80000000f,3,0,0x1f2,0,0,1,0,0x200000014,0,0,0x1c0,0x30,0x100000005,8,0x18,
  0x30000001c,0,0,0x1f2,0x24,0,1,0,0,0,0,0x1001000000001,0,0,0x65742e00660006c3,0x617461642e007478,0x732e007373622e00,
  0x732e006261746d79,0x6261747274]

/-- What the command `-static -o out a.o b.o` asks for. -/
def demand : Equivalence.Demand := ⟨.ordinary,{regular := [first,second],options := {archiveMode := .gnu,flavor := some .gnu}},false,[0,1]⟩

theorem run_ok {ε α β : Type} {m : Except ε α} {f : α → β} {b : β} (h : m.toOption.map f = some b) : ∃ x, m = .ok x ∧ f x = b := by
  cases m with
  | error => cases h
  | ok x => exact ⟨x,rfl,Option.some.inj h⟩

/-- What the proofs need of a part. -/
structure Shape where
  id : Nat
  title : List Nat
  flags : Nat
  size : Nat
  align : Nat
  zero : Bool
  file : Option Nat
  deriving DecidableEq

def shape (p : Part) : Shape := ⟨p.block.id,p.name,p.flags,p.size,p.alignment,p.zeroFill,p.block.object.fileSlot⟩

/-- No part is a note, an unwind record or a follower of another one. -/
def simple (p : Part) : Bool := !p.note && !p.block.unwind && p.block.linkOrder.isNone

def shapes : List Shape := [
  ⟨1,LinkReserved.ascii ".text",6,1,1,false,some 0⟩,⟨2,LinkReserved.ascii ".data",3,1,1,false,some 0⟩,⟨3,LinkReserved.ascii ".bss",3,1,1,true,some 0⟩,
  ⟨8589934593,LinkReserved.ascii ".text",6,1,1,false,some 1⟩,⟨8589934594,LinkReserved.ascii ".data",3,1,1,false,some 1⟩,
  ⟨863288492018,LinkReserved.ascii ".bss",3,8,8,true,none⟩]

/-- The name of the COMMON symbol. -/
def joint : List Nat := LinkReserved.ascii "c"

/-- The linker defines none of its own names for the link. -/
def nameless (x : Input × List Part × List Absolute) : Bool :=
  (SectionBounds.requests demand.request.options x.1 x.2.1).isEmpty && !WeakDynamic.missing demand.request.options x.1 &&
    (Boundaries.missing demand.request x.1 x.2.1).isEmpty && (SectionBounds.Absent.find demand.request.options x.1 x.2.1 []).isEmpty

/-- The program that the reference selects from the inputs. -/
def choose (x : Input × List Part × List Absolute) : ResultOf Job := selectParts false demand.request.options .reference x.1 x.2.1 x.2.2

/-- It is selected with all parts, and all its fields have targets. -/
def reached (x : Input × List Part × List Absolute) : Bool := match choose x with
  | .ok j => let u := Named.unframed j; covers u.source (blank u (u.parts ++ [])) (oracle u.source.input) && u.parts.map shape == shapes
  | .error _ => false

/-- The section, value and size that a name has. -/
def won (x : Input × List Part × List Absolute) (n : String) : Option (Nat × Nat × Nat) := (oracle x.1 (key (LinkReserved.ascii n))).map fun d => (d.sectionId,d.value,d.size)

structure Facts where
  nameless : Bool
  shapes : List Shape
  simple : Bool
  names : List (Option (Nat × Nat × Nat))
  files : List (Option Nat)
  lost : List Nat
  reached : Bool
  deriving DecidableEq

def factsOf (x : Input × List Part × List Absolute) : Facts :=
  ⟨nameless x,x.2.1.map shape,x.2.1.all simple,[won x "_start",won x "c",won x "f"],(select x.1).map (·.fileSlot),discarded x.1,reached x⟩

def expected : Facts := ⟨true,shapes,true,[some (1,0,0),some (863288492018,0,8),some (8589934593,0,0)],[none,some 0,some 1],[],true⟩

-- Kernel reduction of each reader used to walk the same long arrays
-- repeatedly. Check the little-endian digits once per object and let cbv
-- read a byte by shifting. As in LinkSharedFiles, out-of-bounds reads give
-- zero. The opaque copies are private and provably equal to the inputs.
namespace HotShared
open Relr.Elf
private def digits (xs : List UInt8) := xs.foldr (fun c n => c.toNat + 256*n) 0

private theorem digit (xs : List UInt8) (i : Nat) :
    (xs[i]?.getD 0).toNat = digits xs >>> (8*i) % 256 := by
  induction xs generalizing i with
  | nil => simp [digits]
  | cons x xs ih =>
    have eq : digits (x::xs) = x.toNat + 256 * digits xs := rfl
    rw [eq]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt x.toNat_lt]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 8,show 2^8 = 256 from rfl,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt x.toNat_lt,Nat.zero_add]
      exact ih i

private theorem atByte (b : ByteArray) (p : Nat) :
    bytes b p = digits b.data.toList >>> (8*p) % 256 := by
  rw [← digit,Array.getElem?_toList]
  unfold bytes
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show p < b.data.size from h)]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show b.data.size ≤ p from Nat.le_of_not_lt h)]; rfl

private opaque firstPack : {b : ByteArray // b = first} := ⟨first,rfl⟩
private def firstCopy : ByteArray := firstPack.1
private theorem firstEq : first = firstCopy := firstPack.2.symm
private abbrev firstN : Nat := 0x6261747274732e006261746d79732e007373622e00617461642e00747865742e00630074726174735f0005c300000000000000080000000000000008fff2001100000008000000000000000000000000000000000001001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002b000000000000020a000000000000000000000000000000000000000300000023000000000000001800000000000000080000000100000005000000000000004800000000000001c000000000000000000000000000000000000000020000001b0000000000000000000000000000000100000000000000000000000000000001000000000000020a000000000000000000000000000000030000000800000016000000000000000000000000000000010000000000000000000000000000000100000000000002090000000000000000000000000000000300000001000000100000000000000000000000000000000100000000000000000000000000000001000000000000020800000000000000000000000000000006000000010000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000600400000000000400000000000000000000000400000000000000000000000000000000000000001003e0001000000000000000000010102464c457f
private theorem firstSize : firstCopy.size = 568 := by rw [← firstEq]; decide +kernel
private theorem firstBytes (p : Nat) : bytes firstCopy p = firstN >>> (8*p) % 256 := by
  have h : digits first.data.toList = firstN := by decide +kernel
  rw [← firstEq,atByte,h]

private opaque secondPack : {b : ByteArray // b = second} := ⟨second,rfl⟩
private def secondCopy : ByteArray := secondPack.1
private theorem secondEq : second = secondCopy := secondPack.2.symm
private abbrev secondN : Nat := 0x6261747274732e006261746d79732e007373622e00617461642e00747865742e00660006c3000000000000000000000000000000000001001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002400000000000001f200000000000000000000000000000000000000030000001c000000000000001800000000000000080000000100000005000000000000003000000000000001c0000000000000000000000000000000000000000200000014000000000000000000000000000000010000000000000000000000000000000000000000000001f200000000000000000000000000000003000000080000000f000000000000000000000000000000010000000000000000000000000000000100000000000001f1000000000000000000000000000000030000000100000009000000000000000000000000000000010000000000000000000000000000000100000000000001f0000000000000000000000000000000060000000100000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000600400000000000400000000000000000000000400000000000000000000000000000000000000001003e0001000000000000000000010102464c457f
private theorem secondSize : secondCopy.size = 536 := by rw [← secondEq]; decide +kernel
private theorem secondBytes (p : Nat) : bytes secondCopy p = secondN >>> (8*p) % 256 := by
  have h : digits second.data.toList = secondN := by decide +kernel
  rw [← secondEq,atByte,h]
end HotShared

open HotShared
attribute [local cbv_opaque] firstCopy secondCopy
attribute [local cbv_eval] firstSize firstBytes secondSize secondBytes

-- Keep the original propositions, including the auxiliary proofs generated
-- by decide +kernel. Each check runs the full operation on its own inputs.
private theorem check_decoding :
    (decodeWith [first,second] [] demand.request.options .reference).toOption.map factsOf =
      some expected := by
  rw [firstEq,secondEq]
  decide_cbv

theorem decoding : ∃ x, decodeWith [first,second] [] demand.request.options .reference = .ok x ∧ factsOf x = expected := run_ok (by as_aux_lemma => exact check_decoding)

/-- What the reference reads. The kernel can't unfold this, so it decodes the files only once. -/
noncomputable def decoded : Input × List Part × List Absolute := decoding.choose
theorem decoded_facts : decodeWith [first,second] [] demand.request.options .reference = .ok decoded ∧ factsOf decoded = expected := decoding.choose_spec

theorem names : won decoded "_start" = some (1,0,0) ∧ won decoded "c" = some (863288492018,0,8) ∧ won decoded "f" = some (8589934593,0,0) := by
  simpa [expected,factsOf] using congrArg Facts.names decoded_facts.2

theorem listed : decoded.2.1.map shape = shapes := congrArg Facts.shapes decoded_facts.2
theorem plain : ∀ p ∈ decoded.2.1, simple p = true := List.all_eq_true.mp (congrArg Facts.simple decoded_facts.2)
theorem common : (oracle decoded.1 (key joint)).map (·.sectionId) = some 863288492018 := by
  obtain ⟨d,found,is⟩ := Option.map_eq_some_iff.mp names.2.1
  exact Option.map_eq_some_iff.mpr ⟨d,found,congrArg Prod.fst is⟩
theorem unlost : discarded decoded.1 = [] := congrArg Facts.lost decoded_facts.2
theorem chosen : reached decoded = true := congrArg Facts.reached decoded_facts.2
private theorem check_inspected :
    (Sequence.inspectAll (Packing.ScriptLayout.rules demand.request.options) [first,second]).isOk = true := by
  rw [firstEq,secondEq]
  decide_cbv

theorem inspected : (Sequence.inspectAll (Packing.ScriptLayout.rules demand.request.options) [first,second]).isOk = true := by as_aux_lemma => exact check_inspected
theorem files_ : (select decoded.1).map (·.fileSlot) = [none,some 0,some 1] := congrArg Facts.files decoded_facts.2

theorem decodes : decodeWith [first,second] [] demand.request.options .reference = .ok (decoded.1,decoded.2.1,decoded.2.2) := decoded_facts.1

theorem boundless : SectionBounds.requests demand.request.options decoded.1 decoded.2.1 = [] ∧
    WeakDynamic.missing demand.request.options decoded.1 = false ∧ Boundaries.missing demand.request decoded.1 decoded.2.1 = [] ∧
    SectionBounds.Absent.find demand.request.options decoded.1 decoded.2.1 [] = [] := by
  have h : nameless decoded = true := congrArg Facts.nameless decoded_facts.2
  simp only [nameless,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

/-! ## The section headers -/

structure Header where
  index : Nat
  lasting : Bool
  flags : Nat
  size : Nat
  zero : Bool
  title : List Nat
  deriving DecidableEq

/-- What the proofs need of a section header. -/
def described (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) (s : Relr.Elf.Objects.Section) : Option Header := do
  let st ← f.sections[Relr.Elf.Objects.sectionNames b]?
  let n ← (Relr.Elf.Objects.nameAt b st (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4)).toOption
  some ⟨s.index,Edited.lasting s,s.flags,s.size,s.kind == 8,n⟩

def header (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) (j : Nat) : Option Header := f.sections[j]? >>= described b f

def rowsOf (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) := [header b f 1,header b f 2,header b f 3]

/-- The other sections take no memory. -/
def closed (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Bool := f.sections.toList.all fun s => s.flags &&& 2 == 0 || (rowsOf b f).contains (described b f s)

/-- The names of the symbols, and whether they are global. -/
def spelt (f : Relr.Elf.Objects.FileInfo) := f.symbols.toList.map fun s => (s.name,s.binding)

def headers (size : Nat) : List (Option Header) :=
  [some ⟨1,true,6,1,false,LinkReserved.ascii ".text"⟩,some ⟨2,true,3,1,false,LinkReserved.ascii ".data"⟩,some ⟨3,true,3,size,true,LinkReserved.ascii ".bss"⟩]


private theorem check_reading₁ :
    (Relr.Elf.Objects.readInfoAs 8 1 first).toOption.map (fun x => (rowsOf first x,spelt x,closed first x)) =
      some (headers 1,[([],0),(LinkReserved.ascii "_start",1),(joint,1)],true) := by
  rw [firstEq]
  decide_cbv

theorem reading₁ : ∃ x, Relr.Elf.Objects.readInfoAs 8 1 first = .ok x ∧ (rowsOf first x,spelt x,closed first x) = (headers 1,[([],0),(LinkReserved.ascii "_start",1),(joint,1)],true) := run_ok (f := fun x => (rowsOf first x,spelt x,closed first x)) (by as_aux_lemma => exact check_reading₁)
noncomputable def info₁ : Relr.Elf.Objects.FileInfo := reading₁.choose
theorem both₁ : Relr.Elf.Objects.readInfoAs 8 1 first = .ok info₁ ∧ (rowsOf first info₁,spelt info₁,closed first info₁) = (headers 1,[([],0),(LinkReserved.ascii "_start",1),(joint,1)],true) := reading₁.choose_spec

theorem read₁ : Relr.Elf.Objects.readInfoAs 8 1 first = .ok info₁ ∧ rowsOf first info₁ = headers 1 := ⟨both₁.1,congrArg Prod.fst both₁.2⟩
theorem symbols₁ : spelt info₁ = [([],0),(LinkReserved.ascii "_start",1),(joint,1)] := congrArg (·.2.1) both₁.2
theorem closed₁ : closed first info₁ = true := congrArg (·.2.2) both₁.2

private theorem check_reading₂ :
    (Relr.Elf.Objects.readInfoAs 8 1 second).toOption.map (fun x => (rowsOf second x,spelt x,closed second x)) =
      some (headers 0,[([],0),(LinkReserved.ascii "f",1)],true) := by
  rw [secondEq]
  decide_cbv

theorem reading₂ : ∃ x, Relr.Elf.Objects.readInfoAs 8 1 second = .ok x ∧ (rowsOf second x,spelt x,closed second x) = (headers 0,[([],0),(LinkReserved.ascii "f",1)],true) := run_ok (f := fun x => (rowsOf second x,spelt x,closed second x)) (by as_aux_lemma => exact check_reading₂)
noncomputable def info₂ : Relr.Elf.Objects.FileInfo := reading₂.choose
theorem both₂ : Relr.Elf.Objects.readInfoAs 8 1 second = .ok info₂ ∧ (rowsOf second info₂,spelt info₂,closed second info₂) = (headers 0,[([],0),(LinkReserved.ascii "f",1)],true) := reading₂.choose_spec

theorem read₂ : Relr.Elf.Objects.readInfoAs 8 1 second = .ok info₂ ∧ rowsOf second info₂ = headers 0 := ⟨both₂.1,congrArg Prod.fst both₂.2⟩
theorem symbols₂ : spelt info₂ = [([],0),(LinkReserved.ascii "f",1)] := congrArg (·.2.1) both₂.2
theorem closed₂ : closed second info₂ = true := congrArg (·.2.2) both₂.2

/-- The finishing stage changes neither file. -/
def still (b : ByteArray) : Bool := match (({} : LinkFinish.Options).object "" false b).run {} with | .ok (none,_) => true | _ => false
theorem stays : still first = true ∧ still second = true := ⟨by decide +kernel,by decide +kernel⟩

#print axioms decoded_facts
end LinkShared
