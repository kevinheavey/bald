import LinkReferenceEquivalence
import LinkReferenceTargets
import LinkShared

/-! A small object that uses a name of the linker: `_start` loads the address of `__init_array_start`, which GNU ld defines for the section `.init_array`.
`BoundWitness` shows for it what Bald's binners say about the inputs between the two names of such a section. -/
namespace LinkBound
open LinkObjects LinkReference LinkPlan LinkShared
open LinkResolve hiding Demand
open LinkReference.Targets (blank)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 12000000

/-- `_start` loads the address of `__init_array_start`, and `.init_array` has one empty entry. -/
def object : ByteArray := bytesOf [
  0x10102464c457f,0,0x1003e0001,0,0,0x40,0x4000000000,0x5000600400000,0,0,0,0,0,0,0,0,0x10000001b,6,0,0x228,0xb,0,1,0,
  0xe00000021,3,0,0x220,8,0,8,8,0x40000002d,0x40,0,0x208,0x18,0x100000004,8,0x18,0x200000038,0,0,0x1c0,0x48,0x100000005,8,0x18,
  0x300000040,0,0,0x233,0x48,0,1,0,0,0,0,0x1001000000001,0,0,0x1000000008,0,0,2,0x200000001,0,0,0xb848,0x6174735f00c30000,
  0x696e695f5f007472,0x5f79617272615f74,0x742e007472617473,0x696e692e00747865,0x79617272615f74,0x65742e616c65722e,0x746d79732e007478,
  0x747274732e006261,0x6261]

/-- What the command `-static -o out bound.o` asks for. -/
def demand : Equivalence.Demand := ⟨.ordinary,{regular := [object],options := {archiveMode := .gnu,flavor := some .gnu}},false,[0]⟩
abbrev Decoded := Input × List Part × List Absolute
/-- What the reference reads before it knows the name. -/
def base : ResultOf Decoded := decodeWith [object] [] demand.request.options .reference
def asked (x : Decoded) := SectionBounds.requests demand.request.options x.1 x.2.1
/-- The name `__init_array_start`, which stands for section 2. -/
def edge : SectionBounds.Edge := ⟨LinkReserved.ascii ".init_array",⟨LinkReserved.ascii "__init_array_start",by decide,by decide,by decide⟩,false,[2]⟩
/-- The choice that defines this name and no other. -/
def choice : Named.Choice := {bounds := [SectionBounds.trial edge]}
def named : LinkOptions := (choice.sections demand.request).options
def final : LinkOptions := (choice.request demand.request).options

def shapes : List Shape := [⟨1,LinkReserved.ascii ".text",6,11,1,false,some 0⟩,⟨2,LinkReserved.ascii ".init_array",3,8,8,false,some 0⟩]

/-- The other names of the linker don't occur. -/
def nameless (x : Decoded) : Bool := !WeakDynamic.missing demand.request.options x.1 && (SectionBounds.Absent.find demand.request.options x.1 x.2.1 [edge]).isEmpty

/-- The program, with all fields and parts. -/
def reached (j : Job) : Bool := let u := Named.unframed j
  covers u.source (blank u (u.parts ++ [])) (oracle u.source.input) && u.parts.map shape == shapes && u.parts.all simple

/-- An undefined name that the program uses. -/
def wanted (x : Decoded) (n : List Nat) : Bool := ((select x.1).flatMap Object.refs).any (·.key == key n) && ((winners x.1).find (key n)).isNone

structure Facts where
  shapes : List Shape
  nameless : Bool
  files : List (Option Nat)
  /-- The sections whose name gives names for its start and its end, -/
  sections : List (List Nat)
  /-- the parts of that section, -/
  parts : List Nat
  /-- and whether the program uses the two names. -/
  start : Bool
  stop : Bool
  deriving DecidableEq

def factsOf (x : Decoded) : Facts :=
  let ps := SectionBounds.surviving x.1 x.2.1 demand.request.options
  ⟨x.2.1.map shape,nameless x,(select x.1).map (·.fileSlot),((ps.map (LinkArrays.canonical ∘ Part.name)).filter SectionBounds.named).eraseDups,
    (ps.filter fun p => LinkArrays.canonical p.name == LinkReserved.ascii ".init_array").map (·.block.id),
    wanted x (LinkReserved.ascii "__init_array_start"),wanted x (LinkReserved.ascii "__init_array_end")⟩
def expected : Facts := ⟨shapes,true,[none,some 0],[LinkReserved.ascii ".init_array"],[2],true,false⟩

/-- The program uses one name of a section. -/
theorem asked_of {x : Decoded} (h : factsOf x = expected) : asked x = [edge] := by
  have a : (((SectionBounds.surviving x.1 x.2.1 demand.request.options).map (LinkArrays.canonical ∘ Part.name)).filter SectionBounds.named).eraseDups = [LinkReserved.ascii ".init_array"] :=
    congrArg Facts.sections h
  have b : ((SectionBounds.surviving x.1 x.2.1 demand.request.options).filter fun p => LinkArrays.canonical p.name == LinkReserved.ascii ".init_array").map (·.block.id) = [2] := congrArg Facts.parts h
  have c : wanted x (LinkReserved.ascii "__init_array_start") = true := congrArg Facts.start h
  have d : wanted x (LinkReserved.ascii "__init_array_end") = false := congrArg Facts.stop h
  have one : SectionBounds.spelling (LinkReserved.ascii ".init_array") false = LinkReserved.ascii "__init_array_start" := by decide +kernel
  have two : SectionBounds.spelling (LinkReserved.ascii ".init_array") true = LinkReserved.ascii "__init_array_end" := by decide +kernel
  have first : SectionBounds.edge (SectionBounds.surviving x.1 x.2.1 demand.request.options) (LinkReserved.ascii ".init_array") false = some edge := by
    unfold SectionBounds.edge
    simp only [b,one]
    exact dite_eq_left (by decide)
  have second : SectionBounds.edge (SectionBounds.surviving x.1 x.2.1 demand.request.options) (LinkReserved.ascii ".init_array") true =
      some ⟨LinkReserved.ascii ".init_array",⟨LinkReserved.ascii "__init_array_end",by decide,by decide,by decide⟩,true,[2]⟩ := by
    unfold SectionBounds.edge
    simp only [b,two]
    exact dite_eq_left (by decide)
  unfold asked SectionBounds.requests
  dsimp only
  rw [a]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,first,second]
  exact (List.filter_cons_of_pos (p := fun s : SectionBounds.Edge => wanted x s.name.bytes) c).trans
    (congrArg (edge :: ·) ((List.filter_cons_of_neg (p := fun s : SectionBounds.Edge => wanted x s.name.bytes) (Bool.eq_false_iff.mp d)).trans rfl))

/-- What the second reading, which knows the name, has to say. -/
def settled (x : Decoded) : Bool := (select x.1).map (·.fileSlot) == [none,some 0] && (Boundaries.missing (choice.sections demand.request) x.1 x.2.1).isEmpty

/-- What the third reading has to say, whose name has a value. -/
def chosen (j : Job) : Bool := reached j && (select j.source.input).map (·.fileSlot) == [none,some 0]

-- As in `LinkShared`, the bytes are read by shifting one number.
namespace Hot
open Relr.Elf
private def digits (xs : List UInt8) := xs.foldr (fun c n => c.toNat + 256*n) 0

private theorem digit (xs : List UInt8) (i : Nat) : (xs[i]?.getD 0).toNat = digits xs >>> (8*i) % 256 := by
  induction xs generalizing i with
  | nil => simp [digits]
  | cons x xs ih =>
    have eq : digits (x::xs) = x.toNat + 256 * digits xs := rfl
    rw [eq]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt x.toNat_lt]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 8,show 2^8 = 256 from rfl,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt x.toNat_lt,Nat.zero_add]
      exact ih i

private theorem atByte (b : ByteArray) (p : Nat) : bytes b p = digits b.data.toList >>> (8*p) % 256 := by
  rw [← digit,Array.getElem?_toList]
  unfold bytes
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show p < b.data.size from h)]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show b.data.size ≤ p from Nat.le_of_not_lt h)]; rfl

private opaque pack : {b : ByteArray // b = object} := ⟨object,rfl⟩
private def copy : ByteArray := pack.1
private theorem copyEq : object = copy := pack.2.symm
private abbrev number : Nat := 0x6261747274732e006261746d79732e00747865742e616c65722e0079617272615f74696e692e00747865742e0074726174735f79617272615f74696e695f5f0074726174735f00c30000000000000000b848000000000000000000000000000000000000000200000001000000000000000200000000000000000000000000000000000000100000000800000000000000000000000000000000000100100000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000480000000000000233000000000000000000000000000000000000000300000040000000000000001800000000000000080000000100000005000000000000004800000000000001c00000000000000000000000000000000000000002000000380000000000000018000000000000000800000001000000040000000000000018000000000000020800000000000000000000000000000040000000040000002d00000000000000080000000000000008000000000000000000000000000000080000000000000220000000000000000000000000000000030000000e00000021000000000000000000000000000000010000000000000000000000000000000b000000000000022800000000000000000000000000000006000000010000001b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000600400000000000400000000000000000000000400000000000000000000000000000000000000001003e0001000000000000000000010102464c457f
private theorem copySize : copy.size = 640 := by rw [← copyEq]; decide +kernel
private theorem copyBytes (p : Nat) : bytes copy p = number >>> (8*p) % 256 := by
  have h : digits object.data.toList = number := by decide +kernel
  rw [← copyEq,atByte,h]
end Hot

open Hot
attribute [local cbv_opaque] copy
attribute [local cbv_eval] copySize copyBytes

private theorem check_decoding : (decodeWith [object] [] demand.request.options .reference).toOption.map factsOf = some expected := by
  rw [copyEq]
  decide_cbv

private theorem check_named : (decodeWith [object] [] named .reference).toOption.map settled = some true := by
  rw [copyEq]
  decide_cbv

private theorem check_final : (decodedJob (choice.request demand.request)).toOption.map chosen = some true := by
  unfold demand
  rw [copyEq]
  decide_cbv

private theorem check_reading : (Relr.Elf.Objects.readInfoAs 8 1 object).toOption.map (fun x => ([header object x 1,header object x 2],spelt x)) =
    some ([some ⟨1,true,6,11,false,LinkReserved.ascii ".text"⟩,some ⟨2,true,3,8,false,LinkReserved.ascii ".init_array"⟩],
      [([],0),(LinkReserved.ascii "_start",1),(LinkReserved.ascii "__init_array_start",1)]) := by
  rw [copyEq]
  decide_cbv

theorem decoding : ∃ x, decodeWith [object] [] demand.request.options .reference = .ok x ∧ factsOf x = expected := run_ok (by as_aux_lemma => exact check_decoding)
theorem naming : ∃ x, decodeWith [object] [] named .reference = .ok x ∧ settled x = true := run_ok (by as_aux_lemma => exact check_named)
theorem finishing : ∃ j, decodedJob (choice.request demand.request) = .ok j ∧ chosen j = true := run_ok (by as_aux_lemma => exact check_final)
/-- What the headers of the two sections say. -/
theorem reading : ∃ f, Relr.Elf.Objects.readInfoAs 8 1 object = .ok f ∧ header object f 1 = some ⟨1,true,6,11,false,LinkReserved.ascii ".text"⟩ ∧
    header object f 2 = some ⟨2,true,3,8,false,LinkReserved.ascii ".init_array"⟩ := by
  obtain ⟨f,read,is⟩ := run_ok (f := fun x => ([header object x 1,header object x 2],spelt x)) (by as_aux_lemma => exact check_reading)
  have h := congrArg Prod.fst is
  simp only [List.cons.injEq,and_true] at h
  exact ⟨f,read,h⟩

/-- **The reference links the object, and defines the one name** for the array. Both parts are in the program, whose fields all have targets. -/
theorem resolves : ∃ j, Named.Resolves demand.request choice j ∧ reached j = true ∧ (select j.source.input).map (·.fileSlot) = [none,some 0] ∧ LinkResolve.Sound j.source.input := by
  obtain ⟨⟨i,ps,a⟩,read,facts⟩ := decoding
  obtain ⟨y,again,settled_⟩ := naming
  obtain ⟨j,job,chosen_⟩ := finishing
  simp only [settled,chosen,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at settled_ chosen_
  have files : (select i).map (·.fileSlot) = [none,some 0] := congrArg Facts.files facts
  have none_ := congrArg Facts.nameless facts
  simp only [factsOf,nameless,expected,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at none_
  have es := asked_of facts
  unfold asked at es
  dsimp only at es
  have all_ : SectionBounds.active demand.request i ps [edge] = [edge] := rfl
  refine ⟨j,?_,chosen_.1,chosen_.2,?_⟩
  · refine ⟨rfl,read,none_.1.symm,?_,rfl,again,settled_.1.trans files.symm,?_,settled_.2.symm,job,chosen_.2.trans files.symm⟩
    · dsimp only
      rw [es,all_,none_.2]
      exact ⟨rfl,by simp [choice]⟩
    · intro b mb
      obtain rfl := List.mem_singleton.mp mb
      rfl
  · unfold decodedJob at job
    obtain ⟨_,_,job⟩ := bind_read job
    obtain ⟨_,_,job⟩ := bind_read job
    obtain ⟨_,_,job⟩ := bind_read job
    obtain ⟨j,parsed,job⟩ := bind_read job
    obtain ⟨_,_,job⟩ := bind_read job
    cases job
    exact (parsed_plan parsed).sound

#print axioms resolves
#print axioms reading
end LinkBound
