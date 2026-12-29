import DriverReadPagesBytes
import DriverWritersPieces

/-! The front stores of DriverDeliveredHeaders.Projected, after projecting
the Ehdr and Phdr fields to numbers. Only the non-extended section count
is needed here. No restriction on the old contents, including old headers. -/
namespace DriverImageOpen
open Relr.Elf DriverNoUnwindHeader DriverReadPages LinkRoutes DriverWriters

structure Front where
  pie : Bool
  machine : Nat
  os : UInt8
  abi : UInt8
  entry : Nat
  flags : Nat
  shoff : Nat
  shnum : Nat
  rows : List SystemLink.Segment

namespace Front

def first (h : Front) : List UInt8 :=
  digits 7 0x00010102464c457f ++ [h.os,h.abi] ++ List.replicate 7 0 ++
    digits 2 (if h.pie then 3 else 2) ++ digits 2 h.machine ++ digits 4 1 ++ digits 8 h.entry

def middle (h : Front) : List UInt8 :=
  digits 8 h.shoff ++ digits 4 h.flags ++ digits 2 64

def last (h : Front) : List UInt8 :=
  digits 2 64 ++ digits 2 h.shnum ++ digits 2 (h.shnum-1)

def row (s : SystemLink.Segment) : List UInt8 :=
  digits 4 s.kind ++ digits 4 s.flags ++ digits 8 s.offset ++ digits 8 s.addr ++
    digits 8 s.load ++ digits 8 s.filesz ++ digits 8 s.memsz ++ digits 8 s.align

def front (h : Front) : List UInt8 :=
  h.first ++ digits 8 64 ++ h.middle ++ digits 2 56 ++ digits 2 h.rows.length ++
    h.last ++ h.rows.flatMap row

theorem length (h : Front) : h.front.length = 64 + 56*h.rows.length := by
  have table (ss : List SystemLink.Segment) : (ss.flatMap row).length = 56*ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [row,List.length_append,digits_length]
      omega
  simp [front,first,middle,last,table,digits_length]
  omega

theorem installed (h : Front) (old : ByteArray) (fits : 64 + 56*h.rows.length ≤ old.size) :
    ∃ rest, (write old (emit 0 h.front)).data.toList = h.front ++ rest := by
  let data : ByteArray := ⟨h.front.toArray⟩
  have ok : ∃ out, CoreLink.Patch.put old 0 data = .ok out := by
    have len : data.size = 64 + 56*h.rows.length := by simp [data,ByteArray.size,length]
    unfold CoreLink.Patch.put
    rw [ite_eq_left (by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨out,put⟩ := ok
  have same := DriverWriters.put put
  have bytes : data.data.toList = h.front := by simp [data]
  rw [bytes] at same
  obtain ⟨rest,eq⟩ := DriverNoUnwindHeader.installed put .empty
  rw [same]
  exact ⟨rest,by simpa [bytes] using eq⟩

def project (s : SystemLink.Segment) : LinkReference.Program :=
  ⟨⟨s.kind,s.offset,s.addr,s.filesz,s.memsz⟩,s.flags,s.align,s.load⟩

variable {h : Front} {b : ByteArray} {rest : List UInt8}

theorem table (eq : b.data.toList = h.front ++ rest) (small : h.rows.length < 65536)
    (fit : ∀ s ∈ h.rows, Fits s) :
    number b 32 8 = 64 ∧ number b 54 2 = 56 ∧ number b 56 2 = h.rows.length ∧
    LinkReference.loads b = h.rows.map project := by
  have a : h.first.length = 32 := by simp [first,digits_length]
  have d : h.middle.length = 14 := by simp [middle,digits_length]
  obtain ⟨pos,stride,count⟩ := locator (b := b) h.first h.middle
    (h.last ++ h.rows.flatMap row ++ rest) a d
    (by simpa only [front,List.append_assoc] using eq) small
  have encode : row = encoded := by
    funext s
    simp [row,encoded,DriverReadPages.program,joined,Format.writeProgram,Format.encode]
  have wrote : Serialized b h.rows :=
    ⟨h.first,h.middle,h.last,rest,a,d,by simp [last,digits_length],
      by simpa only [front,encode] using eq⟩
  have read := decode wrote small fit
  let asProgram (p : Format.Program) : LinkReference.Program :=
    ⟨⟨p.kind,p.offset,p.addr,p.filesz,p.memsz⟩,p.flags,p.align,p.load⟩
  refine ⟨pos,stride,count,?_⟩
  change (List.range (number b 56 2)).map
    (fun i => Format.readProgram {} b (number b 32 8 + 56*i)) = _ at read
  have found := congrArg (List.map asProgram) read
  rw [List.map_map,List.map_map] at found
  change _ = h.rows.map (asProgram ∘ DriverReadPages.program)
  refine Eq.trans ?_ found
  apply List.map_congr_left
  intro i _
  rw [LinkReference.readProgram,stride,Nat.mul_comm i 56]
  have usual : Format.number {} = number := rfl
  simp only [Function.comp_apply,asProgram,header,Format.readProgram,usual,
    Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd,show (8 == 4) = false from rfl,
    Bool.false_eq_true,ite_false]

set_option maxHeartbeats 1000000 in
theorem elf (eq : b.data.toList = h.front ++ rest)
    (fixed : h.pie = false) (arch : h.machine = 62)
    (off : h.shoff < 256^8) (count : h.shnum < 0xff00) (entry : h.entry < 256^8) :
    number b 0 8 % 2^56 = 0x00010102464c457f ∧ number b 16 2 = 2 ∧
    number b 18 2 = 62 ∧ number b 24 8 = h.entry ∧
    number b 40 8 = h.shoff ∧ number b 60 2 = h.shnum := by
  let id := digits 7 0x00010102464c457f ++ [h.os,h.abi] ++ List.replicate 7 0
  let tail := digits 8 64 ++ h.middle ++ digits 2 56 ++ digits 2 h.rows.length ++
    h.last ++ h.rows.flatMap row ++ rest
  have head : b.data.toList =
      id ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++ digits 8 h.entry ++ tail := by
    simpa only [front,first,id,tail,List.append_assoc,fixed,arch,Bool.false_eq_true,ite_false] using eq
  have magic : number b 0 7 = 0x00010102464c457f := by
    apply field [] ([h.os,h.abi] ++ List.replicate 7 0 ++ digits 2 2 ++ digits 2 62 ++
      digits 4 1 ++ digits 8 h.entry ++ tail) rfl _ (by decide)
    simpa only [id,List.nil_append,List.append_assoc] using head
  refine ⟨?_,field id (digits 2 62 ++ digits 4 1 ++ digits 8 h.entry ++ tail) ?_ ?_ (by decide),
    field (id ++ digits 2 2) (digits 4 1 ++ digits 8 h.entry ++ tail) ?_ ?_ (by decide),
    field (id ++ digits 2 2 ++ digits 2 62 ++ digits 4 1) tail ?_ head entry,
    field (h.first ++ digits 8 64) (digits 4 h.flags ++ digits 2 64 ++ digits 2 56 ++
      digits 2 h.rows.length ++ h.last ++ h.rows.flatMap row ++ rest) ?_ ?_ off,
    field (h.first ++ digits 8 64 ++ h.middle ++ digits 2 56 ++ digits 2 h.rows.length ++
      digits 2 64) (digits 2 (h.shnum-1) ++ h.rows.flatMap row ++ rest) ?_ ?_ (by omega)⟩
  · have split : number b 0 8 = number b 0 7 + 2^56 * bytes b 7 := by
      simp only [number,Relr.Store.read,show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        show List.range 7 = [0,1,2,3,4,5,6] by decide,List.map_cons,List.map_nil,Nat.zero_add,Relr.value]
      omega
    rw [split,Nat.add_mul_mod_self_left,magic]
  all_goals simp [id,tail,first,middle,last,digits_length,eq,front,fixed,arch]

#print axioms installed
#print axioms table
#print axioms elf
end Front
end DriverImageOpen
