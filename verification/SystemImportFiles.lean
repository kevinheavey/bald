import LinkSharedFiles

/-! An object and a library for a second link that Lean evaluates:

```
_start: call f@PLT                        f: ret
        movq v@GOTPCREL(%rip),%rax        .data
        ret                               v: .quad 7
.data
        .quad _start
```

The library is from GNU ld, without padding and section symbols. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000

/-- Byte `p` of a file that is given by its words. -/
theorem word_bytes (ws : List Nat) (p : Nat) : bytes (LinkShared.bytesOf ws) p = ws.getD (p/8) 0 / 256^(p%8) % 256 := by
  have at_ : ∀ (ws : List Nat) (p : Nat), (ws.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w / 256^i))[p]? =
      (ws[p/8]?).map fun w => UInt8.ofNat (w / 256^(p%8)) := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      intro p
      rw [List.flatMap_cons,List.getElem?_append]
      by_cases h : p < 8
      · simp [h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
      · rw [ite_eq_right (by simpa using h)]
        simp only [List.length_map,List.length_range]
        rw [ih (p-8),show p/8 = (p-8)/8+1 from by omega,show (p-8)%8 = p%8 from by omega,List.getElem?_cons_succ]
  have get : (LinkShared.bytesOf ws).data[p]? = (ws[p/8]?).map fun w => UInt8.ofNat (w / 256^(p%8)) := by
    show ((ws.flatMap _).toArray)[p]? = _
    rw [List.getElem?_toArray]; exact at_ ws p
  unfold bytes
  split
  · rename_i h
    have g : (LinkShared.bytesOf ws).data[p]? = some ((LinkShared.bytesOf ws).get p h) := Array.getElem?_eq_getElem h
    rw [get] at g
    cases w : ws[p/8]? with
    | none => rw [w] at g; cases g
    | some w' =>
      rw [w] at g
      rw [← Option.some.inj g,List.getD_eq_getElem?_getD,w]; simp
  · rename_i h
    have g : (LinkShared.bytesOf ws).data[p]? = none := Array.getElem?_eq_none (Nat.not_lt.mp h)
    rw [get] at g
    rw [List.getD_eq_getElem?_getD,Option.map_eq_none_iff.mp g]; simp
/-- Part of a file, from its single bytes. -/
theorem extract_bytes (b : ByteArray) (from_ to : Nat) :
    b.extract from_ to = ⟨((List.range (min to b.size - from_)).map fun i => UInt8.ofNat (bytes b (from_+i))).toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [ByteArray.data_extract,Array.getElem?_extract]
  have s : b.data.size = b.size := rfl
  by_cases h : i < min to b.size - from_
  · rw [s,ite_eq_left h]
    have lt : from_+i < b.size := by omega
    simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range h,Option.map_some]
    rw [Array.getElem?_eq_getElem (show from_+i < b.data.size from lt)]
    unfold bytes; rw [dite_eq_left lt]
    simp [ByteArray.get]
  · rw [s,ite_eq_right h]; simp [Nat.not_lt.mp h]
theorem word_size (ws : List Nat) : (LinkShared.bytesOf ws).size = 8*ws.length := by
  show (ws.flatMap _).toArray.size = _
  rw [List.size_toArray]
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons,List.length_append,ih]; simp; omega
/-- `m.o`. -/
def callerWords : List Nat := [
  0x10102464c457f,0x0,0x1003e0001,0x0,0x0,0x178,0x4000000000,0x7000800400000,0x58b4800000000e8,0xc300000000,0x0,0x0,
  0x0,0x0,0x1001000000001,0x0,0x0,0x1000000008,0x0,0x0,0x100000000a,0x0,0x0,0x1000000020,
  0x0,0x0,0x74726174735f00,0x41424f4c475f0066,0x54455346464f5f4c,0x5f454c4241545f,0x76,0x1,0x200000004,0xfffffffffffffffc,0x8,0x40000002a,
  0xfffffffffffffffc,0x0,0x100000001,0x0,0x6261746d79732e00,0x6261747274732e00,0x7472747368732e00,0x616c65722e006261,0x722e00747865742e,0x617461642e616c65,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100000020,0x6,0x0,0x40,0xd,
  0x0,0x1,0x0,0x40000001b,0x40,0x0,0xf8,0x30,0x100000005,0x8,0x18,0x10000002b,
  0x3,0x0,0x4d,0x8,0x0,0x1,0x0,0x400000026,0x40,0x0,0x128,0x18,
  0x300000005,0x8,0x18,0x200000001,0x0,0x0,0x58,0x78,0x100000006,0x8,0x18,0x300000009,
  0x0,0x0,0xd0,0x22,0x0,0x1,0x0,0x300000011,0x0,0x0,0x140,0x31,
  0x0,0x1,0x0]
def caller : ByteArray := LinkShared.bytesOf callerWords
/-- `l.so`, with the name `l.so`. -/
def libraryWords : List Nat := [
  0x10102464c457f,0x0,0x1003e0003,0x0,0x40,0x278,0x38004000000000,0x8000900400003,0x500000001,0x0,0x0,0x0,
  0x168,0x168,0x10,0x600000001,0x168,0x178,0x178,0xc8,0xc8,0x10,0x600000002,0x168,
  0x178,0x178,0xc0,0xc0,0x8,0x100000002,0x600000001,0x9000800,0x100000000,0x2b61b0002b60a,0x0,0x0,
  0x0,0x4001200000001,0x162,0x0,0x7001100000003,0x238,0x8,0x732e6c0076006600,0xc3006f,0xe,0x5,0x6ffffef5,
  0xe8,0x5,0x158,0x6,0x110,0xa,0xa,0xb,0x18,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7,0x7472747368732e00,0x2e756e672e006261,
  0x79642e0068736168,0x79642e006d79736e,0x65742e007274736e,0x665f68652e007478,0x79642e00656d6172,0x642e0063696d616e,0x617461,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x6ffffff60000000b,0x2,0xe8,0xe8,0x28,0x2,0x8,0x0,0xb00000015,
  0x2,0x110,0x110,0x48,0x100000003,0x8,0x18,0x30000001d,0x2,0x158,0x158,0xa,
  0x0,0x1,0x0,0x100000025,0x6,0x162,0x162,0x1,0x0,0x1,0x0,0x10000002b,
  0x2,0x168,0x168,0x0,0x0,0x8,0x0,0x600000035,0x3,0x178,0x168,0xc0,
  0x3,0x8,0x10,0x10000003e,0x3,0x238,0x228,0x8,0x0,0x1,0x0,0x300000001,
  0x0,0x0,0x230,0x44,0x0,0x1,0x0]
def library : ByteArray := LinkShared.bytesOf libraryWords

def files : CoreLink.Files where
  read p := if p = "m.o" then some caller else if p = "l.so" then some library else none
def args : List String := ["-pie","--dynamic-linker","/ld.so","-z","now","-z","noexecstack","-o","out","m.o","l.so"]
noncomputable opaque moPack : {b : ByteArray // b = caller} := ⟨caller,rfl⟩
noncomputable def mo : ByteArray := moPack.1
theorem mo_is : mo = caller := moPack.2
theorem mo_size : mo.size = 888 := by rw [mo_is]; exact word_size callerWords
theorem mo_bytes (p : Nat) : bytes mo p = callerWords.getD (p/8) 0 / 256^(p%8) % 256 := by rw [mo_is]; exact word_bytes callerWords p
theorem mo_extract (i j : Nat) : mo.extract i j = ⟨((List.range (min j mo.size - i)).map fun k => UInt8.ofNat (bytes mo (i+k))).toArray⟩ := extract_bytes mo i j
attribute [cbv_opaque] mo
attribute [cbv_eval] mo_size mo_bytes mo_extract
noncomputable opaque soPack : {b : ByteArray // b = library} := ⟨library,rfl⟩
noncomputable def so : ByteArray := soPack.1
theorem so_is : so = library := soPack.2
theorem so_size : so.size = 1208 := by rw [so_is]; exact word_size libraryWords
theorem so_bytes (p : Nat) : bytes so p = libraryWords.getD (p/8) 0 / 256^(p%8) % 256 := by rw [so_is]; exact word_bytes libraryWords p
theorem so_extract (i j : Nat) : so.extract i j = ⟨((List.range (min j so.size - i)).map fun k => UInt8.ofNat (bytes so (i+k))).toArray⟩ := extract_bytes so i j
attribute [cbv_opaque] so
attribute [cbv_eval] so_size so_bytes so_extract
end SystemImport
