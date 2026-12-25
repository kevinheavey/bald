import SystemImportOpened

/-! An object and a version script for a third link that Lean evaluates, a shared object with an export, a thread-local variable and a constructor:

```
.section .text.f,"ax"                     .section .init_array,"aw",@init_array
.globl f                                  .quad i
f: movq t@gottpoff(%rip),%rax             .section .tdata,"awT"
   ret                                    t: .quad 7
.section .text.i,"ax"
i: ret                                    V {
.section .text.d,"ax"                       global: f;
.globl d                                    local: *;
d: ret                                    };
```
-/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
/-- `e.o`, from GNU as without the empty sections. -/
def objectWords : List Nat := [
  0x10102464c457f,0x0,0x1003e0001,0x0,0x0,0x1a8,0x4000000000,0xa000b00400000,0xc300000000058b48,0xc3c3,0x70000,0x0,0x0,0x0,0x0,0x7000600000001,0x0,0x0,
  0x3000300000000,0x0,0x0,0x3000000000003,0x0,0x0,0x1001000000005,0x0,0x0,0x1000000007,0x0,0x0,0x400100000001d,0x0,0x0,0x5f00660069007400,
  0x4f5f4c41424f4c47,0x41545f5445534646,0x64005f454c42,0x3,0x100000016,0xfffffffffffffffc,0x0,0x200000001,0x0,0x6261746d79732e00,0x6261747274732e00,
  0x7472747368732e00,0x616c65722e006261,0x662e747865742e,0x692e747865742e,0x642e747865742e,0x6e692e616c65722e,0x79617272615f7469,0x61746164742e00,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100000020,0x6,0x0,0x40,0x8,0x0,0x1,0x0,0x40000001b,0x40,0x0,0x128,0x18,0x100000008,0x8,0x18,0x100000028,0x6,0x0,0x48,
  0x1,0x0,0x1,0x0,0x100000030,0x6,0x0,0x49,0x1,0x0,0x1,0x0,0xe0000003d,0x3,0x0,0x4a,0x8,0x0,0x1,0x8,0x400000038,0x40,0x0,0x140,0x18,0x500000008,0x8,
  0x18,0x100000049,0x403,0x0,0x52,0x8,0x0,0x1,0x0,0x200000001,0x0,0x0,0x60,0xa8,0x400000009,0x8,0x18,0x300000009,0x0,0x0,0x108,0x1f,0x0,0x1,0x0,
  0x300000011,0x0,0x0,0x158,0x50,0x0,0x1,0x0]
def objectFile : ByteArray := LinkShared.bytesOf objectWords
/-- `v.map`. -/
def scriptWords : List Nat := [0x6c61626f6c677b56,0x6c61636f6c3b663a,0xa0a0a3b7d3b2a3a]
def script : ByteArray := LinkShared.bytesOf scriptWords
def files : CoreLink.Files where
  read p := if p = "e.o" then some objectFile else if p = "v.map" then some script else none
def args : List String := ["-shared","--gc-sections","--version-script=v.map","-z","noexecstack","-o","out","e.o"]
noncomputable opaque pack : {b : ByteArray // b = objectFile} := ⟨objectFile,rfl⟩
/-- The object, as a name that is not unfolded. -/
noncomputable def eo : ByteArray := pack.1
theorem eo_is : eo = objectFile := pack.2
theorem eo_size : eo.size = 1128 := by rw [eo_is]; exact SystemImport.word_size objectWords
theorem eo_bytes (p : Nat) : bytes eo p = objectWords.getD (p/8) 0 / 256^(p%8) % 256 := by rw [eo_is]; exact SystemImport.word_bytes objectWords p
theorem eo_extract (i j : Nat) : eo.extract i j = ⟨((List.range (min j eo.size - i)).map fun k => UInt8.ofNat (bytes eo (i+k))).toArray⟩ := SystemImport.extract_bytes eo i j
attribute [cbv_opaque] eo
attribute [cbv_eval] eo_size eo_bytes eo_extract
end SystemExport
