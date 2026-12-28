import SystemExampleRead
import SparseNumber

/-! The route command with the same b.o and a live reference to its f.
GNU as --64 input for a.o was
```
.globl _start
_start: lea f(%rip), %rax; ret
.data
.byte 5
```
The predecessor's original a.o just returns. -/
namespace LinkReference.Equivalence.DriverPositiveExample.PC
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open LinkShared (second)
open LinkShared.Run (literal)
open SystemExample (plain plain_is obj)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def first : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,248,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,8,0,7,0,72,141,5,0,0,0,
  0,195,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
  0,0,0,16,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,16,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,95,115,116,97,114,116,0,102,0,0,0,0,0,0,0,3,0,0,0,0,0,0,
  0,2,0,0,0,2,0,0,0,252,255,255,255,255,255,255,255,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,46,
  115,104,115,116,114,116,97,98,0,46,114,101,108,97,46,116,101,120,116,0,46,100,97,116,97,0,46,98,115,115,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,
  0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,8,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,4,0,0,0,64,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,168,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,5,0,0,0,
  1,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,38,0,0,0,1,0,0,0,3,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,8,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,
  0,0,0,0,0,72,0,0,0,0,0,0,0,6,0,0,0,1,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,
  0,0,9,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,152,0,0,0,0,0,0,0,10,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,
  3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,49,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

def files : Files where
  read p := if p = "a.o" then some first else if p = "b.o" then some second else none

-- Read the large literal through a checked number, as in LinkSharedFiles.
set_option exponentiation.threshold 10000
opaque onePack : {b : ByteArray // b = first} := ⟨first,rfl⟩
def one : ByteArray := onePack.1
theorem one_is : one = first := onePack.2
theorem one_size : one.size = 760 := by rw [one_is]; decide +kernel
abbrev oneNumber : Nat := 0x10000000000000000000000000000003100000000000000c0000000000000000000000000000000000000000300000011000000000000000000000000000000010000000000000000000000000000000a0000000000000098000000000000000000000000000000000000000300000009000000000000001800000000000000080000000100000006000000000000004800000000000000500000000000000000000000000000000000000002000000010000000000000000000000000000000100000000000000000000000000000000000000000000004900000000000000000000000000000003000000080000002c00000000000000000000000000000001000000000000000000000000000000010000000000000048000000000000000000000000000000030000000100000026000000000000001800000000000000080000000100000005000000000000001800000000000000a800000000000000000000000000000040000000040000001b000000000000000000000000000000010000000000000000000000000000000800000000000000400000000000000000000000000000000600000001000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007373622e00617461642e00747865742e616c65722e0062617472747368732e006261747274732e006261746d79732e00fffffffffffffffc0000000200000002000000000000000300000000000000660074726174735f000000000000000000000000000000000000000010000000080000000000000000000000000000000000010010000000010000000000000000000000000000000000000000000000000000000000000005c300000000058d480007000800400000000000400000000000000000000000f80000000000000000000000000000000000000001003e0001000000000000000000010102464c457f
theorem one_bytes (p : Nat) : bytes one p = oneNumber >>> (8*p) % 256 := by
  have small : oneNumber < 2^(8*760) := by decide +kernel
  -- Check the literal in order, avoiding a fresh array traversal per byte.
  have eq : first = Literal.file 760 oneNumber := by kernel_rfl
  refine literal one_is one_size small (List.all_eq_true.mpr ?_) p
  intro i _
  rw [eq,Literal.file_bytes small,beq_self_eq_true]
attribute [cbv_opaque] one
attribute [cbv_eval] one_size one_bytes
theorem one_get (p : Nat) : one.get! p = UInt8.ofNat (oneNumber >>> (8*p) % 256) := by rw [SparseFile.get_byte,one_bytes]
theorem one_extract (i j : Nat) : one.extract i j =
    ⟨((List.range (min j one.size - i)).map fun k => UInt8.ofNat (oneNumber >>> (8*(i+k)) % 256)).toArray⟩ :=
  SparseFile.number_extract one_bytes i j
attribute [cbv_eval] one_get one_extract

-- Give the kernel the expected object once. Computing it field by field
-- would rerun the reader for each section, symbol and byte.
abbrev a0 : SystemLink.ObjectFile :=
  ⟨"a.o",.x86,0,
    #[⟨0,"",0,0,1,0,0,0,.empty,#[]⟩,
      ⟨1,".text",1,6,1,8,0,0,⟨#[72,141,5,0,0,0,0,195]⟩,#[⟨3,2,2,-4,none,none⟩]⟩,
      ⟨2,".rela.text",4,64,8,24,24,5,.empty,#[]⟩,
      ⟨3,".data",1,3,1,1,0,0,⟨#[5]⟩,#[]⟩,
      ⟨4,".bss",8,3,1,0,0,0,.empty,#[]⟩,
      ⟨5,".symtab",2,0,8,72,24,6,.empty,#[]⟩,
      ⟨6,".strtab",3,0,1,10,0,0,.empty,#[]⟩,
      ⟨7,".shstrtab",3,0,1,49,0,0,.empty,#[]⟩],
    #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"_start",1,0,0,.inside 1,0,0,0⟩,⟨"f",1,0,0,.undefined,0,0,0⟩],
    [],[],0,[],false,.empty,#[],false⟩

noncomputable def a : SystemLink.ObjectFile := {a0 with bytes := one}

-- As in EvaluateMatch.info_match, expose the singleton test on a list.
-- cbv cannot generate equations for the reader's singleton array pattern.
private theorem info_match {β : Type} (xs : Array Objects.Section) (f : Objects.Section → β)
    (g : Array Objects.Section → β) :
    Format.readInfo.match_6 (motive := fun _ => β) xs f g =
      match xs.toList with | [x] => f x | _ => g xs := by
  rcases xs with ⟨_ | ⟨x,_ | ⟨y,ys⟩⟩⟩ <;> rfl

theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a :=
  (plain_is "a.o" first).trans (by
    rw [← one_is]
    unfold SystemExample.plain
    delta Relr.Elf.Format.readInfo
    simp -iota only [info_match]
    cbv)

theorem a0_is : obj (plain "a.o" first) = a0 := by
  rw [← plain_is,read_a]
  rfl
end LinkReference.Equivalence.DriverPositiveExample.PC
