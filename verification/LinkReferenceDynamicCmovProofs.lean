import LinkReferenceDynamicFixups
import LinkReferenceOrigin
import LinkReferenceDynamicRuntimeAbiProofs
import LinkReferenceDynamicRuntimeCode

/-! A conditional GOT load cannot be relaxed to an unconditional
LEA. Preserve the condition, the destination register and the full
RIP-relative addressing mode of the input instruction. -/
namespace LinkReference.Dynamic
open Relr.Elf LinkObjects

theorem conditionalOperand {b : ByteArray} {s : Objects.Section} {row rex modrm : Nat} {z : Bool}
    (ok : gotOperand b s row = .ok (.conditional rex modrm z)) :
    let off := number b row 8
    let p := s.start+off
    number b (row+8) 4 = 9 ∧ number b (row+16) 8 = 2^64-4 ∧
      4 ≤ off ∧ off+4 ≤ s.size ∧ number b p 4 = 0 ∧
      rex ∈ [0x48,0x4c] ∧ modrm &&& 0xc7 = 5 ∧
      [bytes b (p-4),bytes b (p-3),bytes b (p-2),bytes b (p-1)] =
        (GotOperand.conditional rex modrm z).opcode := by
  unfold gotOperand at ok
  dsimp only at ok ⊢
  obtain ⟨_,field,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  obtain ⟨_,addend,ok⟩ := bind_read ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · rename_i header
    obtain ⟨_,mode,ok⟩ := bind_read ok
    cases ok
    have bound := checked field
    have encoding := checked mode
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.contains_iff_mem] at bound encoding header
    obtain ⟨⟨⟨kind,lo⟩,esc⟩,cc⟩ := header
    exact ⟨kind,beq_iff_eq.mp (checked addend),lo,bound.1.2,bound.2,encoding.1,encoding.2,
      by rcases cc with h | h <;> simp [GotOperand.opcode,esc,h]⟩
  · obtain ⟨_,_,ok⟩ := bind_read ok
    split at ok <;> cases ok

end LinkReference.Dynamic

namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Dynamic.Runtime (Call)
open Relr.Store (File)

/-- An adjacent pair of complementary CMOVs can select into a single
register without a branch. Both instructions preserve the zero flag. -/
def chooseType (a b : TypeUse) (mem : File) (bias : Nat) (p : Position)
    (zf : Bool) (previous : Nat) : Option Nat := do
  guard (a.offset+8 == b.offset && a.rex == b.rex && a.modrm == b.modrm)
  let v ← a.write mem bias p zf previous
  b.write mem bias p zf v

theorem selectedType {x : Subject} {image : ByteArray} {s : Scan x image} {ref : Bool}
    (t : Schedule s) (calls : List Call) (bias : Nat) {address : Import → Nat}
    (bindings : Bindings s (t.mem calls) bias address) {a b : TypeUse} {p : Position}
    (caller : Caller s ref p)
    (one : a ∈ typeUses x) (two : b ∈ typeUses x)
    (left : covers p.label a.offset 4 = true) (right : covers p.label b.offset 4 = true)
    (adjacent : a.offset+8 = b.offset) (prefixEq : a.rex = b.rex) (dest : a.modrm = b.modrm)
    {zero : Bool} (first : a.whenZero = some zero) (second : b.whenZero = some (!zero))
    (zf : Bool) (previous : Nat) :
    chooseType a b (t.mem calls) bias p zf previous =
      some (address (typeImport (if zero = zf then a.name else b.name))) := by
  have installed := caller.2.2.2.1
  have l := (conditionalType t calls bias bindings (installed a one left).2 first zf previous).2
  have r := fun v => (conditionalType t calls bias bindings (installed b two right).2 second zf v).2
  cases zero <;> cases zf <;> simp [chooseType,guard,adjacent,prefixEq,dest,l,r]

end LinkReference.Dynamic.RuntimeCompare
