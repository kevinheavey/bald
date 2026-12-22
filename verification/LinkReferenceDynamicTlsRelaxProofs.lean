import LinkReferenceDynamicTlsStartupProofs
import LinkReferenceDynamicTlsRelax

/-! The relaxed sequences preserve every following PC. Their surrounding
opcodes and the encoded operand survive both kinds of loader history.
Use executableLocal or localAddress for the signed operand plus TP. -/
namespace LinkReference.Dynamic
open Relr.Elf LinkLayout

namespace ExecTls

theorem footprint (u : TlsUse.Use) (a : Anchor) (base : Nat)
    (kind : u.slot.model = .gd ∨ u.slot.model = .desc)
    (room : (if u.slot.model == .gd then 4 else 3) ≤ u.field) :
    (lower u a base).start = base + u.start ∧ (lower u a base).stop = base + u.stop := by
  rcases kind with h|h <;>
    simp [lower,Use.start,Use.stop,TlsUse.Use.start,TlsUse.Use.stop,h,Form.opcode,tpLoad,
      Form.suffix] at * <;> omega

theorem localFootprint (u : TlsLocal.Access) (base : Nat)
    (ld : u.gd = false) (room : u.lookup → 3 ≤ u.field) :
    (localUse u base).start = base+u.start ∧ (localUse u base).stop = base+u.stop := by
  cases h : u.lookup <;> cases k : TlsUse.viaGot u.callKind <;>
    simp [localUse,h,k,TlsLocal.Access.start,TlsLocal.Access.stop,TlsLocal.Access.callField,
      TlsLocal.Access.delta,ld,TlsLocal.callDelta,Use.start,Use.stop,Form.opcode,Form.suffix] at * <;> omega

def Replaced (us : List Use) (m : Map) (tp : Nat) (mem : Relr.Store.File) (u : Use) :=
  let f := u.field us m tp
  Relr.Store.read mem f.file f.width = f.write.bytes ∧
    ∀ w ∈ u.rewrites, Relr.Store.read mem (addr m ".text"+w.offset) w.bytes.length = w.bytes

theorem replaced {us m tp fs safe b} {u : Use} {mem : Relr.Store.File}
    (h : Checked us m tp fs safe b) (valid : Valid ⟨b.size,fs,bytes b⟩)
    (stable : ∀ {p n}, safe p n → Relr.Store.read mem p n = Relr.Store.read (bytes b) p n)
    (input : u ∈ us) : Replaced us m tp mem u := by
  let f := u.field us m tp
  have fam : f ∈ fields us m tp := List.mem_append_left _ (List.mem_map_of_mem input)
  obtain ⟨atField,away⟩ := h.1 _ fam
  refine ⟨(stable away).trans (valid.2 _ atField),?_⟩
  intro w hw
  obtain ⟨opcode,ok⟩ := h.2.2 _ input _ hw
  exact (stable ok).trans opcode

theorem moduleLoad {us m tp mem p k} (h : Replaced us m tp mem (.moduleBase p k)) :
    let op := (Use.moduleBase p k).opcode
    Relr.Store.read mem (addr m ".text"+(Use.moduleBase p k).start) op.length = op ∧
    Relr.Store.read mem (addr m ".text"+p) 4 = [0,0,0,0] := by
  have zero : (Relr.FileHistory.word 4 false 0 (Form.signed.bits 0)).bytes = [0,0,0,0] := by decide
  refine ⟨h.2 ⟨_,_⟩ ?_,h.1.trans zero⟩
  cases k <;> simp [Use.rewrites,Use.opcode,Use.start,tpLoad]

theorem descriptorFootprint (u : TlsUse.Use) (base : Nat)
    (kind : u.slot.model = .desc) (room : 3 ≤ u.field) :
    (Use.moduleDescriptor (base+u.field)).start = base + u.start ∧
    (Use.moduleDescriptor (base+u.field)).stop = base + u.stop := by
  simp [Use.start,Use.stop,TlsUse.Use.start,TlsUse.Use.stop,kind] <;> omega

theorem descriptorBase {us m tp mem p} (h : Replaced us m tp mem (.moduleDescriptor p)) :
    Relr.Store.read mem (addr m ".text"+(p-3)) 3 = [0x48,0xc7,0xc0] ∧
    Relr.Store.read mem (addr m ".text"+p) 4 = [0,0,0,0] ∧
    Relr.Store.read mem (addr m ".text"+(p+4)) 2 = [0x66,0x90] := by
  have zero : (Relr.FileHistory.word 4 false 0 (Form.signed.bits 0)).bytes = [0,0,0,0] := by decide
  refine ⟨h.2 ⟨p-3,[0x48,0xc7,0xc0]⟩ ?_,h.1.trans zero,h.2 ⟨p+4,[0x66,0x90]⟩ ?_⟩ <;>
    simp [Use.rewrites,Use.opcode,Use.suffix,Use.start,Use.stop,Form.opcode,Form.suffix]

end ExecTls

theorem Libc.relaxed {x : Libc.Image} {b : ByteArray} {scope : List Relr.Dynamic.Symbol}
    (c : Libc.Certificate x b) (ok : Relr.Dynamic.Lazy.ready policy scope c.obj)
    (calls : List Relr.Dynamic.Request) {u : ExecTls.Use} (input : u ∈ x.tls) :
    ExecTls.Replaced x.tls x.layout.spots (Libc.threadPointer x.layout)
      (Libc.afterCalls c.obj scope calls).mem u :=
  ExecTls.replaced c.tls c.valid (Libc.preserved c ok calls) input

theorem TlsStartup.relaxed {x : TlsStartup.Image} {b : ByteArray}
    {cs : List Relr.Dynamic.Runtime.Cell}
    (c : TlsStartup.Certificate x b) (plan : TlsUse.Schedule x.consumer cs)
    (calls : List Relr.Dynamic.Runtime.Call) {u : ExecTls.Use} (input : u ∈ x.tls) :
    ExecTls.Replaced x.tls x.consumer.layout.spots (Libc.threadPointer x.consumer.layout)
      (Relr.Dynamic.Runtime.loaded (TlsUse.initial c.tls) cs calls) u :=
  ExecTls.replaced c.installed.2.2 c.installed.2.1 (TlsUse.unchanged c.tls plan calls) input

end LinkReference.Dynamic
