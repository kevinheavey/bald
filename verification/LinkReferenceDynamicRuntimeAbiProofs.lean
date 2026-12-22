import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicRuntimeEntryProofs

/-! The dynamic resolver is supplied by the ABI. State its contract at
the checked destinations so the same logical binding works for a copy,
a GOT slot or a personality pointer. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b}

/-- A COPY used for a fundamental type must have both the ABI
version and the entire descriptor extent of that exact spelling.
For pointer types this includes the flags and pointee words. -/
theorem builtinCopy {o : Relr.Dynamic.Mixed.Image} {rs : List Record}
    {name version : Name} {p width : Nat}
    (abi : Cxx.builtins.lookup name = some (version,width)) (ok : Copy o rs name p) :
    let i := o.raw.findIdx (·.name == name)
    o.size i = width ∧ Relr.Dynamic.Runtime.permission o p width 1 = true ∧
      o.ver.entries[i]? = some (some ⟨version,false,some Cxx.stdlib⟩) ∧
      Record.mk p 5 i 0 false ∈ rs := by
  obtain ⟨_,_,_,_,v,size,region,_,row⟩ := ok
  exact ⟨by simpa [typeSize,abi] using size,by simpa [typeSize,abi] using region,
    by simpa [Cxx.typeVersion,abi] using v,row⟩

structure Bindings (s : Scan x b) (mem : File) (bias : Nat) (address : Import → Nat) : Prop where
  external : ∀ {i p a}, Imported s.obj i a →
    (Record.mk p 1 i 0 false ∈ s.rows ∨ Record.mk p 6 i 0 false ∈ s.rows) →
    peek 8 mem p = address a
  copy : ∀ {name p}, Copy s.obj s.rows name p → bias+p = address (typeImport name)
  destination : ∀ {name p slot}, Copy s.obj s.rows name p →
    let i := s.obj.raw.findIdx (·.name == name)
    (Record.mk slot 1 i 0 false ∈ s.rows ∨ Record.mk slot 6 i 0 false ∈ s.rows) →
    peek 8 mem slot = bias+p
  relative : ∀ {p q}, Record.mk p 8 0 q false ∈ s.rows → peek 8 mem p = bias+q

def TypeUse.execute (u : TypeUse) (mem : File) (bias : Nat) (p : Position) :=
  let field := p.pc u.offset
  let v := rip (bias+(field+4)) (peek 4 mem field)
  if read mem (field-3) 3 = [u.rex,0x8b,u.modrm] then some (peek 8 mem (v-bias))
  else if read mem (field-3) 3 = [u.rex,0x8d,u.modrm] then some v else none

theorem materialized (t : Schedule s) (calls : List Call) (bias : Nat) {address : Import → Nat}
    (bindings : Bindings s (t.mem calls) bias address) {u : TypeUse} {p : Position}
    (h : u.Installed s.obj s.rows p) :
    u.execute (t.mem calls) bias p = some (address (typeImport u.name)) := by
  dsimp only [TypeUse.Installed] at h
  obtain ⟨_,lo,code,target,path⟩ := h
  have hit := relative t calls bias code.2.2.2.2 (by omega) (by omega) target
  have pre := preserved t calls code.2.2.2.2 (Nat.le_refl _) (k := 3) (by omega)
  dsimp only [TypeUse.execute]
  rw [pre,hit,Nat.add_sub_cancel_left]
  rcases path with ⟨op,imp,row⟩ | ⟨op,copy⟩
  · rw [op,ite_eq_left rfl]
    rcases imp with ext | ⟨d,_,copy⟩
    · rw [bindings.external ext (.inr row)]
    · rw [bindings.destination copy (.inr row),bindings.copy copy]
  · rw [op,ite_eq_right (by simp),ite_eq_left rfl,bindings.copy copy]

end LinkReference.Dynamic.RuntimeCompare
