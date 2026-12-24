import LinkReferenceDynamicExecTls
import LinkReferenceDynamicTlsLocalInput

/-! Lower PIC accesses to a definition in the executable. The width of
each replacement includes the paired call, so no subsequent label,
unwind PC, branch or exception-table offset moves. -/
namespace LinkReference.Dynamic.ExecTls
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (record Record)
open TlsUse (resolverName viaGot)

def lower (u : TlsUse.Use) (a : Anchor) (base : Nat) : Use :=
  if u.slot.model == .gd then
    .direct ⟨".text",base+u.field+8,a,0,false,.gd⟩
  else
    .direct ⟨".text",base+u.field,a,0,false,.desc⟩

def localUse (a : TlsLocal.Access) (base : Nat) : Use :=
  if a.lookup then .moduleBase (base+a.callField) (viaGot a.callKind)
  else .direct ⟨".text",base+a.field,⟨a.label,a.withinPart⟩,0,false,.dtp⟩

end LinkReference.Dynamic.ExecTls
