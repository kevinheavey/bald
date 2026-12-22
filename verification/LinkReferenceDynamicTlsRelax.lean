import LinkReferenceDynamicExecTls
import LinkReferenceDynamicTlsLocalInput

/-! Lower PIC accesses to a definition in the executable. The width of
each replacement includes the paired call, so no subsequent label,
unwind PC, branch or exception-table offset moves. -/
namespace LinkReference.Dynamic.ExecTls
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (record Record)
open TlsUse (resolverName viaGot)

def helper (s : Objects.Symbol) :=
  s.name == resolverName && s.sect == 0 && s.binding == 1 &&
    (s.kind == 0 || s.kind == 2) && s.other == 0 && s.value == 0 && s.size == 0

/-- Ignore the synthetic resolver declaration only when all live GD
and LD calls disappear. Validate each consumed reference separately. -/
def dropResolver (files : List Batch.ObjectFile) (defs : List Objects.Symbol) : Bool := Id.run do
  let mut seen := false
  for f in files do
    for p in f.parts do
      if Batch.family p != ".text" then continue
      let some text := f.info.sections[p.block.id%LinkIndex.stride]? | continue
      for pos in LinkObjects.rowOffsets f.info text do
        let r := record f.data pos false
        if r.kind != 19 && r.kind != 20 then continue
        let some s := f.info.symbols[r.index]? | continue
        if r.kind == 19 && s.sect == 0 && !(defs.any fun d => d.kind == 6 && d.name == s.name) then
          return false
        seen := true
  return seen

def isExternal (f : Batch.ObjectFile) (imports : List Import) (p : Nat) :=
  f.info.symbols[number f.data (p+12) 4]?.any fun s =>
    s.sect == 0 && imports.any fun i => i.kind == 6 && i.name == s.name

/-- Pick the primary relocation and the matching helper or zero-width
marker. Any missing, misnamed or duplicate second row fails the exact
comparison with the decoded pairs. -/
def namedRows (f : Batch.ObjectFile) (imports : List Import) (ps : List Nat) :=
  let own := fun p => !isExternal f imports p
  let gd := (ps.filter fun p => number f.data (p+8) 4 == 19 && own p).map fun p => number f.data p 8
  ps.partition fun p =>
    let r := record f.data p false
    ([19,34,35].contains r.kind && own p) ||
      ((r.kind == 4 || viaGot r.kind) && gd.any fun off => r.offset == off+8)

def lower (u : TlsUse.Use) (a : Anchor) (base : Nat) : Use :=
  if u.slot.model == .gd then
    .direct ⟨".text",base+u.field+8,a,0,false,.gd⟩
  else
    .direct ⟨".text",base+u.field,a,0,false,.desc⟩

def localUse (a : TlsLocal.Access) (base : Nat) : Use :=
  if a.lookup then .moduleBase (base+a.callField) (viaGot a.callKind)
  else .direct ⟨".text",base+a.field,⟨a.label,a.withinPart⟩,0,false,.dtp⟩

def separate (f : Batch.ObjectFile) (gs : List Batch.Group) (text : Section) (base : Nat)
    (imports : List Import) (locate : Objects.Symbol → Except String TlsLocal.Location)
    (ps : List Nat) : Except String (List Use × List Nat) := do
  let (ld,rest) := TlsLocal.selectedRows f.data ps
  let (named,other) := namedRows f imports rest
  if ld.isEmpty && named.isEmpty then return ([],other)
  need (text.kind == 1 && text.flags &&& 7 == 6) "expected executable TLS sequence in code"
  let resolver := f.info.symbols.toList.findIdx helper
  let rs := named.map fun p => record f.data p false
  let localRows := ld.map fun p => record f.data p false
  let ldCall := localRows.any (·.kind == 20)
  let descriptor := rs.any fun r =>
    r.kind == 34 && f.info.symbols[r.index]?.any TlsLocal.moduleSymbol
  need ((ldCall || descriptor) == localRows.any (·.kind == 21))
    "incomplete executable local-dynamic access"
  let calls := rs.any (·.kind == 19) || ldCall
  need (!calls || resolver < f.info.symbols.size) "missing executable TLS resolver"
  let accesses ← TlsLocal.accesses f.data f.info gs text locate localRows resolver
  let uses ← (TlsUse.primary rs).mapM fun (r,k) => do
    let some s := f.info.symbols[r.index]? | throw "bad executable TLS symbol"
    need (r.kind == 19 || r.kind == 34) "unexpected executable TLS marker"
    let model := if r.kind == 19 then TlsUse.Model.gd else .desc
    let u : TlsUse.Use := ⟨r.offset,r.index,⟨s.name,model⟩,[],[],k⟩
    need (TlsUse.instructions f.data text u) "invalid executable TLS instruction sequence"
    if TlsLocal.moduleSymbol s then
      need (r.kind == 34) "expected a module-base descriptor"
      return (u,Use.moduleDescriptor (base+r.offset))
    let a ← locate s
    pure (u,lower u ⟨a.label,a.value⟩ base)
  need (rs == uses.flatMap (·.1.input resolver)) "unpaired executable TLS relocation or wrong addend"
  return (accesses.map (localUse · base) ++ uses.map Prod.snd,other)

end LinkReference.Dynamic.ExecTls
