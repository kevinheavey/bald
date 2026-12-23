import LinkReferenceDynamicExecTls

/-! A Linux PIE that registers C++ destructors needs a unique handle.
Give it a private definition in the regular symbol pass, before any
references are bound. Its value after relocation is its own address. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

namespace Handle

def name := ascii "__dso_handle"
def label := ".data.rel.ro"

def offset (g : Group) := alignTo g.piece.sec.size 8

def extend (g : Group) : Group :=
  let p := g.piece
  let n := offset g + 8
  {g with piece := {p with
    align := max p.align 8, sec := {p.sec with size := n},
    content := p.content ++ List.replicate (n-p.content.length) 0}}

def definition (g : Group) : Objects.Symbol :=
  ⟨name,g.piece.sec.index,0x11,2,offset g,8⟩

def pointer (g : Group) : LocalPointer := ⟨label,offset g,label,offset g⟩

open Relr.Dynamic.PltX86 (disp fits)

def address (m : Map) (n : Nat) := addr m label + n

end Handle

end LinkReference.Dynamic.Batch
