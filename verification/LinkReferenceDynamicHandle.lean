import LinkReferenceDynamicExecTls

/-! A Linux PIE that registers C++ destructors needs a unique handle.
Give it a private definition in the regular symbol pass, before any
references are bound. Its value after relocation is its own address. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

namespace Handle

def name := ascii "__dso_handle"
def label := ".data.rel.ro"

def storage (gs : List Group) (fresh : Nat) : Group :=
  (gs.find? (·.piece.label == label)).getD
    ⟨⟨label,⟨fresh,1,3,0,0,0,0,0⟩,8,[]⟩,[]⟩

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

/-- Existing contributions retain their offsets and identities. A new
group gets an index beyond all input section identities. -/
def install (gs : List Group) (files : List ObjectFile) (enabled : Bool) :
    Except String (List Group × Option Group) := do
  if !enabled then return (gs,none)
  let rows := files.flatMap fun f => f.info.symbols.toList.filter fun s =>
    s.binding != 0 && s.name == name
  if rows.isEmpty then return (gs,none)
  need (rows.all fun s => s.sect == 0 && [1,2].contains s.binding && [0,1].contains s.kind &&
    (s.other == 0 || s.other == 2) && s.value == 0 && s.size == 0)
    "invalid __dso_handle declaration"
  let g := storage gs (1 + LinkIndex.stride * files.length)
  return ((gs.filter (·.piece.label != label)) ++ [extend g],some g)

open Relr.Dynamic.PltX86 (disp fits)

def address (m : Map) (n : Nat) := addr m label + n

def selects (n : Nat) (r : Direct) :=
  r.label == label && r.value == n && r.source == ".text" && r.addend == -4

/-- A private runtime handle has no dynamic symbol. For every text
reference ending at the displacement, also check its address and
that no loader write can overlap that displacement. -/
def Checked (opt : Option Nat) (j : Job) (m : Map) (b : ByteArray)
    (raw : List Relr.Dynamic.DynSym) (relative safe : Nat → Nat → Prop) :=
  ∀ n ∈ opt.toList,
    let dest := address m n
    (∀ s ∈ raw, s.name ≠ name) ∧ dest % 8 = 0 ∧ relative dest dest ∧
    ∀ r ∈ j.direct, selects n r = true →
      let p := addr m ".text"+r.offset
      fits dest (p+4) ∧ number b p 4 = disp dest (p+4) ∧ safe p 4

def Installed (opt : Option Nat) (j : Job) (m : Map) (b : ByteArray) (o : Relr.Dynamic.Dso) :=
  Checked opt j m b o.raw (fun p v => rebaseRequest o p v ∈ o.rs) (ExecTls.Protected o b.size)

instance (opt j m b o) : Decidable (Installed opt j m b o) := by
  unfold Installed Checked fits
  infer_instance

end Handle
end LinkReference.Dynamic.Batch
