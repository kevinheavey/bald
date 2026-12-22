import LinkReferenceDynamicWeak

/-! COMMON has no physical input section. Keep one reserved id per
spelling through GC, then allocate storage after the packed BSS and
before executable COPY slots. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

def commonId (name : Name) := LinkIndex.inputCommon + LinkIndex.stride * LinkObjects.key name

def globals (f : ObjectFile) :=
  f.info.symbols.toList.filter fun s => s.binding != 0 &&
    !f.discarded.contains (if LinkIndex.isCommon s.sect then commonId s.name else s.sect)

namespace Common

def requests (fs : List ObjectFile) :=
  (fs.flatMap globals).filter (fun s => LinkIndex.isCommon s.sect)

def declarations (fs : List ObjectFile) :=
  ((fs.flatMap globals).filter (·.sect != 0)).map (LinkObjects.fromSymbol 0 0)

def allocations (fs : List ObjectFile) :=
  if (requests fs).isEmpty then [] else LinkResolve.allocations (declarations fs)

def visibility (rows : List Objects.Symbol) (s : Objects.Symbol) :=
  if rows.isEmpty then s else
  {s with other := rows.foldl (fun a r =>
    if r.name == s.name then mergeVisibility a r.other else a) s.other}

def provisional (fs : List ObjectFile) : List Objects.Symbol :=
  (allocations fs).map fun c => ⟨c.name,c.defn.sectionId,0x11,0,0,c.size⟩

def regular (files : List ObjectFile) : Except String (List Objects.Symbol) := do
  let ordinary := files.indexed.flatMap fun (i,f) =>
    ((globals f).filter (fun s => s.sect != 0 && !LinkIndex.isCommon s.sect)).map
      fun s => {s with sect := s.sect + LinkIndex.stride * i}
  let defs ← regularDefinitions (ordinary ++ provisional files)
  return defs.map (visibility (requests files))

def sweep (marked : List Nat) (f : ObjectFile) : ObjectFile :=
  let ids := (requests [f]).map (commonId ·.name)
  {f with discarded := f.discarded ++ ids.filter (!marked.contains ·)}

def storage (files : List ObjectFile) (gs : List Group) : Group :=
  (gs.find? (·.piece.label == ".bss")).getD
    ⟨⟨".bss",⟨2 + LinkIndex.stride * files.length,8,3,0,0,0,0,0⟩,1,[]⟩,[]⟩

def Layout (cs : List LinkResolve.Common) (base : Nat) (p : Piece) (ds : List Objects.Symbol) :=
  p.label = ".bss" ∧ p.sec.kind = 8 ∧ p.sec.flags = 3 ∧ p.content = [] ∧
  0 < p.align ∧ page % p.align = 0 ∧ p.sec.size < 2^47 ∧
  (ds.map Objects.Symbol.name) = (cs.map LinkResolve.Common.name) ∧
  (∀ c ∈ cs, ∃ d ∈ ds, d.name = c.name ∧ d.info = 0x11 ∧ d.sect = p.sec.index ∧
    d.size = c.size ∧ 0 < c.alignment ∧ p.align % c.alignment = 0 ∧
    d.value % c.alignment = 0 ∧ base ≤ d.value ∧ d.value + max 1 d.size ≤ p.sec.size) ∧
  ds.Pairwise (fun a b => a.value + max 1 a.size ≤ b.value)

instance (cs base p ds) : Decidable (Layout cs base p ds) := by
  unfold Layout
  infer_instance

def extend (cs : List LinkResolve.Common) (g : Group) : Group × List Objects.Symbol := Id.run do
  let p := g.piece
  let mut size := p.sec.size
  let mut align := p.align
  let mut rows := []
  for c in cs do
    let pos := alignTo size c.alignment
    rows := Objects.Symbol.mk c.name p.sec.index 0x11 0 pos c.size :: rows
    size := pos + max 1 c.size
    align := max align c.alignment
  return ({g with piece := {p with align,sec := {p.sec with size}}},rows.reverse)

def install (files : List ObjectFile) (gs : List Group) :
    Except String (List Group × List Objects.Symbol) := do
  let cs := allocations files
  if cs.isEmpty then return (gs,[])
  let old := storage files gs
  let (bss,ds) := extend cs old
  if Layout cs old.piece.sec.size bss.piece ds then
    return ((gs.filter (·.piece.label != ".bss")) ++ [bss],ds)
  throw "invalid COMMON storage or alignment exceeding one page"

end Common
end LinkReference.Dynamic.Batch
