import LinkReferenceDynamicRelr
import LinkReferenceDynamicPatch
import DynPltX86Image

/-! Share one x86-64 PLT entry and JUMP_SLOT per called dynamic symbol.
The code and cold resolver words use the same constructors checked
against Bald's writer. -/
namespace LinkReference.Dynamic
open Relr Relr.Dynamic.PltX86

def bases (m : Map) : Bases :=
  ⟨addr m ".plt",addr m ".plt.sec",addr m ".got.plt",addr m ".rela.plt"⟩

def words (w : Nat) (xs : List Nat) : List Cell :=
  xs.indexed.map fun (i,x) => ⟨w*i,w,x⟩

def pltChunks (j : Job) (m : Map) : List Chunk :=
  if j.calls.isEmpty then [] else
  let v := bases m
  let slots := j.jumps.indexed
  let ibt := j.ibt
  let entries := slots.flatMap fun (i,_) => Mir.entry v i ibt
  let code := Mir.header v ibt ++
    (if ibt then slots.flatMap (fun (i,_) => Mir.tailCode v i) else entries)
  let bound : List Chunk := if ibt then
    [⟨".plt.sec",1,6,16,16,"",0,literalCells 0 entries⟩] else []
  let got := [addr m ".dynamic",0,0] ++ slots.map fun (i,_) => Mir.cold v i ibt
  let rel := slots.flatMap fun (i,sym) => Mir.fields v i sym false ibt
  [⟨".plt",1,6,16,16,"",0,literalCells 0 code⟩] ++ bound ++
  [⟨".got.plt",1,3,8,8,"",0,words 8 got⟩,
   ⟨".rela.plt",4,2,8,24,".dynsym",index m ".got.plt",words 8 rel⟩]

def pltTags (j : Job) (m : Map) : List (Nat × Nat) :=
  if j.calls.isEmpty then [] else
  [(3,(bases m).got),(23,(bases m).rel),(2,24*j.jumps.length),(20,7)]

def dest (j : Job) (m : Map) (r : Reference) :=
  entryPC (bases m) (j.jumps.idxOf r.sym) j.ibt

def nextPC (m : Map) (r : Reference) := addr m ".text" + r.offset + 4

/-- The list of displacement words is independent of patch order.
An indirect branch and a MOV may share a destination. -/
def dynamicDisplacements (j : Job) (m : Map) : List (Nat × Nat) :=
  j.calls.map (fun r => (r.offset,disp (dest j m r) (nextPC m r))) ++
    j.fixups.indirect.map (fun r =>
      (r.offset,disp (j.fixups.target m r) (addr m ".text"+r.offset+r.operand.width))) ++
    j.fixups.fixed.map (fun r =>
      (r.offset,disp (j.fixups.fixedTarget m r) (addr m ".text"+r.offset+r.operand.width)))

/-- Each displacement can reuse the same slot order. Rebuilding it
for every access dominates the cost of linking static Rust code. -/
def cachedDisplacements (j : Job) (m : Map) : List (Nat × Nat) :=
  let slots := j.fixups.slots
  let anchors := j.fixups.anchors
  j.calls.map (fun r => (r.offset,disp (dest j m r) (nextPC m r))) ++
    j.fixups.indirect.map (fun r =>
      (r.offset,disp (Fixups.indirectAt m slots r) (addr m ".text"+r.offset+r.operand.width))) ++
    j.fixups.fixed.map (fun r =>
      (r.offset,disp (Fixups.fixedAt m slots.length anchors r) (addr m ".text"+r.offset+r.operand.width)))

@[csimp] theorem dynamicDisplacements_eq : dynamicDisplacements = cachedDisplacements := rfl

def displacements (j : Job) (m : Map) (label : String) : List (Nat × Nat) :=
  (if label == ".text" then dynamicDisplacements j m else []) ++ j.direct.filterMap fun r =>
    let f := r.field m
    if r.source == label then some (r.offset,f.kind.form.bits f.expression) else none

def patches (j : Job) (m : Map) (label : String) :=
  ((displacements j m label).map fun (off,d) => FileHistory.word 4 false off d) ++
    j.implicitWrites m label

def materialize (j : Job) (m : Map) (p : Piece) :=
  let ws := patches j m p.label
  if ws.isEmpty then p.content else
  patched p.content ws

def Job.fields (j : Job) (m : Map) := j.direct.map (·.field m)

def LocalFields (j : Job) (m : Map) (b : ByteArray) (o : Relr.Dynamic.Dso) :=
  LinkLayout.Valid ⟨b.size,j.fields m,Elf.bytes b⟩ ∧
  ∀ f ∈ j.fields m, Mapping.mapRange o.dir.ss b.size f.file f.width = some f.file ∧
    ∀ r ∈ o.rs, r.site+8 ≤ f.file ∨ f.file+f.width ≤ r.site

instance (j m b o) : Decidable (LocalFields j m b o) := by
  unfold LocalFields
  infer_instance

def jumpRequest (m : Map) (o : Relr.Dynamic.Dso) (x : Nat × Nat) :
    Option Relr.Dynamic.Request := do
  return ⟨slot (bases m) x.1,.jump (← o.symbols[x.2]?)⟩

instance (v : Bases) (n : Nat) (ibt : Bool) : Decidable (Relr.Dynamic.PltX86.Layout v n ibt) := by
  letI (p n g sz : Nat) : Decidable (reachable p n g sz) := by unfold reachable; infer_instance
  exact decidable_of_iff
    (reachable v.plt (16+16*n) v.got (24+8*n) ∧
      (ibt = true → reachable v.bound (16*n) v.got (24+8*n)) ∧
      (v.plt+16+16*n ≤ v.got ∨ v.got+24+8*n ≤ v.plt) ∧ v.plt+16+16*n < 2^64)
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.header,h.bound,h.apart,h.limit⟩⟩

def Calls (j : Job) (m : Map) (b : ByteArray) :=
  let v := bases m
  (j.jumps ≠ [] → Relr.Dynamic.PltX86.Layout v j.jumps.length j.ibt) ∧
  accept v v (Elf.bytes b) (addr m ".dynamic") j.ibt false j.jumps ∧
  ∀ r ∈ j.calls, fits (dest j m r) (nextPC m r) ∧
    Elf.number b (addr m ".text"+r.offset) 4 = disp (dest j m r) (nextPC m r)

instance (j : Job) (m : Map) (b : ByteArray) : Decidable (Calls j m b) := by
  unfold Calls fits
  infer_instance

end LinkReference.Dynamic
