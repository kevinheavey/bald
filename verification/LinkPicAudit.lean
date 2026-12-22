import LinkPicHints
import LinkReferencePropertyAudit

/-! Check static GOT accesses in a different producer's file.
Recover one address per key, without assuming a table order, section
name or stride between successive keys. A cursor recovered from one
use is just a hint. All uses and the entire pointed-to word have to
agree with the same placement of the actual input contributions. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkPlan LinkLayout Relr.Elf

structure Placement where
  layout : Layout
  slot : Key → Base
  table : Base

/-- GOT32 offsets in GNU and Bald files can point *backwards* from
the GOT base at the start of .got.plt. Interpret those four bytes as
a signed displacement. Large-model offsets wrap modulo 2^64. -/
def offsetKind (k : Kind) := k == .signed32 || k == .abs64

private def recover (l : Layout) (b : ByteArray) (table : Base) (us : List Use) (k : Key) : Base :=
  let failure : Base := ⟨0,0,b.size⟩
  match us.find? (fun u => u.site.key == k && u.edits.isEmpty) with
  | none => failure
  | some u =>
    let a := u.site
    let part := atId l a.owner
    let form := a.kind.form
    let disp := form.extend (number b (part.file+a.offset) form.width)
    let base := if offsetKind a.kind then table.address else part.address + a.offset
    let addr := (((base : Int) + disp - a.addend) % modulus).toNat
    match Relr.Mapping.mapRange (segments b) b.size addr 8 with
    | none => failure
    | some off => ⟨0,addr,off⟩

def locate (j : Job) (b : ByteArray) (l : Layout) (base : Base) (relax : Bool) : Placement :=
  let us := j.parts.flatMap (uses j relax)
  let table := (keysOf us).map fun k => (k,recover l b base us k)
  ⟨l,(fun k => (table.lookup k).getD ⟨0,0,b.size⟩),base⟩

/-- PC-relative uses work as if each slot were its own one-word
table. Base-relative uses require the actual distance to that slot.
A GOTPC or GOTOFF field refers to the table itself. -/
def lowered (j : Job) (x : Placement) (p : Part) (us : List Use) (a : Site) : Field :=
  if keeps us a && offsetKind a.kind then
    { indirect x.layout (x.slot a.key) [] a with
      target := difference (x.slot a.key).address x.table.address }
  else
    let base := if !keeps us a && needsBase ((p.got.lookup a.offset).getD 0)
      then x.table else x.slot a.key
    lowerSite j x.layout base [] p us a

def image (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) : Image :=
  let body := j.parts.flatMap fun p =>
    let us := uses j relax p
    p.block.sites.map (lowered j x p us)
  let pointers := (gotKeys j relax).map fun k => pointer j x.layout (x.slot k) [] k
  ⟨b.size,body ++ pointers,bytes b⟩

def Verified (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :=
  Mapping j x.layout b ∧
  (∀ k ∈ gotKeys j relax, ∃ h ∈ loads b, Houses (synthetic j 0 ".got" 8 3 8) (x.slot k) h) ∧
  Valid (image j b x relax)

instance (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :
    Decidable (Verified j b x relax) := by
  unfold Verified
  infer_instance

def pcOnly (j : Job) :=
  j.parts.all fun p => p.got.all fun r =>
    moduleOffset r.2 || !needsBase r.2 && ((gotKind r.2).any (fun k => k == .pc32 || k == .pc64))

/-- In named images the ABI symbol is a candidate base. Check its
mapping here. The field check tests all GOTPC uses against it and
recomputes each offset from the observed slot or selected definition. -/
def tableBase (j : Job) (b : ByteArray) (pie : Bool) : ResultOf Base := do
  if pcOnly j then return ⟨0,0,0⟩
  let f ← Objects.readInfoAs 8 (if pie then 3 else 2) b
  let [s] := f.symbols.toList.filter fun s =>
    s.sect != 0 && s.name == LinkReserved.ascii "_GLOBAL_OFFSET_TABLE_"
    | throw "expected one GOT base symbol"
  let some off := Relr.Mapping.mapRange (segments b) b.size s.value 8
    | throw "unmapped GOT base"
  let base : Base := ⟨0,s.value,off⟩
  need (decide (∃ h ∈ loads b, Houses (synthetic j 0 ".got" 8 3 8) base h))
    "expected an aligned writable GOT base"
  return base

def placement (j : Job) (provided : List (List Nat)) (b : ByteArray) (relax : Bool) (stripped := false) : ResultOf Placement := do
  need (Stripped.bounded b) "PHDR extent"
  need (!stripped || pcOnly j) "stripped GOT audit requires PC-relative uses"
  PropertyAudit.verify j b stripped
  let l ← (if stripped then fromEntry j b relax else fromLabels j provided b relax false)
  let base ← tableBase j b false
  return locate j b l base relax

def audit (j : Job) (provided : List (List Nat)) (b : ByteArray) (relax : Bool) (stripped := false) : ResultOf Placement := do
  let x ← placement j provided b relax stripped
  if Verified j b x relax then return x
  else throw "observed bytes or load map do not implement GOT references"

theorem audited {j : Job} {provided : List (List Nat)} {b : ByteArray} {relax stripped : Bool} {x : Placement}
    (ok : audit j provided b relax stripped = .ok x) : Verified j b x relax := by
  obtain ⟨_,_,rest⟩ := bind_read ok
  split at rest
  · simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst x
    assumption
  · contradiction

end LinkReference.Pic.Audit
