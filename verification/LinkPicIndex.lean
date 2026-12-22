import LinkPicUse
import LinkPlanIndex

/-! Lower a large GOT link with one table of bindings and one of bases.
The specification looks up both for each byte of the image. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan LinkObjects LinkResolve Relr.Elf

structure Tables where
  find : Resolve
  base : Nat → Base

def relaxableBy (j : Job) (find : Resolve) (k : Key) : Bool :=
  (k.bind find).any fun d => d.kind != 6 && !j.absoluteIds.contains d.sectionId

def usesBy (j : Job) (find : Resolve) (relax : Bool) (p : Part) : List Use :=
  p.block.sites.filterMap fun a => do
    let code ← p.got.lookup a.offset
    guard (!slotless code)
    let edits := if relax && relaxableBy j find a.key then relaxAt p a code else []
    return ⟨a,edits⟩

def valueBy (t : Tables) (d : Defn) := (t.base d.sectionId).address + d.value

def placedBy (t : Tables) (a : Site) : Field :=
  let b := t.base a.owner
  let value := if a.kind.isSize then Defn.size else valueBy t
  ⟨a.kind, b.file + a.offset, b.address + a.offset,((a.key.bind t.find).map value).getD 0, a.addend⟩

def indirectBy (t : Tables) (got : Base) (keys : List Key) (a : Site) : Field :=
  let b := t.base a.owner
  let off := 8 * keys.idxOf a.key
  let addr := match a.kind with
    | .signed32 | .abs64 => off
    | _ => got.address + off
  ⟨a.kind,b.file + a.offset,b.address + a.offset,addr,a.addend⟩

def lowerBy (t : Tables) (got : Base) (keys : List Key) (p : Part) (us : List Use) (edits : List Edit)
    (a : Site) : Field :=
  if keeps us a then indirectBy t got keys a
  else
    let f := placedBy t a
    let edit := if a.kind == .literal then edits.find? (fun e => e.offset == a.offset) else none
    match edit with
    | none => viaBase got ((p.got.lookup a.offset).getD 0) f
    | some e => { f with addend := e.value }

def slotBy (j : Job) (t : Tables) (k : Key) :=
  match k.bind t.find, j.threadPointer with
  | some d, some tp => if d.kind == 6 then (((valueBy t d : Int) - tp) % modulus).toNat else valueBy t d
  | _, _ => ((k.bind t.find).map (valueBy t)).getD 0

def pointerBy (j : Job) (t : Tables) (got : Base) (keys : List Key) (k : Key) : Field :=
  let off := 8 * keys.idxOf k
  ⟨.abs64,got.file + off,got.address + off,slotBy j t k,0⟩

def fieldsBy (j : Job) (t : Tables) (got : Base) (relax : Bool) : List Field :=
  let parts := j.parts.map fun p => (p,usesBy j t.find relax p)
  let keys := keysOf (parts.flatMap Prod.snd)
  let body := parts.flatMap fun (p,us) =>
    let edits := us.flatMap Use.edits
    p.block.sites.map (lowerBy t got keys p us edits)
  body ++ (keys ++ anchor j keys).map (pointerBy j t got keys)

def indexedKeys (j : Job) (relax : Bool) :=
  let find := (winners j.source.input).find
  keysOf (j.parts.flatMap (usesBy j find relax))

def indexedFields (j : Job) (l : Layout) (got : Base) (relax : Bool) : List Field :=
  let index := winners j.source.input
  let bases := AddressIndex.build l
  fieldsBy j ⟨index.find,AddressIndex.atBase bases⟩ got relax

theorem usesBy_lookup (j : Job) (relax : Bool) :
    usesBy j (lookup j.source.input) relax = uses j relax := rfl

@[csimp] theorem gotKeys_indexed : gotKeys = indexedKeys := by
  funext j relax
  simp only [gotKeys,indexedKeys,winners,usesBy_lookup]

@[csimp] theorem fields_indexed : fields = indexedFields := by
  funext j l got relax
  simp only [fields,indexedFields,fieldsBy,winners,AddressIndex.atBase_build,usesBy_lookup,
    gotKeys,List.flatMap_map]
  rfl

end LinkReference.Pic
