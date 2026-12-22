import LinkReferenceDynamicPublicationEffects

/-! A writer audit on the reference side and independent loader runs
on both sides. Each input is interpreted with its own symbol indices,
relocation order, load biases, resolver instructions and data bytes. -/
namespace LinkReference.Dynamic.Publication.MixedPair
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Resolver.Execution (initial)

/-- Only the C ABI imports are outside the application group. Recover
their physical indices before applying the external-startup policy. -/
def driver (j : Job) (main : Option Nat) (o : Image) (libs : List InputFile) :=
  let imports := (o.raw.drop 1).indexed.map fun (k,r) =>
    ((j.imports.indexed.find? fun (i,_) => reference j o (i+1) (k+1)).map Prod.snd).getD
      (Import.mk r.name (r.info%16) [] none)
  {j with libraries := if libs.isEmpty then j.libraries else InputFile.place libs [],
          imports := if main.isSome then imports else j.imports}

def synthetic (o : Image) (i : Nat) :=
  o.raw[i]?.any fun r => r.shndx == 0xfff1 && r.info == 17 && r.visibility == 0 &&
    r.value == 0 && o.size i == 0 && o.ver.definitions.contains r.name &&
    o.ver.entries[i]?.join == some ⟨r.name,false,none⟩

structure Object where
  owner : Name
  needed : List Name
  definitions : List Name
  requirements : List (Name × Name)
  weak : List (Name × Name)
  flags : List Bool
  symbols : List Row
  bindings : List Binding

def observe (j : Job) (main : Option Nat) (os : List Image) (m : Relr.Store.File) (o : Image) :
    Except String Object := do
  let d := o.dir
  let ts := d.ts
  let flags := [d.pie,d.noOpen,d.noDelete,Lazy.eager policy ts,(ts.lookup 16).isSome ||
    ((ts.lookup 30).getD 0).testBit 1,((ts.lookup 30).getD 0).testBit 0,
    ((ts.lookup 0x6ffffffb).getD 0).testBit 7]
  need (validTags 62 true (ts.filter fun t =>
    ![0x6ffffef6,0x6ffffef7,0x70000000,0x70000001,0x70000003].contains t.1))
    "unsupported dynamic metadata"
  let indices := (List.range o.raw.length).filter (!synthetic o ·)
  let symbols ← indices.mapM (row os o m)
  let rs := (← Runtime.records o).filter (!·.padding)
  let bindings ← rs.mapM (binding j main os m o)
  return ⟨d.soname,d.needed,o.ver.definitions,o.ver.requirements,o.ver.weakRequirements,
    flags,symbols,bindings⟩

def Matches (l r : Object) :=
  l.owner = r.owner ∧ l.needed = r.needed ∧ l.definitions = r.definitions ∧
  l.requirements.Perm r.requirements ∧ l.weak.Perm r.weak ∧ l.flags = r.flags ∧
  l.symbols.Perm r.symbols ∧ l.bindings.Perm r.bindings

instance (l r) : Decidable (Matches l r) := by unfold Matches; infer_instance

def Same (ls rs : List Object) :=
  ls.length = rs.length ∧ ∀ p ∈ ls.zip rs, Matches p.1 p.2

instance (ls rs) : Decidable (Same ls rs) := by unfold Same; infer_instance

structure Side (j : Job) (main : Option Nat) (b : ByteArray) (libs : List InputFile) (fuel : Nat) where
  root : Image
  decoded : Mixed.image (j.root b) = .ok root
  options : Options j b root
  properties : Ibt.Root j b
  pages : Protects j root
  uses : Inputs j root
  group : Extended.Group (driver j main root libs) main root initial
  run : Execution group fuel
  objects : List Object
  observed : run.images.mapM (observe (driver j main root libs) main run.images run.mem) = .ok objects

def inspect (j : Job) (main : Option Nat) (b : ByteArray) (libs : List InputFile) (fuel : Nat) :
    Except String (Side j main b libs fuel) := do
  let ⟨root,decoded⟩ ← Extended.witness (Mixed.image (j.root b))
  let ⟨opts⟩ ← Extended.require (Options j b root) "different loader options, identity or dependencies"
  let ⟨pages⟩ ← Extended.require (Protects j root) "invalid GNU_RELRO coverage"
  let ⟨props⟩ ← Ibt.checkRoot j b
  let uses ← inputs j root
  let job := driver j main root libs
  let g ← Extended.group job main root initial
  let x ← execute g fuel
  let ⟨objects,h⟩ ← Extended.witness (x.images.mapM (observe job main x.images x.mem))
  return ⟨root,decoded,opts,props,pages,uses,g,x,objects,h⟩

structure Certificate (j : Job) (main : Option Nat) (b : ByteArray) (libs : List InputFile) (fuel : Nat) where
  reference : ByteArray
  linked : Copies.link j main = .ok reference
  left : Side j main reference [] fuel
  right : Side j main b libs fuel
  properties : Ibt.Same left.group.libs right.group.libs
  same : Same left.objects right.objects
  effects : left.run.events.Perm right.run.events

def compare (j : Job) (main : Option Nat) (b : ByteArray) (libs : List InputFile) (fuel : Nat) :
    Except String (Certificate j main b libs fuel) := do
  let ⟨ref,linked⟩ ← Extended.witness (Copies.link j main)
  let l ← inspect j main ref [] fuel
  let r ← inspect j main b libs fuel
  let ⟨props⟩ ← Extended.require (Ibt.Same l.group.libs r.group.libs) "different provider properties"
  let ⟨same⟩ ← Extended.require (Same l.objects r.objects) "different symbols, dependencies or bindings"
  let ⟨effects⟩ ← Extended.require (l.run.events.Perm r.run.events) "different IFUNC executions"
  return ⟨ref,linked,l,r,props,same,effects⟩

end LinkReference.Dynamic.Publication.MixedPair
