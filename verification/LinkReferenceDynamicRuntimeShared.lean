import LinkReferenceDynamicRuntimeSharedSites

/-! Resolve the named symbols by the actual module search order and
lower the private tuples with this object's module number. The witness
uses the selected dependencies. Proofs can also use other placements
and preloads satisfying the same binding observations. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Dynamic.Runtime (Config Action Record valid)
open Relr.Dynamic.Tls (Module)

variable {x : Subject} {b : ByteArray}

def scope (s : Scan x b) (v : Template) (own delta : Nat) (preload ms : List Module) :=
  let self := TlsUse.Public.self b s.obj own delta
  preload ++ (if v.size = 0 then [] else [self]) ++ ms

def fresh (ms : List Module) := (ms.map (·.id)).foldl max 0 + 1

def Ordered (s : Scan x b) (v : Template) (keys : List Variable) (own delta : Nat)
    (preload ms : List Module) :=
  let all := scope s v own delta preload ms
  0 < own ∧ own < 2^64 ∧ v.size ≤ delta ∧ delta < 2^64 ∧ delta % v.align = 0 ∧
  (all.map (·.id)).Nodup ∧ Modules x [] ms ∧
  (∀ m ∈ preload, TlsUse.Runtime.Supplied m) ∧
  (∀ m ∈ all, m.segment.memsz < 2^64) ∧ ∀ k ∈ keys, k.Won all

instance (s : Scan x b) (v keys own delta preload ms) :
    Decidable (Ordered s v keys own delta preload ms) := by
  unfold Ordered
  infer_instance

structure Run (s : Scan x b) (v : Template) (keys : List Variable) (cfg : Config)
    extends Schedule s where
  own : Nat
  delta : Nat
  preload : List Module
  modules : List Module
  ordered : Ordered s v keys own delta preload modules
  other : Record → Action
  compiled : s.rows.mapM
    (TlsUse.Runtime.lower (scope s v own delta preload modules) s.obj cfg own other) = .ok cells
  safe : valid cells = true
  bound : 0 < cfg.descriptor ∧ cfg.descriptor < 2^64

def run (s : Scan x b) (v : Template) (keys : List Variable) (ms : List Module)
    (libs : List Relr.Dynamic.Mixed.Image) :
    Except String {t : Run s v keys TlsCompare.witness // t.modules = ms ∧ t.preload = []} := do
  let own := fresh ms
  let ⟨ordered⟩ ← Extended.require (Ordered s v keys own v.delta [] ms)
    "different shared TLS provider, binding or initialization"
  let all := scope s v own v.delta [] ms
  let ⟨cells,compiled⟩ ← Extended.witness (s.rows.mapM
    (TlsUse.Runtime.lower all s.obj TlsCompare.witness own (ordinary s libs)))
  let ⟨safe⟩ ← Extended.require (valid cells = true) "overlapping DSO relocations"
  let ⟨widths⟩ ← Extended.require
    (cells.map (fun c => (c.site,c.size)) = s.rows.map (fun r => (r.offset,width s.obj r)))
    "different DSO relocation widths"
  return ⟨⟨⟨cells,List.Perm.of_eq widths⟩,own,v.delta,[],ms,ordered,ordinary s libs,compiled,safe,by decide⟩,
    rfl,rfl⟩

/-- Keep the eager resolver-only ABI checks when an assembly caller
has a bounded body and a zero-sized symbol in the dynamic table. -/
def Strict (s : Scan x b) :=
  match x.input with
  | .mixed y true => TlsCompare.dedicated y.consumer = true →
      TlsCompare.Typed y.consumer s.obj s.rows
  | _ => True

instance (s : Scan x b) : Decidable (Strict s) := by
  unfold Strict
  split <;> infer_instance

structure Comparison (x : Subject) (b : ByteArray) extends Pair x b where
  shared : x.job.startup.isNone = true
  strict : Strict left ∧ Strict right
  block : Storage toPair
  first : Sites left block.value true
  second : Sites right block.value false
  keys : List Variable
  named : keys.map (·.name) = TlsUse.names x.imports
  application : Application.Agreement toPair
  leftRun : Run left block.value keys TlsCompare.witness
  rightRun : Run right block.value keys TlsCompare.witness
  supplied : leftRun.modules = x.modules ∧ rightRun.modules = application.other.modules ∧
    leftRun.preload = [] ∧ rightRun.preload = []
  installed : Application.Assigned left application.left.libs leftRun.cells ∧
    Application.Assigned right application.right.libs rightRun.cells

def compare (x : Subject) (b : ByteArray) (libs : List ByteArray) :
    Except String (Comparison x b) := do
  let ⟨shared⟩ ← Extended.require (x.job.startup.isNone = true) "expected a DSO"
  let p ← pair x b
  let ⟨strict⟩ ← Extended.require (Strict p.left ∧ Strict p.right)
    "expected an eagerly bound TLS consumer with matching dependencies and disjoint requests"
  let block ← storage p
  let f ← sites p.left block.value true
  let g ← sites p.right block.value false
  let app ← Application.check p libs
  let all := scope p.left block.value (fresh x.modules) block.value.delta [] x.modules
  let keys ← (TlsUse.names x.imports).mapM (select all)
  let ⟨named⟩ ← Extended.require (keys.map (·.name) = TlsUse.names x.imports)
    "missing shared TLS definition"
  let ⟨l,left,pre⟩ ← run p.left block.value keys x.modules app.left.libs
  let ⟨r,right,post⟩ ← run p.right block.value keys app.other.modules app.right.libs
  let ⟨assigned⟩ ← Extended.require (Application.Assigned p.left app.left.libs l.cells ∧
    Application.Assigned p.right app.right.libs r.cells) "missing shared application write"
  return ⟨p,shared,strict,block,f,g,keys,named,app,l,r,⟨left,right,pre,post⟩,assigned⟩

end LinkReference.Dynamic.RuntimeCompare.Shared
