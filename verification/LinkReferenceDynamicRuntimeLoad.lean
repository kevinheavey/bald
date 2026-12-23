import LinkReferenceDynamicRuntimeImports
import LinkReferenceDynamicRuntimeBindings
import LinkReferenceDynamicTlsCompare

/-! Resolve each physical TLS request in the scope of its own
executable. The validation witnesses a run, and the observation
theorems quantify over every admissible runtime configuration. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Dynamic.Tls (Module lookup)
open Relr.Dynamic.Runtime (Action Record Config valid word)

variable {x : Subject} {b : ByteArray}

def scope (s : Scan x b) (v : Template) (ms : List Module) :=
  TlsUse.Public.self b s.obj ((ms.map (·.id)).foldl max 0 + 1) v.delta :: ms

structure Run (s : Scan x b) (v : Template) (keys : List Variable) (ms : List Module)
    (cfg : Config) extends Load s v where
  modules : Modules x keys ms
  other : Record → Action
  compiled : s.rows.mapM (TlsUse.Runtime.lower (scope s v ms) s.obj cfg 0 other) = .ok cells
  regular : ∀ k ∈ keys, lookup (scope s v ms) k.name = lookup ms k.name
  bound : 0 < cfg.descriptor ∧ cfg.descriptor < 2^64

def run (s : Scan x b) (v : Template) (keys : List Variable) (ms : List Module)
    (cfg : Config) (other : Record → Action) : Except String (Run s v keys ms cfg) := do
  let ⟨modules⟩ ← Extended.require (Modules x keys ms) "different TLS provider or initialization"
  let ⟨regular⟩ ← Extended.require (∀ k ∈ keys, lookup (scope s v ms) k.name = lookup ms k.name)
    "TLS import shadowed by executable"
  let ⟨bound⟩ ← Extended.require (0 < cfg.descriptor ∧ cfg.descriptor < 2^64)
    "missing descriptor resolver"
  let ⟨cells,compiled⟩ ← Extended.witness
    (s.rows.mapM (TlsUse.Runtime.lower (scope s v ms) s.obj cfg 0 other))
  let ⟨safe⟩ ← Extended.require (valid cells = true) "overlapping executable relocations"
  let ⟨widths⟩ ← Extended.require
    (cells.map (fun c => (c.site,c.size)) = s.rows.map (fun r => (r.offset,width s.obj r)))
    "changed relocation widths"
  let ⟨installed⟩ ← Extended.require (∀ r ∈ s.rows, r.kind = 18 → r.addend = 0 →
    ∀ d ∈ s.obj.raw[r.index]?, LocalSymbol v s.obj r.index d →
      Relr.Dynamic.Runtime.Cell.mk r.offset (.data (word (encoded v d.value))) ∈ cells) "different local TPOFF64 value"
  return ⟨⟨⟨cells,List.Perm.of_eq widths⟩,safe,installed⟩,modules,other,compiled,regular,bound⟩

/-- Install the actual application bindings. The interpreter, language
ABI and other unrelated requests retain width witnesses. -/
@[macro_inline] def ordinary (s : Scan x b) (libs : List Relr.Dynamic.Mixed.Image) : Record → Action :=
  let indices := (Application.requests x).map (Application.index s.obj ·.decl)
  fun r =>
    if r.padding then .data []
    else if indices.contains r.index then
      ((Application.action s.obj libs r).toOption.map (·.action)).getD (.data [])
    else if r.kind == 5 then .copy 0 (s.obj.size r.index) (s.obj.size r.index)
    else .data (word 0)

structure Comparison (x : Subject) (b : ByteArray) extends LocalPair x b where
  firstImports : Imports first
  secondImports : Imports second
  keys : List Variable
  named : keys.map (·.name) = TlsUse.names x.imports
  application : Application.Agreement toPair
  used : x.tls.isEmpty = false ∨ x.imports.isEmpty = false ∨
    (Application.PrivateTls.views application.left.libs).isEmpty = false
  leftRun : Run left block.value keys x.modules TlsCompare.witness
  rightRun : Run right block.value keys application.other.modules TlsCompare.witness
  installed : Application.Assigned left application.left.libs leftRun.cells ∧
    Application.Assigned right application.right.libs rightRun.cells

def compareTls (x : Subject) (b : ByteArray) (libs : List ByteArray := []) :
    Except String (Comparison x b) := do
  let p ← localPair x b
  let app ← Application.check p.toPair libs
  let ⟨ok⟩ ← Extended.require (x.tls.isEmpty = false ∨ x.imports.isEmpty = false ∨
    (Application.PrivateTls.views app.left.libs).isEmpty = false)
    "expected local executable TLS accesses, imports or private TLS dependencies"
  let l ← imports p.first
  let r ← imports p.second
  let keys ← variables x
  let ⟨named⟩ ← Extended.require (keys.map (·.name) = TlsUse.names x.imports) "missing TLS provider"
  let first ← run p.left p.block.value keys x.modules TlsCompare.witness (ordinary p.left app.left.libs)
  let second ← run p.right p.block.value keys app.other.modules TlsCompare.witness
    (ordinary p.right app.right.libs)
  let ⟨assigned⟩ ← Extended.require (Application.Assigned p.left app.left.libs first.cells ∧
    Application.Assigned p.right app.right.libs second.cells) "missing application write"
  return ⟨p,l,r,keys,named,app,ok,first,second,assigned⟩

end LinkReference.Dynamic.RuntimeCompare
