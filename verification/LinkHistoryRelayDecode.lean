import LinkHistoryRelayTarget
import LinkReferenceDynamicChain

/-! Follow an integer forwarding function in any DSO of the current
group. Match its entire body. A tail jump reuses the return address.
A call after reserving eight bytes restores that space and returns
without changing RAX. No argument register is touched in either case. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic
open Relr.Dynamic.PltX86 Relr.Elf

inductive Form where
  | call | callGot | tail | tailGot
  deriving DecidableEq

def wrapper : List Nat → Option Form
  | [0xe9,_,_,_,_] => some .tail
  | [0xff,0x25,_,_,_,_] => some .tailGot
  | [0x48,0x83,0xec,8,0xe8,_,_,_,_,0x48,0x83,0xc4,8,0xc3] => some .call
  | [0x48,0x83,0xec,8,0xff,0x15,_,_,_,_,0x48,0x83,0xc4,8,0xc3] => some .callGot
  | _ => none

def Form.offset : Form → Nat
  | .tail => 1
  | .tailGot => 2
  | .call => 5
  | .callGot => 6

inductive Edge where
  | localTarget (addr : Nat) (s : Relr.Dynamic.Symbol)
  | external (e : Binding)

def decodeEdge (o : Dso) (code : Fetch) (start : Nat) (kind : Form) : Except String Edge := do
  let field := start+kind.offset
  match kind with
  | .callGot | .tailGot => return .external (← Chain.operand o code field false)
  | .call | .tail =>
    let addr := o.src.bias+(← destination code field)
    match o.symbols.find? (fun s => publicRow s && s.addr == addr) with
    | some s => return .localTarget addr s
    | none => return .external (← Chain.operand o code field true)

variable {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source}

def Reaches (g : Loaded src files) (fromDso : Dso) (f : Frame) : Edge → Prop
  | .localTarget addr s => f.object = fromDso ∧ f.sym = s ∧ s.addr = addr
  | .external e => Bound g fromDso e f

def Step (g : Loaded src files) (a b : Frame) (kind : Form) : Prop :=
  wrapper a.fn.body = some kind ∧ ∃ edge, Reaches g a.object b edge ∧
    ∀ calls, decodeEdge a.object (fetch a.object (g.after a.object calls).mem)
      a.pc kind = .ok edge

private def follow (g : Loaded src files) (o : Dso) (mem : o ∈ g.objects) (edge : Edge) :
    Except String {f : Frame // Present g f ∧ Reaches g o f edge} :=
  match edge with
  | .localTarget addr s => do
    let ⟨f,ready,owner,sym⟩ ← enter g o s mem
    if ok : s.addr = addr then return ⟨f,ready,owner,sym,ok⟩
    throw "wrong local function address"
  | .external e => imported g o mem e

def next (g : Loaded src files) (f : Frame) (loaded : Present g f) (kind : Form)
    (shape : wrapper f.fn.body = some kind) :
    Except String {t : Frame // Present g t ∧ Step g f t kind} := do
  match decoded : decodeEdge f.object (fetch f.object f.object.mem) f.pc kind with
  | .error e => throw e
  | .ok edge =>
    let ⟨t,ok,reaches⟩ ← follow g f.object loaded.inside edge
    return ⟨t,ok,shape,edge,reaches,by
      intro calls
      rw [fetchObjectAfter g loaded.inside]
      exact decoded⟩

end LinkHistoryDynamic.Relay
