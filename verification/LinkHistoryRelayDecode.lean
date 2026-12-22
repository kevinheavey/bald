import LinkHistoryRelayTarget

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

private def glob (o : Dso) (site : Nat) : Except String Edge := do
  let some s := globAt o site | throw "missing nested GLOB_DAT"
  return .external ⟨site,s,false⟩

/-- A PLT stub can end at a shared GLOB_DAT or at a JUMP_SLOT.
In the latter case check the cold resolver and relocation index too. -/
private def plt (o : Dso) (code : Fetch) (pc : Nat) : Except String Edge := do
  need ((← code pc 2) == [255,37]) "missing nested indirect stub"
  let site ← destination code (pc+2)
  if let some s := globAt o site then return .external ⟨site,s,false⟩
  let some (q,rest) := indirect pc (← code pc 16) | throw "invalid nested PLT jump"
  let some (i,back) := pushed (pc+6) rest | throw "invalid nested PLT continuation"
  let some got := o.dir.ts.lookup 3 | throw "missing nested PLTGOT"
  let some (slot,s) := (jumps o)[i]? | throw "bad nested PLT index"
  let resolver ← code back 12
  need (slot == site && q == site && peek 8 o.mem site == pc+6 &&
    header back resolver == some (got+8,got+16)) "nested PLT resolver path differs"
  return .external ⟨site,s,true⟩

def decodeEdge (o : Dso) (code : Fetch) (start : Nat) (kind : Form) : Except String Edge := do
  let p ← destination code (start+kind.offset)
  match kind with
  | .callGot | .tailGot => glob o p
  | .call | .tail =>
    let addr := o.src.bias+p
    match o.symbols.find? (fun s => publicRow s && s.addr == addr) with
    | some s => return .localTarget addr s
    | none => plt o code p

variable {j : Job} {b : ByteArray}

def Reaches (g : Group j b) (fromDso : Dso) (f : Frame) : Edge → Prop
  | .localTarget addr s => f.object = fromDso ∧ f.sym = s ∧ s.addr = addr
  | .external e => Bound g fromDso e f

def Step (g : Group j b) (a b : Frame) (kind : Form) : Prop :=
  wrapper a.fn.body = some kind ∧ ∃ edge, Reaches g a.object b edge ∧
    ∀ calls, decodeEdge a.object (fetch a.object (g.after a.object calls).mem)
      a.pc kind = .ok edge

private def follow (g : Group j b) (o : Dso) (mem : o ∈ g.objects) (edge : Edge) :
    Except String {f : Frame // Loaded g f ∧ Reaches g o f edge} :=
  match edge with
  | .localTarget addr s => do
    let ⟨f,ready,owner,sym⟩ ← enter g o s mem
    if ok : s.addr = addr then return ⟨f,ready,owner,sym,ok⟩
    throw "wrong local function address"
  | .external e => imported g o mem e

def next (g : Group j b) (f : Frame) (loaded : Loaded g f) (kind : Form)
    (shape : wrapper f.fn.body = some kind) :
    Except String {t : Frame // Loaded g t ∧ Step g f t kind} := do
  match decoded : decodeEdge f.object (fetch f.object f.object.mem) f.pc kind with
  | .error e => throw e
  | .ok edge =>
    let ⟨t,ok,reaches⟩ ← follow g f.object loaded.inside edge
    return ⟨t,ok,shape,edge,reaches,by
      intro calls
      rw [fetchObjectAfter g loaded.inside]
      exact decoded⟩

end LinkHistoryDynamic.Relay
