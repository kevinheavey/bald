import MachoLinkImageBytes

/-! The export trie. `search` looks up one name as dyld does, and `all`
lists every export. `MachoLinkImageTrieProofs` proves that they agree. -/
namespace MachoLink.Image
open CoreLink

/-- An export without its name. -/
structure Terminal where
  target : ExportTarget
  weak : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A node's own export, and its edges with the positions they lead to. -/
structure Node where
  terminal : Option Terminal
  edges : List (List UInt8 × Nat)
  deriving DecidableEq, Repr, Inhabited

private def terminal (b : ByteArray) (base stop p : Nat) : Result (Terminal × Bool × Nat) := do
  let (flags,p) ← uleb b stop p
  let weak := bit flags 2
  require (flags < 32) s!"unknown export flags {flags}"
  if bit flags 3 then
    -- Apple's linker also says that it is a thread-local.
    require (flags%4 ≤ 1 ∧ !bit flags 4) s!"a re-export with flags {flags}"
    let (library,p) ← uleb b stop p
    require (library ≠ 0) "a re-export from no library"
    let (name,p) ← string b stop p
    -- An empty name stands for the export's own.
    return (⟨.reexport (library-1) (letters name),weak⟩,name.isEmpty,p)
  let (value,p) ← uleb b stop p
  if bit flags 4 then
    require (flags%4 = 0) s!"a resolver with flags {flags}"
    let (function,p) ← uleb b stop p
    return (⟨.resolver (base+value) (base+function),weak⟩,false,p)
  match flags%4 with
  | 0 => return (⟨.regular (base+value),weak⟩,false,p)
  | 1 => return (⟨.threadLocal (base+value),weak⟩,false,p)
  | 2 => return (⟨.absolute value,weak⟩,false,p)
  | n => throw s!"unknown export kind {n}"

private def edges (b : ByteArray) (start stop : Nat) : Nat → Nat → Result (List (List UInt8 × Nat))
  | 0, _ => .ok []
  | n+1, p => do
    let (label,p) ← string b stop p
    let (offset,p) ← uleb b stop p
    return (label,start+offset) :: (← edges b start stop n p)

/-- No two edges start with the same byte, and none is empty. So a name
can follow at most one of them. -/
def Node.clear (n : Node) : Prop :=
  (∀ e ∈ n.edges, e.1 ≠ []) ∧ (n.edges.map (·.1.head?)).Nodup

instance (n : Node) : Decidable n.clear := inferInstanceAs (Decidable (_ ∧ _))

private def rawNode (b : ByteArray) (base start stop : Nat) (path : List UInt8) (p : Nat) : Result Node := do
  let (size,p) ← uleb b stop p
  let own ← if size = 0 then pure none else do
    let (t,same,q) ← terminal b base stop p
    require (q = p+size) s!"the export at {p} has size {q-p} and not {size}"
    match same, t.target with
    | true, .reexport library _ => pure (some { t with target := .reexport library (letters path) })
    | _, _ => pure (some t)
  let count ← byte b stop (p+size)
  return ⟨own,← edges b start stop count (p+size+1)⟩

/-- The node at `p` of the trie from `start` to `stop`, reached by `path`. -/
def node (b : ByteArray) (base start stop : Nat) (path : List UInt8) (p : Nat) : Result Node :=
  match rawNode b base start stop path p with
  | .error e => .error e
  | .ok n => if n.clear then .ok n else .error s!"two edges from {p} share a letter, or one is empty"

/-- What dyld finds for the name `path ++ rest` from the node at `p`. It
takes the first edge that the rest of the name starts with. -/
def search (read : List UInt8 → Nat → Result Node) : Nat → List UInt8 → List UInt8 → Nat → Option Terminal
  | 0, _, _, _ => none
  | fuel+1, path, rest, p =>
    match read path p with
    | .error _ => none
    | .ok n =>
      if rest.isEmpty then n.terminal else
        match n.edges.find? fun e => e.1.isPrefixOf rest with
        | none => none
        | some e => search read fuel (path ++ e.1) (rest.drop e.1.length) e.2

def keep (path : List UInt8) (t : Option Terminal) (out : List (List UInt8 × Terminal)) : List (List UInt8 × Terminal) :=
  match t with
  | some t => (path,t) :: out
  | none => out

/-- Every export below the nodes still to visit. Each node takes two bytes
or more, so `fuel` is enough unless nodes are shared or form a cycle. -/
def collect (read : List UInt8 → Nat → Result Node) :
    Nat → List (List UInt8 × Nat) → List (List UInt8 × Terminal) → Result (List (List UInt8 × Terminal))
  | _, [], out => .ok out.reverse
  | 0, _ :: _, _ => .error "the export trie does not end"
  | fuel+1, (path,p) :: rest, out => do
    let n ← read path p
    collect read fuel (n.edges.map (fun e => (path ++ e.1,e.2)) ++ rest) (keep path n.terminal out)

/-- dyld's lookup of a name in a table of exports. -/
def lookup (b : ByteArray) (base : Nat) (t : Table) (name : List UInt8) : Option Terminal :=
  search (node b base t.offset (t.offset+t.size)) (name.length+1) [] name t.offset

def exports (b : ByteArray) (base : Nat) (t : Table) : Result (List (List UInt8 × Terminal)) := do
  require (t.offset+t.size ≤ b.size) "truncated export trie"
  collect (node b base t.offset (t.offset+t.size)) t.size [([],t.offset)] []

end MachoLink.Image
