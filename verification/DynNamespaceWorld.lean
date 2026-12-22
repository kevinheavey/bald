import DynNamespaceTransitions

/-! Multiple loader namespaces. The same inventory is decoded at
different biases in each space. A retired slot keeps its generation
counter, so reusing the namespace number cannot revive old requests. -/
namespace Relr.Dynamic.Namespace.World

structure Inventory where
  files : List Source
  config : Settings

/-- One four-GiB interval per file, with an unused interval at the
beginning of each namespace. No placement uses a native ASLR address. -/
def width (inv : Inventory) := (inv.files.length+1)*2^32

def positioned (inv : Inventory) (id : Nat) :=
  inv.files.indexed.map fun (i,s) => {s with bias := id*width inv+(i+1)*2^32}

def Fits (inv : Inventory) (id : Nat) (c : Catalog) :=
  (id+1)*width inv ≤ 2^64 ∧ ∀ o ∈ c.files, id*width inv ≤ o.src.bias ∧
    o.src.bias+2^32 ≤ (id+1)*width inv ∧
    ∀ p ∈ o.dir.ss, p.kind = 1 → p.vaddr+p.memsz ≤ 2^32

instance (inv id c) : Decidable (Fits inv id c) := by unfold Fits; infer_instance

structure Space (inv : Inventory) (id : Nat) where
  files : Catalog
  sources : files.files.map Dso.src = positioned inv id
  settings : files.config = inv.config
  number : files.id = id
  separate : Fits inv id files
  state : State files
  valid : Valid state

def prepare (inv : Inventory) (id : Nat) : Except String (Space inv id) := do
  let ⟨c,read,cfg,num⟩ ← catalog (positioned inv id) inv.config id
  if h : Fits inv id c then return ⟨c,read,cfg,num,h,{},empty c⟩
  throw "image exceeds model address interval"

abbrev Table (inv : Inventory) := (id : Nat) → Option (Space inv id)

variable {inv : Inventory} {id : Nat}

def put (w : Table inv) (s : Space inv id) : Table inv :=
  fun n => if eq : id = n then some (eq ▸ s) else w n

def initial (inv : Inventory) : Except String (Table inv) := do
  return put (fun _ => none) (← prepare inv 0)

def active (w : Table inv) (id : Nat) :=
  (w id).any fun s => !s.state.frames.isEmpty

def limit : Nat := 16

def occupied (w : Table inv) := (List.range limit).filter (active w)

def available (w : Table inv) :=
  (List.range limit).find? fun n => n != 0 && !active w n

inductive Command where
  | create (key : NameBytes) (flags : Flags)
  | apply (id : Nat) (op : Op)

inductive Route where
  | denied (reason : String)
  | localOp (id : Nat) (op : Op)

/-- glibc accepts RTLD_GLOBAL only in the initial namespace. Explicit
dlmopen requests can extend an existing, nonempty namespace. -/
def route (w : Table inv) : Command → Route
  | .create k flags =>
    if flags.publish then .denied "RTLD_GLOBAL outside base namespace"
    else match available w with
      | none => .denied "no free loader namespace"
      | some id => .localOp id (.load k flags)
  | .apply 0 op => .localOp 0 op
  | .apply (n+1) op =>
    if !active w (n+1) then .denied "unknown loader namespace"
    else match op with
    | .startup .. => .denied "startup outside base namespace"
    | .load _ flags => if flags.publish then .denied "RTLD_GLOBAL outside base namespace"
                         else .localOp (n+1) op
    | _ => .localOp (n+1) op

def current (w : Table inv) (n : Nat) : Except String (Space inv n) :=
  match w n with
  | some s => .ok s
  | none => prepare inv n

inductive Reply (inv : Inventory) where
  | denied (reason : String)
  | localResult (id : Nat) (e : Event) (s : Space inv id)

def Space.step (s : Space inv id) (op : Op) : Except String (Event × Space inv id) :=
  match h : Namespace.step s.state op with
  | .error e => .error e
  | .ok (e,t) => .ok (e,{s with state := t,valid := (validated h).2})

def finish (w : Table inv) (e : Event) (s : Space inv id) :=
  match e with
  | .failed _ => w
  | _ => put w s

def dispatch (w : Table inv) : Route → Except String (Reply inv × Table inv)
  | .denied reason => .ok (.denied reason,w)
  | .localOp n op => do
    let s ← current w n
    let (e,t) ← s.step op
    return (.localResult n e t,finish w e t)

def step (w : Table inv) (cmd : Command) := dispatch w (route w cmd)

abbrev Log (inv : Inventory) := List (Reply inv × Table inv)

def run (w : Table inv) : List Command → Except String (Log inv)
  | [] => .ok []
  | cmd::cmds => do
    let x ← step w cmd
    return x::(← run x.2 cmds)

end Relr.Dynamic.Namespace.World
