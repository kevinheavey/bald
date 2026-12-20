import IndexedList
import DynParity

/-! Whole graph linking. Every demand history produces a group memory
including provider fixups, COPY snapshots, TLS initializers and hooks. -/
namespace Relr.Dynamic.Parity
open Portable Abi Elf Store

def tlsKind (c : Codes) (k : Nat) :=
  k != 0 && [c.moduleId,c.dtpoff,c.tpoff,c.descriptor].contains k

def lookup (cfg : Config) (os : List Image) (ref : Runtime.Entry) :
    Except String (Option Runtime.Entry) := do
  if ref.sym.bindLocal || ref.sym.visibility != 0 then
    need ref.sym.defined "undefined local symbol"
    return some ref
  Runtime.choose cfg.weak (exports os) ref.sym

def plan (x : Runtime.Entry) : Ifunc.Plan :=
  ⟨if x.raw.info % 16 == 10 then .invoke x.sym.addr else .direct x.sym.addr,0⟩

/-- A typed intent retains symbol metadata until physical lowering. -/
inductive Intent where
  | absolute (v : Nat)
  | descriptor (v : Nat)
  | call (plan : Option Ifunc.Plan)
  | copy (ref src : Runtime.Entry)
  | tls (c : Codes) (m : Module) (v : Nat)

def select (cfg : Config) (os : List Image) (mods : Modules)
    (o : Image) (r : Request) : Except String Intent := do
  let some c := codes o.hdr | throw "missing ABI"
  let t := o.hdr.arch
  let u := r.row
  let k := u.raw
  let a := input t o.mem u
  let site := o.src.bias + u.site
  -- ELFv1 emits both a scalar IRELATIVE and JMP_IREL for a descriptor.
  let indirect := k == c.irel || (o.hdr.machine == 21 && !t.wordJump && k == 248)
  need (k != 0 && (if r.plt then k == t.jump || indirect || k == c.descriptor
    else k != t.jump)) "wrong opcode or table"
  if k == t.relative || indirect then
    need (r.index == 0) "relative with symbol"
    if k == t.relative then return .absolute (o.src.bias+a)
    else
      let v := cfg.answer site ((o.src.bias+a) % limit t)
      if !t.wordJump && o.hdr.machine == 21 && k == 247 then return .descriptor v
      else return .absolute v
  else if r.index == 0 then
    need (tlsKind c k) "absent reference"
    let some m := mods.lookup o.node.soname | throw "missing local TLS"
    return .tls c m (if o.hdr.machine == 3 && k == c.descriptor then word t o.mem (u.site+t.width) else a)
  else
    let some ref := entry o r.index | throw "bad symbol index"
    if k == c.copy then
      need (os.head?.map (·.node.soname) == some o.node.soname &&
        ref.raw.info % 16 == 1 && ref.sym.defined && ref.raw.value == u.site &&
        Special.resident o u.site ref.size && u.explicitAddend == 0) "invalid copy reservation"
      let some x ← Runtime.choose cfg.weak (exports os.tail) ref.sym | throw "missing copy source"
      need (x.raw.info % 16 == 1 && x.raw.shndx < 0xff00 && os.tail.any fun d =>
        d.node.soname == x.sym.owner && Special.resident d x.raw.value x.size)
        "invalid copy symbol"
      return .copy ref x
    else
      let winner ← lookup cfg os ref
      if tlsKind c k then
        let some x := winner | throw "missing TLS definition"
        let some m := mods.lookup x.sym.owner | throw "missing PT_TLS"
        need (x.raw.info % 16 == 6 && (k != c.moduleId || u.explicitAddend == 0)) "invalid TLS symbol"
        -- i386 adds the second descriptor word. ARM takes the symbol
        -- value alone for a named descriptor and word zero for a local one.
        let addend :=
          if o.hdr.machine == 3 && k == c.descriptor then word t o.mem (u.site+t.width)
          else if (o.hdr.machine == 3 && k == c.dtpoff) ||
              (o.hdr.machine == 40 && k == c.descriptor) then 0
          else a
        return .tls c m ((x.raw.value+addend) % limit t)
      else
        need (winner.all (fun x => [0,1,2,10].contains (x.raw.info % 16) &&
          (x.raw.info % 16 != 10 || c.irel != 0))) "unsupported provider type"
        let p := (winner.map plan).or (if ref.sym.weak then some ⟨.direct 0,0⟩ else none)
        if k == t.jump then return .call p
        else
          need (k == t.absolute || (k == t.glob && u.explicitAddend == 0)) "unsupported relocation"
          let some defn := p | throw "unresolved data symbol"
          return .absolute (defn.value cfg.answer site + if k == t.absolute then a else 0)

def lower (cfg : Config) (os : List Image) (o : Image) (r : Request)
    (h : List Runtime.Call) : Intent → Except String Runtime.Action
  | .absolute v => .ok (.data (encode o.hdr.arch v))
  | .descriptor v => descriptorAction os v
  | .copy ref src => .ok (.copy src.sym.addr ref.size src.size)
  | .tls c m v => do
    return .data (← tlsValues cfg o.hdr.arch c m r.row.raw v)
  | .call p => jump cfg os o r h p

structure Job where
  source : Request
  intent : Intent
  cell : Runtime.Cell

def build (cfg : Config) (os : List Image) (mods : Modules) (o : Image)
    (h : List Runtime.Call) (r : Request) : Except String Job := do
  let i ← select cfg os mods o r
  let action ← lower cfg os o r h i
  let c := Runtime.Cell.mk (o.src.bias+r.row.site) action
  need (Special.resident o r.row.site (Runtime.reservation c))
    "write outside mapped image"
  return ⟨r,i,c⟩

def batch (cfg : Config) (os : List Image) (mods : Modules) (h : List Runtime.Call)
    (o : Image) : Except String (List Job) := do
  let rs ← inputRows o
  rs.mapM (build cfg os mods o h)

def cells (batches : List (List Job)) := batches.flatten.map Job.cell

def nonalias (cs : List Runtime.Cell) :=
  cs.all fun c => cs.all fun d =>
    c.site == d.site || c.site+Runtime.reservation c ≤ d.site ||
      d.site+Runtime.reservation d ≤ c.site

private def guardOf (p : Prop) [Decidable p] (e : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e

private def witness {α : Type} (x : Except String α) : Except String {y : α // x = .ok y} :=
  match x with
  | .ok y => .ok ⟨y,rfl⟩
  | .error e => .error e

structure Group (cfg : Config) (exe : Source) (libs : List Source) where
  root : Image
  pool : List Image
  names : List NameBytes
  os : List Image
  ts : List (Option (NameBytes × Module))
  source : parseObject exe = .ok root
  files : libs.mapM parseObject = .ok pool
  discovery : discover root.node (pool.map Image.node) = .ok names
  exact : os = ordered (root :: pool) names
  good : validGroup root os names
  modules : os.mapM (moduleOf cfg) = .ok ts
  separated : blockSafe os ts.reduceOption

def load (cfg : Config) (exe : Source) (libs : List Source) :
    Except String (Group cfg exe libs) := do
  need (libs.all (fun s => s.pathName.isNone)) "executable dependency"
  let ⟨r,hr⟩ ← witness (parseObject exe)
  let ⟨pool,hp⟩ ← witness (libs.mapM parseObject)
  let ⟨names,hd⟩ ← witness (discover r.node (pool.map Image.node))
  let os := ordered (r::pool) names
  let ⟨good⟩ ← guardOf (validGroup r os names) "ABI, mapping or version mismatch"
  let ⟨ts,hm⟩ ← witness (os.mapM (moduleOf cfg))
  let ⟨sep⟩ ← guardOf (blockSafe os ts.reduceOption) "aliased TLS blocks"
  return ⟨r,pool,names,os,ts,hr,hp,hd,rfl,good,hm,sep⟩

variable {cfg : Config} {exe : Source} {libs : List Source}

structure Snapshot (g : Group cfg exe libs) (h : List Runtime.Call) where
  start : List (List Job)
  atLoad : g.os.mapM (batch cfg g.os g.ts.reduceOption []) = .ok start
  jobs : List (List Job)
  source : g.os.mapM (batch cfg g.os g.ts.reduceOption h) = .ok jobs
  disjoint : Runtime.valid (cells jobs)
  reserves : nonalias (cells jobs)

/-- A snapshot is accepted only when all demands through the current
history resolve, with one job for every physical record. -/
def snapshot (g : Group cfg exe libs) (h : List Runtime.Call) :
    Except String (Snapshot g h) := do
  let ⟨start,atLoad⟩ ← witness (g.os.mapM (batch cfg g.os g.ts.reduceOption []))
  let ⟨jobs,proof⟩ ← witness (g.os.mapM (batch cfg g.os g.ts.reduceOption h))
  let ⟨valid⟩ ← guardOf (Runtime.valid (cells jobs)) "duplicate writes"
  let ⟨sep⟩ ← guardOf (nonalias (cells jobs)) "overlapping reservations"
  return ⟨start,atLoad,jobs,proof,valid,sep⟩

variable {g : Group cfg exe libs} {h : List Runtime.Call}

/-- The source snapshot does not change with later PLT demands. -/
def Snapshot.provider (s : Snapshot g h) := Runtime.relocated (mapped g.os) (cells s.start)

def Snapshot.mem (s : Snapshot g h) :=
  queue (mapped g.os) ((cells s.jobs).map (Runtime.write s.provider []))

def dispatch (cfg : Config) (o : Image) (h : List Runtime.Call) (e : Runtime.Call)
    (p : Ifunc.Plan) : Nat :=
  p.value ((demand cfg o h e.site).getD e.answer) e.site % limit o.hdr.arch

/-- An actual invocation requires a known site and a resolved import even
in no-cache mode, where the ELF slot is left pointing at the trampoline. -/
def invoke (s : Snapshot g h) (e : Runtime.Call) :
    Except String (Nat × Snapshot g (h ++ [e])) := do
  let candidates := (g.os.zip s.jobs).flatMap fun (o,js) =>
    js.filterMap fun j => match j.intent with
      | .call (some p) =>
        if j.cell.site == e.site then some (dispatch cfg o h e p) else none
      | _ => none
  let [target] := candidates | throw "unknown or unresolved call"
  return (target, ← snapshot g (h ++ [e]))

def template (f : File) (m : Module) :=
  read f m.image m.fileSize ++ List.replicate (m.size-m.fileSize) 0

def installed (s : Snapshot g []) : List Runtime.Cell :=
  g.ts.reduceOption.map fun (_,m) => ⟨m.place.base,.data (template s.mem m)⟩

def tlsMemory (s : Snapshot g []) := Runtime.loaded s.mem (installed s) []

def array (o : Image) (m : File) (key size : Nat) : Except String (List Nat) :=
  let t := o.hdr.arch
  match o.hdr.dir.ts.lookup key, o.hdr.dir.ts.lookup size with
  | none,none => .ok []
  | some p,some n =>
    if n % t.width == 0 && Special.resident o p n then
      .ok ((List.range (n/t.width)).map fun i => word t m (o.src.bias+p+i*t.width))
    else .error "callback range"
  | _,_ => .error "unpaired callback tags"

def hooks (o : Image) (m : File) : Except String Lifecycle.Item := do
  let pre ← array o m 32 33
  let init ← array o m 25 27
  let fini ← array o m 26 28
  let direct := fun tag => (o.hdr.dir.ts.lookup tag).toList.map (o.src.bias + ·)
  return ⟨o.node,⟨pre,direct 12 ++ init,fini.reverse ++ direct 13⟩⟩

def executable (o : Image) (address : Nat) : Bool :=
  let w := o.hdr.arch.width
  let u := uint o.src.bytes o.hdr.arch.be
  let ph := u (24+w) w
  let a := if o.hdr.machine == 40 then address-address%2 else address
  o.hdr.dir.ss.indexed.any fun (i,x) =>
    x.kind == 1 && o.src.bias+x.vaddr ≤ a && a < o.src.bias+x.vaddr+x.memsz &&
      (u (ph + (if w == 4 then i*32+24 else i*56+4)) 4).testBit 0

def callable (s : Snapshot g h) (addr : Nat) :=
  if g.root.hdr.machine == 21 && !g.root.hdr.arch.wordJump then
    (g.os.any fun o => o.src.bias ≤ addr && Special.resident o (addr-o.src.bias) 24) &&
      g.os.any fun o => executable o (word g.root.hdr.arch s.mem addr)
  else g.os.any fun o => executable o addr

def schedule (s : Snapshot g h) : Except String (List Lifecycle.Item) := do
  let items ← g.os.mapM (fun o => hooks o s.mem)
  need (items.all (fun i => i.hooks.pre.isEmpty || i.node.soname == g.root.node.soname))
    "preinitialization outside main image"
  need (items.all fun i => (Lifecycle.events i).all (callable s)) "unmapped callback target"
  let some xs := Lifetime.arrange (g.os.map Image.node) items.length [] items.reverse
    | throw "blocked callback order"
  return xs

structure Ready (cfg : Config) (exe : Source) (libs : List Source) where
  graph : Group cfg exe libs
  initial : Snapshot graph []
  safe : Runtime.valid (installed initial)
  events : Lifecycle.Schedule
  planned : schedule initial = .ok events.items

def prepare (cfg : Config) (exe : Source) (libs : List Source) :
    Except String (Ready cfg exe libs) := do
  let g ← load cfg exe libs
  let s ← snapshot g []
  let ⟨safe⟩ ← guardOf (Runtime.valid (installed s)) "overlapping TLS initializers"
  let ⟨items,planned⟩ ← witness (schedule s)
  return ⟨g,s,safe,⟨items⟩,planned⟩

end Relr.Dynamic.Parity
