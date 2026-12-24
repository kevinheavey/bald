import IndexedList
import DynRoots
import DynScriptPlan

/-! Script provenance, KEEP and DSO/export roots joined to pre-GC election. -/
namespace Relr.Dynamic.Gc.Roots
open Elf Flow.Input

structure Pattern where
  key : NameBytes
  wildcard : Bool

def Pattern.hit (p : Pattern) (name : NameBytes) :=
  if p.wildcard then p.key.isPrefixOf name else name == p.key

inductive Rule where
  | keep (p : Pattern)
  | assign (name : String) (rhs : Script.Tree) (provide : Bool)
  | read (rhs : Script.Tree)

/-- Parse the root-bearing commands in a SECTIONS block. -/
def rules : Nat → List String → Option (List Rule)
  | 0,_ => none
  | _+1,["}"] => some []
  | k+1,";"::ts | k+1,"}"::ts | k+1,_::":"::"{"::ts => rules k ts
  | k+1,"KEEP"::"("::"*"::"("::name::"*"::")"::")"::ts => do
    return .keep ⟨string name,true⟩ :: (← rules k ts)
  | k+1,"KEEP"::"("::"*"::"("::name::")"::")"::ts => do
    return .keep ⟨string name,false⟩ :: (← rules k ts)
  | k+1,"*"::"("::_::"*"::")"::ts | k+1,"*"::"("::_::")"::ts => rules k ts
  | k+1,"PROVIDE"::"("::name::"="::ts => do
    let part ← Script.argument ts
    return .assign name (← Script.expression part.left) true :: (← rules k part.right)
  | k+1,name::"="::ts => do
    let part ← Script.splitOn ts ";"
    return .assign name (← Script.expression part.left) false :: (← rules k part.right)
  | k+1,cmd::"("::ts => do
    let part ← Script.argument ts
    let tail ← rules k part.right
    if cmd == "FILL" then return tail
    guard (Script.storeWidth cmd).isSome
    return .read (← Script.expression part.left) :: tail
  | _,_ => none

def parse (src : String) : Option (List Rule) := do
  if src.isEmpty then return []
  let "SECTIONS"::"{"::ts ← Script.tokens src | none
  rules (ts.length+1) ts

def refs : Script.Tree → List String
  | .atom n => if (Script.literal true n).isSome || n == "." || n == "SIZEOF_HEADERS" then [] else [n]
  | .call fn a =>
    if ["DEFINED","CONSTANT","ADDR","LOADADDR","SIZEOF","ALIGNOF","ORIGIN","LENGTH"].contains fn
    then [] else refs a
  | .unary _ a => refs a
  | .infixOp _ a b | .pair _ a b => refs a ++ refs b
  | .branch c a b => refs c ++ refs a ++ refs b

def survivors (os : List UnitFile) (lld : Bool) :=
  let bad := prior os lld
  (defs os).filter fun d => !bad.contains d.target

def active (os : List UnitFile) (ds : List Def) (r : Rule) :=
  match r with
  | .assign n _ true =>
    (lookup ds (string n)).isNone &&
      os.any fun o => o.symbols.any fun s => s.bind == 1 && s.shndx == 0 && s.name == string n
  | _ => true

def values (os : List UnitFile) (ds : List Def) (rs : List Rule) :=
  (rs.filter (active os ds)).flatMap fun r =>
    match r with
    | .assign _ rhs _ | .read rhs => (refs rhs).map string
    | .keep _ => []

theorem provide (os : List UnitFile) (ds : List Def) (n : String) (rhs : Script.Tree) :
    active os ds (.assign n rhs true) ↔
      lookup ds (string n) = none ∧
      ∃ o ∈ os, ∃ s ∈ o.symbols, s.bind = 1 ∧ s.shndx = 0 ∧ s.name = string n := by
  simp [active,and_assoc]

def ascii (bs : NameBytes) := String.ofList (bs.map Char.ofNat)

def inputValue (os : List UnitFile) (d : Def) : Option (String × Nat × Option String) := do
  let o ← os.find? fun o => node o.id d.sym.shndx == d.target
  let (i,_) ← o.symbols.indexed.find? fun x => x.2 == d.sym
  let table ← o.headers.find? fun s => s.kind == 2
  let name := ascii d.sym.name
  return (name,number o.b (table.off+i*24+8) 8,some name)

/-- AliasEnv has no output section and uses input st_value. -/
def alias (env : Script.Env) (ds : List Def) (n : String) (t : Script.Tree) : Option Def := do
  let (_,some owner) ← Script.resolve env t | none
  let d ← lookup ds (string owner)
  return ⟨{d.sym with name := string n},d.target⟩

theorem aliasEdge {env : Script.Env} {ds : List Def} {n : String} {t : Script.Tree} {d : Def}
    (ok : alias env ds n t = some d) : d.sym.name = string n ∧
    ∃ v owner orig, Script.resolve env t = some (v,some owner) ∧
      lookup ds (string owner) = some orig ∧ orig.target = d.target := by
  simp only [alias,Script.bind_ok] at ok
  obtain ⟨⟨v,k⟩,eq,hit⟩ := ok
  cases k with
  | none => contradiction
  | some name =>
    obtain ⟨orig,found,h⟩ := Script.bind_ok.mp hit
    cases h
    exact ⟨rfl,v,name,orig,eq,found,rfl⟩

def aliases (os : List UnitFile) (ds : List Def) (rs : List Rule) :=
  let env : Script.Env := {lld := false, symbols := ds.filterMap (inputValue os)}
  (rs.filter (active os ds)).filterMap fun r =>
    match r with
    | .assign n t _ => alias env ds n t
    | _ => none

def dsoNames (b : ByteArray) : Except String (List NameBytes) := do
  let ss ← sections b false
  let sym ← find ss ".dynsym" 11
  let strs ← find ss ".dynstr" 3
  need (number b 16 2 == 3 && sym.stride == 24 && sym.size%24 == 0 && sym.link == strs.idx)
    "invalid DSO"
  let rows ← (List.range (sym.size/24)).mapM (symAt b sym strs)
  return (rows.filter (fun s => s.bind != 0 && [0,3].contains s.visibility)).map Sym.name

structure Config where
  policy : Policy
  script : List Rule := []
  cliAliases : List NameBytes := []
  dsos : List NameBytes := []
  exports : List Pattern := []
  «public» : Option (List Pattern) := none
  executable : Bool := true
  interpreter : Bool := true
  hasDso : Bool := false

def listed (cfg : Config) (n : NameBytes) :=
  cfg.dsos.contains n ||
  ((cfg.policy.lld || cfg.hasDso || !cfg.executable || !cfg.interpreter) &&
    cfg.exports.any (·.hit n))

def allowed (cfg : Config) (n : NameBytes) :=
  if cfg.policy.exports then cfg.public.all fun ps => ps.any (·.hit n)
  else listed cfg n

def exported (cfg : Config) (ds : List Def) :=
  ds.filterMap fun d =>
    if allowed cfg d.sym.name && [0,3].contains d.sym.visibility &&
      lookup ds d.sym.name == some d then some d.target else none

theorem export_iff (cfg : Config) (ds : List Def) (x : Nat) :
    x ∈ exported cfg ds ↔ ∃ d ∈ ds, allowed cfg d.sym.name ∧
      (d.sym.visibility = 0 ∨ d.sym.visibility = 3) ∧ lookup ds d.sym.name = some d ∧
      d.target = x := by
  simp [exported,and_assoc]

def keep (rs : List Rule) (name : NameBytes) :=
  rs.any fun r => match r with
    | .keep pat => pat.hit name
    | _ => false

def graph (os : List UnitFile) (cfg : Config) : Graph :=
  let p := cfg.policy
  let ds := survivors os p.lld
  let targets := if p.lld then ds else aliases os ds cfg.script ++ ds
  let extra := if p.lld then values os ds cfg.script ++ cfg.cliAliases else []
  let mask := prior os p.lld
  let pins := entries os fun o s =>
    (pin p.lld o s || keep cfg.script s.name) && !mask.contains (node o.id s.idx)
  ⟨pins ++ requested targets {p with named := p.named ++ extra} ++ exported cfg ds,
    os.flatMap fun o => (o.headers.flatMap (relocations targets o)) ++ (o.headers.flatMap (ring o)) ++
      links o ++ (o.headers.flatMap (frameEdges ds o)) ++ (o.headers.flatMap (markerEdges os p o))⟩

theorem kept {os : List UnitFile} {cfg : Config} {o : UnitFile} {s : Section}
    (ho : o ∈ os) (hs : s ∈ o.headers) (hk : keep cfg.script s.name)
    (survives : node o.id s.idx ∉ prior os cfg.policy.lld) :
    Reach (graph os cfg) (node o.id s.idx) := by
  apply Reach.root
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨o,ho,List.mem_filterMap.mpr ⟨s,hs,by simp [hk,survives]⟩⟩

theorem scriptRoot {os : List UnitFile} {cfg : Config} {d : Def} {n : NameBytes}
    (lld : cfg.policy.lld) (ref : n ∈ values os (survivors os true) cfg.script)
    (found : lookup (survivors os true) n = some d) : Reach (graph os cfg) d.target := by
  apply Reach.root
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  refine ⟨n,?_,?_⟩
  · simp [lld,ref]
  · simp [lld,found]

/-- Kept ordinary metadata is processed repeatedly. Model this by extra
edges, then expose the destinations of fired edges as observed roots. -/
def fired (g : Graph) (es : List (Nat × Nat)) :=
  let live := mark ⟨g.roots,g.edges ++ es⟩
  es.filterMap fun (x,y) => if live.contains x then some y else none

def promote (g : Graph) (es : List (Nat × Nat)) : Graph :=
  ⟨g.roots ++ fired g es,g.edges⟩

theorem projected (g : Graph) (es : List (Nat × Nat)) (x : Nat) :
    Reach (promote g es) x ↔ Reach ⟨g.roots,g.edges ++ es⟩ x := by
  constructor
  · intro h
    induction h with
    | root h =>
      rcases List.mem_append.mp h with root | extra
      · exact Reach.root root
      · obtain ⟨⟨a,b⟩,hab,h⟩ := List.mem_filterMap.mp extra
        simp [(fixed _).2] at h
        exact h.2 ▸ Reach.edge h.1 (List.mem_append_right _ hab)
    | edge _ e ih => exact Reach.edge ih (List.mem_append_left _ e)
  · intro h
    induction h with
    | root h => exact Reach.root (List.mem_append_left _ h)
    | @edge a b h e ih =>
      rcases List.mem_append.mp e with edge | edge
      · exact Reach.edge ih edge
      · apply Reach.root
        apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨(a,b),edge,by simp [(fixed _).2,h]⟩

def debugName (n : NameBytes) :=
  n == string ".gdb_index" ||
    [".debug",".zdebug",".line",".stab",".gnu.linkonce.wi.",".gnu.debuglto_.debug_"].any
      (fun k => (string k).isPrefixOf n)

def metadata (o : UnitFile) (s : Section) :=
  !allocated o s && !s.name.isEmpty && [1,8].contains s.kind

def metaEdges (os : List UnitFile) (ds : List Def) (bad : List Nat) (dbg : Bool) :=
  os.flatMap fun o => o.headers.flatMap fun r =>
    if r.kind != 4 then [] else
    match o.headers[r.info]? with
    | none => []
    | some s =>
      let x := node o.id s.idx
      if !metadata o s || bad.contains x || (!dbg && (debugName s.name ||
          s.name == string ".eh_frame" || s.name == string ".gcc_except_table")) then []
      else (List.range (r.size/24)).filterMap fun i => do
        let y ← resolve ds o (relAt o.b r i).sym
        guard (!bad.contains y)
        return (x,y)

def pending (bad live : List Nat) (o : UnitFile) (s : Section) :=
  metadata o s && !(flags o s).testBit 9 && !live.contains (node o.id s.idx) &&
    !(o.headers.any fun a =>
      let y := node o.id a.idx
      allocated o a && a.kind != 7 && (live.contains y || !eligible o a) && !bad.contains y)

/-- What GNU ld drops with `lost`: ordinary metadata that is not kept and
refers to dropped metadata, directly or through other metadata. `es` holds
the references of ordinary metadata that was not lost before the GC. -/
def chained (es : List (Nat × Nat)) (live alloc lost : List Nat) : List Nat :=
  mark ⟨lost,es.filterMap fun (x,y) =>
    if live.contains x || alloc.contains y then none else some (y,x)⟩

theorem chained_root {es : List (Nat × Nat)} {live alloc lost : List Nat} {x : Nat}
    (h : x ∈ lost) : x ∈ chained es live alloc lost :=
  ((fixed _).2 x).mpr (.root h)

/-- Unkept metadata does not outlive metadata that it refers to. -/
theorem chained_step {es : List (Nat × Nat)} {live alloc lost : List Nat} {x y : Nat}
    (e : (x,y) ∈ es) (unkept : x ∉ live) (plain : y ∉ alloc)
    (gone : y ∈ chained es live alloc lost) : x ∈ chained es live alloc lost := by
  refine ((fixed _).2 x).mpr (.edge (((fixed _).2 y).mp gone) ?_)
  exact List.mem_filterMap.mpr ⟨(x,y),e,by simp [unkept,plain]⟩

/-- Nothing kept is dropped by its references alone. -/
theorem chained_kept {es : List (Nat × Nat)} {live alloc lost : List Nat} {x : Nat}
    (h : x ∈ chained es live alloc lost) (kept : x ∈ live) : x ∈ lost := by
  have h := ((fixed _).2 x).mp h
  cases h with
  | root h => exact h
  | edge _ e =>
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp e
    simp only [Option.ite_none_left_eq_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨no,rfl,rfl⟩ := h
    simp [kept] at no

structure Derived where
  graph : Graph
  losses : List Nat

def derive (os : List UnitFile) (cfg : Config) : Derived :=
  let g := graph os cfg
  let bad := prior os cfg.policy.lld
  if cfg.policy.lld || (entries os metadata).isEmpty then ⟨g,bad⟩ else
  let ds := survivors os false
  let es := metaEdges os ds bad false
  let kept := promote g es
  let live := mark kept
  let alloc := entries os allocated
  let dropOrdinary := es.filterMap fun (x,y) =>
    if !live.contains x && alloc.contains y && !live.contains y then some x else none
  let special := pending bad live
  let lost := bad ++ dropOrdinary ++ entries os fun o s => special o s && !debugName s.name
  let waiting := entries os fun o s => special o s && debugName s.name && !bad.contains (node o.id s.idx)
  if waiting.isEmpty then ⟨kept,chained es live alloc lost⟩ else
  let starts := entries os fun o s =>
    let id := node o.id s.idx
    metadata o s && debugName s.name && !waiting.contains id && !lost.contains id &&
      (live.contains id || !eligible o s)
  let deps := (metaEdges os ds lost true).filter (fun e => !alloc.contains e.2)
  let reached := mark ⟨starts,deps⟩
  let discovered := reached.filter (!starts.contains ·)
  ⟨⟨kept.roots ++ discovered,kept.edges⟩,
    chained es live alloc (lost ++ waiting.filter (!reached.contains ·))⟩

theorem debugLoss (starts waiting : List Nat) (es : List (Nat × Nat)) (x : Nat) :
    x ∈ waiting.filter (!(mark ⟨starts,es⟩).contains ·) ↔
      x ∈ waiting ∧ ¬ Reach ⟨starts,es⟩ x := by simp [(fixed _).2]

def allNames (os : List UnitFile) :=
  let ids := entries os fun o s => eligible o s || metadata o s
  (defs os).filterMap fun d => if ids.contains d.target then some d.sym.name else none

def dead (os : List UnitFile) (p : Config) : Graph :=
  let live := mark (derive os p).graph
  ⟨(derive os p).losses ++ (entries os eligible).filter (fun x => !live.contains x),os.flatMap links⟩

def expected (ds : List Def) (gone : List Nat) (n : NameBytes) :=
  (lookup ds n).any fun d => !gone.contains d.target

def conforms (os : List UnitFile) (p : Config) (before : List Nat)
    (s : Snapshot) (out : UnitFile) :=
  let run := derive os p
  let g := run.graph
  let ds := survivors os p.policy.lld
  let gone := mark (dead os p)
  accept s && same (prior os p.policy.lld) before && same s.prior run.losses &&
    same s.nodes (entries os fun _ _ => true) &&
    same s.eligible (entries os eligible) && same s.links (os.flatMap links) &&
    same (s.early.roots ++ s.late.roots) g.roots &&
    same (s.early.edges ++ s.late.edges) g.edges && same s.late.edges g.edges &&
    justified g s.transitions.reverse && same s.live (mark g) &&
    same s.discarded (mark (dead os p)) &&
    (allNames os).all (fun n => inFile out n == expected ds gone n)

theorem verified {os : List UnitFile} {p : Config} {before : List Nat}
    {s : Snapshot} {out : UnitFile} (ok : conforms os p before s out) :
    Exact s ∧ (∀ x, x ∈ before ↔ x ∈ prior os p.policy.lld) ∧
    (∀ x, x ∈ s.prior ↔ x ∈ (derive os p).losses) ∧ History (derive os p).graph s.transitions.reverse ∧
    (∀ x, x ∈ s.live ↔ Reach (derive os p).graph x) ∧
    (∀ x, x ∈ s.discarded ↔ Reach (dead os p) x) ∧
    (∀ n ∈ allNames os, inFile out n ↔
      ∃ d, lookup (survivors os p.policy.lld) n = some d ∧ ¬ Reach (dead os p) d.target) := by
  simp only [conforms,Bool.and_eq_true,same_iff,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base,b⟩,c⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,steps⟩,l⟩,d⟩,pub⟩ := ok
  refine ⟨certificate base,fun x => (b x).symm,c,
    causal steps,fun x => (l x).trans ((fixed _).2 _),fun x => (d x).trans ((fixed _).2 _),?_⟩
  intro n hn
  rw [eq_of_beq (pub n hn)]
  unfold expected
  cases lookup (survivors os p.policy.lld) n <;> simp [(fixed _).2]

theorem noResurrection {os : List UnitFile} {p : Config} {before : List Nat}
    {s : Snapshot} {out : UnitFile} (ok : conforms os p before s out) {x : Nat}
    (loss : x ∈ prior os p.policy.lld) : x ∈ s.discarded := by
  have keeps : x ∈ (derive os p).losses := by
    unfold derive
    split
    · exact loss
    dsimp only
    split <;> exact chained_root (by simp [loss])
  exact ((verified ok).2.2.2.2.2.1 x).mpr (.root (List.mem_append_left _ keeps))

end Relr.Dynamic.Gc.Roots
