import IndexedList
import DynRegionPhdr
import DynScriptParse
import DynFlowInput

/-! One script and one ET_REL input determine the program table, VMA,
LMA and file placement. No output bytes are used in planning. -/
namespace Relr.Dynamic.Region
open Elf Flow.Input
open Script (Words)
set_option maxRecDepth 3000

structure Memory where
  name : String
  attrs : String
  bank : Bank
  cur : Nat

def number64 (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n ≤ high)
  return n

def memories : Nat → Words → Option (List Memory × Words)
  | _,"}"::ts => some ([],ts)
  | k+1, name::"("::attrs::")"::":"::"ORIGIN"::"="::a::","::"LENGTH"::"="::b::ts => do
    let start ← number64 a
    let len ← number64 b
    let (ms,rest) ← memories k ts
    guard (!(ms.any (·.name == name)))
    return (⟨name,attrs,⟨start,len⟩,start⟩::ms,rest)
  | _,_ => none

def flag (key : String) (ts : Words) : Bool × Words :=
  if ts.head? == some key then (true,ts.tail) else (false,ts)

def param (key : String) (ts : Words) : Option Nat × Words :=
  match ts with
  | x::"("::s::")"::rest => if x == key && s.toNat?.isSome then (s.toNat?,rest) else (none,ts)
  | _ => (none,ts)

def declarations : Nat → Words → Option (List Decl × Words)
  | _,"}"::ts => some ([],ts)
  | k+1, name::ty::ts => do
    let kind ← if ty == "PT_LOAD" then some 1 else if ty == "PT_PHDR" then some 6 else number64 ty
    let (file,ts) := flag "FILEHDR" ts
    let (table,ts) := flag "PHDRS" ts
    let (addr,ts) := param "AT" ts
    let (flags,ts) := param "FLAGS" ts
    let ";"::ts := ts | none
    let (ds,rest) ← declarations k ts
    guard (kind < 2^32 && (flags.isSome || kind == 6))
    return (⟨name,kind,(flags.getD 4) % (2^32),file,table,addr⟩::ds,rest)
  | _,_ => none

def tags : Words → Words × Words
  | ":"::tag::ts =>
    let (ns,rest) := tags ts
    (tag::ns,rest)
  | ts => ([],ts)

def overlayNames : Words → Option (Words × Words)
  | "}"::ts => some ([],ts)
  | name::"{"::"*"::"("::n::")"::"}"::ts => do
    guard (name == n)
    let (ns,rest) ← overlayNames ts
    return (name::ns,rest)
  | _ => none

structure Group where
  names : Words
  multi : Bool
  vma : Option Nat
  lma : Option Nat
  noload : Bool
  bank : Option String
  load : Option String
  ph : Words

def suffixBank (ts : Words) : Option String × Words :=
  match ts with
  | ">"::n::rest => (some n,rest)
  | _ => (none,ts)

def group : Words → Option (Group × Words)
  | name::ts => do
    let (v,ts) := if ts.head?.bind String.toNat? |>.isSome then
      (ts.head?.bind String.toNat?,ts.tail) else (none,ts)
    let (no,ts) := match ts with
      | "("::"NOLOAD"::")"::rest => (true,rest)
      | _ => (false,ts)
    let ":"::ts := ts | none
    let (p,ts) := param "AT" ts
    let multi := name == "OVERLAY"
    let (ns,ts) ← if multi then do
        let "{"::rest := ts | none
        overlayNames rest
      else do
        let "{"::"*"::"("::n::")"::"}"::rest := ts | none
        guard (n == name)
        pure ([n],rest)
    let (mem,ts) := suffixBank ts
    let (load,ts) := if ts.head? == some "AT" then suffixBank ts.tail else (none,ts)
    let (ph,ts) := tags ts
    guard (!ns.isEmpty && !(p.isSome && load.isSome))
    return (⟨ns,multi,v,p,no,mem,load,ph⟩,ts)
  | _ => none

def groups : Nat → Words → Option (List Group)
  | _, ["}"] => some []
  | _, ["/","DISCARD","/",":","{","*","(",".bss",")","*","(",".data",")","}","}"] => some []
  | k+1,ts => do
    let (g,rest) ← group ts
    return g::(← groups k rest)
  | _,_ => none

structure Input where
  banks : List Memory
  ph : List Decl
  outputs : List Group

def parse (ts : Words) : Option Input := do
  let "MEMORY"::"{"::ts := ts | none
  let (ms,"PHDRS"::"{"::ts) ← memories ts.length ts | none
  let (ds,"SECTIONS"::"{"::ts) ← declarations ts.length ts | none
  return ⟨ms,ds,← groups ts.length ts⟩

structure Piece where
  name : String
  n : Nat
  align : Nat
  attr : Attr

def piece (b : ByteArray) (ss : List Section) (name : String) : Option Piece := do
  let s ← ss.find? (·.name == string name)
  let off := number b 40 8 + s.idx*64
  let a := number b (off+48) 8
  let f := number b (off+8) 8
  guard (Place.valid a && s.size > 0 && (s.kind == 1 || s.kind == 8) && f.testBit 1)
  return ⟨name,s.size,a,⟨f.testBit 0,true,f.testBit 2,s.kind == 1⟩⟩

structure Running where
  ms : List Memory
  f : Nat
  os : List Output

def assign (ms : List Memory) (name : String) (cur : Nat) :=
  ms.map fun m => if m.name == name then {m with cur := cur} else m

def step (lld : Bool) (b : ByteArray) (ss : List Section) (ds : List Decl)
    (state : Running) (g : Group) : Option Running := do
  let ps ← g.names.mapM (piece b ss)
  let some first := ps.head? | none
  let mem ← state.ms.find? fun m => match g.bank with
    | some n => m.name == n
    | none => accepts first.attr lld m.attrs == some true
  let sizes := ps.map Piece.n
  let a := first.align
  let v ← match g.vma with
    | some n => some n
    | none => allocate mem.bank mem.cur a (peak sizes)
  let f := Place.Mir.skew state.f v 4096
  let spend := if g.multi then visits v lld sizes else [⟨v,first.n,true,false,lld⟩]
  let z ← finish false (walk mem.bank mem.cur false spend)
  guard (endV v sizes ≤ high && known ds g.ph)
  let ms := assign state.ms mem.name z
  let (p,ms) ← match g.load with
    | none => some (g.lma.getD v,ms)
    | some reg => do
      let m ← state.ms.find? (·.name == reg)
      guard (!g.multi && m.name != mem.name)
      let pad := if g.vma.isSome then 0 else v-mem.cur
      let p := if lld then Place.Mir.up (m.cur+pad) a else m.cur
      let z := if !lld && g.noload then m.cur else
        loadCursor lld false g.vma.isSome true m.cur pad a p first.n
      guard (z ≤ m.bank.stop)
      pure (p,assign ms m.name z)
  guard (p + total sizes ≤ high && f + total sizes ≤ high)
  let rows := ps.zipWith (fun x r =>
    Output.mk x.name g.ph {r with f := f + (r.lma-p)} x.n x.align
      (g.noload || !x.attr.init) g.noload true false true false true false) (overlay v p sizes)
  return ⟨ms,f + (if g.noload then 0 else total sizes),state.os ++ rows⟩

def plan (lld : Bool) (b : ByteArray) (script : Input) : Option Running := do
  let ss ← (sections b true).toOption
  guard (Headers.normalCount script.ph.length && script.banks.all (fun m =>
    (accepts ⟨true,true,false,true⟩ lld m.attrs).isSome))
  script.outputs.foldlM (step lld b ss script.ph)
    ⟨script.banks,Headers.reserve false script.ph.length,[]⟩

def readHeader (b : ByteArray) (i : Nat) : Header :=
  let u := fun off n => number b (Headers.offset false i + off) n
  ⟨u 0 4,u 4 4,u 8 8,u 16 8,u 24 8,u 32 8,u 40 8,u 48 8⟩

def placed (ss : List Section) (o : Output) :=
  (ss.find? (·.name == string o.name)).any fun s =>
    s.addr == o.pos.v && s.off == o.pos.f && s.size == o.size && s.kind == (if o.nobits then 8 else 1)

def matchesFile (lld : Bool) (ds : List Decl) (r : Running) (b : ByteArray) :=
  let n := ds.length
  let hs := headers lld [] ds r.os
  number b 32 8 == 64 && number b 54 2 == 56 && number b 56 2 == n &&
  Headers.reserve false n ≤ b.size &&
  hs.indexed.all (fun e => readHeader b e.1 == e.2) &&
  (sections b false).toOption.any (fun ss => r.os.all (placed ss))

def verify (lld : Bool) (source : String) (obj disk : ByteArray) : Option (Input × Running) := do
  let ts ← Script.tokens source
  let script ← parse ts
  let r ← plan lld obj script
  guard (matchesFile lld script.ph r disk)
  return (script,r)

theorem verified {lld : Bool} {src : String} {obj disk : ByteArray} {s : Input} {r : Running}
    (h : verify lld src obj disk = some (s,r)) :
    (∃ ts, Script.tokens src = some ts ∧ parse ts = some s) ∧
    plan lld obj s = some r ∧
    number disk 56 2 = s.ph.length ∧ number disk 32 8 = 64 ∧ number disk 54 2 = 56 ∧
    (∀ i h, (headers lld [] s.ph r.os)[i]? = some h →
      readHeader disk i = h ∧ Headers.offset false i + 56 ≤ disk.size) ∧
    ∃ ss, sections disk false = .ok ss ∧ ∀ o ∈ r.os, placed ss o := by
  simp only [verify,Script.bind_ok,guard,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨ts,t,d,p,res,q,u,m,ds,dr⟩ := h
  subst d res
  split at m
  · rename_i chk
    simp only [matchesFile,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at chk
    obtain ⟨⟨⟨⟨⟨v,w⟩,n⟩,size⟩,hs⟩,ss⟩ := chk
    refine ⟨⟨_,t,p⟩,q,n,v,w,?_,?_⟩
    · intro i hh read
      have lt := (List.getElem?_eq_some_iff.mp read).1
      rw [count_headers] at lt
      exact ⟨hs (i,hh) (List.mem_indexed_iff_getElem?.mpr read),Nat.le_trans (Headers.slot false lt).2.2 size⟩
    · cases dec : sections disk false with
      | error _ => simp [dec,Except.toOption] at ss
      | ok out => exact ⟨out,rfl,by simpa [dec,Except.toOption] using ss⟩
  · cases m

end Relr.Dynamic.Region
