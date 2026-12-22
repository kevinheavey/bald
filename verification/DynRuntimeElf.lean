import IndexedList
import DynRuntime
import DynRelro
import DynLifecycle

/-! Mixed x86-64 relocation batches over a breadth-first, versioned scope.
Addresses in cells and call events are absolute, including for ET_DYN. -/
namespace Relr.Dynamic.Runtime
open Mapping Elf Store Relr.Dynamic.Mixed

def node (o : Image) : Node := ⟨o.dir.soname,o.dir.needed⟩

def ordered (files : List Image) (names : List NameBytes) :=
  names.flatMap fun n => files.filter fun o => o.dir.soname == n

def satisfies (os : List Image) (o : Image) :=
  o.ver.requirements.all (fun (name,v) => o.dir.needed.contains name &&
    os.any (fun d => d.dir.soname == name && d.ver.definitions.contains v)) &&
  o.ver.weakRequirements.all (fun (name,_) => o.dir.needed.contains name)

def holds (o : Image) (p n : Nat) :=
  o.dir.ss.any fun s => s.kind == 1 && s.vaddr ≤ p && p+n ≤ s.vaddr + s.memsz

def permission (o : Image) (p n bit : Nat) :=
  o.dir.ss.indexed.any fun (i,s) => s.kind == 1 && s.vaddr ≤ p && p+n ≤ s.vaddr + s.memsz &&
    (number o.src.bytes (number o.src.bytes 32 8 + i*56 + 4) 4).testBit bit

def mapped (os : List Image) : File := fun p =>
  ((os.find? fun o => o.src.bias ≤ p && holds o (p-o.src.bias) 1).map fun o =>
    memory o.src o.dir (p-o.src.bias)).getD 0

def spans (os : List Image) := os.flatMap fun o =>
  (o.dir.ss.filter fun s => s.kind == 1).map fun s =>
    (o.dir.soname,o.src.bias+s.vaddr,o.src.bias+s.vaddr+s.memsz)

def separate (os : List Image) := (spans os).all fun (n,p,q) =>
  q ≤ 2^64 && (spans os).all fun (k,a,b) => n == k || q ≤ a || b ≤ p

structure Config where
  policy : Mixed.Policy
  dynamicWeak : Bool
  answer : Ifunc.Returns
  tp : Nat
  tls : NameBytes → Option (Nat × Nat)
  descriptor : Nat

def moduleOf (cfg : Config) (o : Image) : Except String (Option (NameBytes × Tls.Block)) := do
  match o.dir.ss.indexed.filter (fun x => x.2.kind == 7) with
  | [] => return none
  | [(i,s)] =>
    let some (id,delta) := cfg.tls o.dir.soname | throw "missing TLS placement"
    let align := max 1 (number o.src.bytes (number o.src.bytes 32 8+i*56+48) 8)
    need (s.filesz ≤ s.memsz && s.offset+s.filesz ≤ o.src.bytes.size &&
      (s.filesz == 0 || mapRange o.dir.ss o.src.bytes.size s.vaddr s.filesz == some s.offset) &&
      (cfg.tp-delta) % align == s.vaddr % align) "invalid PT_TLS"
    return some (o.dir.soname,⟨cfg.tp,id,delta,Tls.template o.src.bytes s⟩)
  | _ => throw "multiple TLS segments"

structure Entry where
  sym : Symbol
  raw : DynSym
  size : Nat

def atIndex (o : Image) (i : Nat) : Option Entry :=
  o.raw[i]?.map fun s => ⟨interpret o.src o.dir o.ver i s,s,o.size i⟩

def entries (os : List Image) : List Entry := os.flatMap fun o =>
  (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filterMap (atIndex o)

def choose (dw : Bool) (es : List Entry) (ref : Symbol) : Except String (Option Entry) :=
  match search dw (es.map Entry.sym) ref with
  | none => .ok none
  | some w =>
    match es.filter (fun e => e.sym == w) with
    | [x] => .ok (some x)
    | _ => .error "ambiguous symbol type or size"

theorem chosen {dw : Bool} {es : List Entry} {ref : Symbol} {x : Entry}
    (ok : choose dw es ref = .ok (some x)) :
    x ∈ es ∧ SelectedWith dw (es.map Entry.sym) ref x.sym := by
  unfold choose at ok
  split at ok
  · cases ok
  · rename_i w hw
    split at ok
    · rename_i y hy
      cases ok
      have hm := List.mem_filter.mp (show x ∈ es.filter (fun e => e.sym == w) by simp [hy])
      rw [eq_of_beq hm.2]
      exact ⟨hm.1,(selected_iff ..).mp hw⟩
    · cases ok

structure Record where
  offset : Nat
  kind : Nat
  index : Nat
  addend : Nat
  plt : Bool
  deriving DecidableEq

/-- GNU ld can leave an all-zero R_X86_64_NONE after replacing a
dynamic relocation with an indirect PLT entry. It has no destination. -/
def Record.padding (r : Record) := r == ⟨0,0,0,0,false⟩

def record (b : ByteArray) (p : Nat) (plt : Bool) : Record :=
  ⟨number b p 8,number b (p+8) 4,number b (p+12) 4,number b (p+16) 8,plt⟩

def recordsAt (b : ByteArray) (t : Option Table) (plt : Bool) :=
  t.toList.flatMap fun a => (List.range (a.size/24)).map fun i => record b (a.offset+24*i) plt

def records (o : Image) : Except String (List Record) := do
  let d := o.dir
  let b := o.src.bytes
  let packed ← table b d.ss d.ts 36 35 37 8
  let main ← table b d.ss d.ts 7 8 9 24
  let jumps ← pltTable o.src d
  let some sites := readIncremental (payload b packed) | throw "invalid RELR stream"
  let front := sites.map fun site => Record.mk site 8 0 (peek 8 (memory o.src d) site) false
  let rs := recordsAt b main false
  let count := (d.ts.lookup 0x6ffffff9).getD 0
  need (count ≤ rs.length && (rs.take count).all (fun r => r.kind == 8 && r.index == 0))
    "wrong RELACOUNT"
  let all := front ++ rs ++ recordsAt b jumps true
  let metadata := [some ⟨d.dyn.vaddr,d.dyn.offset,d.dyn.filesz⟩,some d.strs,packed,main,jumps]
  for r in all do
    if r.padding then continue
    let n := if r.kind == 5 then o.size r.index else if r.kind == 36 then 16 else 8
    need (metadata.all fun t => t.all fun a =>
      r.offset+n ≤ a.address || a.address+a.size ≤ r.offset) "metadata alias"
    need (permission o r.offset n 1) "relocation not in writable memory"
  return all

abbrev Modules := List (NameBytes × Tls.Block)

def tlsAction (cfg : Config) (mods : Modules) (r : Record) (owner : NameBytes)
    (v : Nat) : Except String Action := do
  let some x := mods.lookup owner | throw "TLS definition has no module"
  if r.kind == 16 then
    need (r.addend == 0) "DTPMOD addend"
    return .data (word (Tls.dtpmod x))
  need (Tls.dtpoff v r.addend < x.init.length) "TLS offset outside module"
  if r.kind == 17 then return .data (word (Tls.dtpoff v r.addend))
  let off := word (Tls.tpoff x v r.addend)
  if r.kind == 18 then return .data off
  need (r.kind == 36 && cfg.descriptor != 0) "missing TLS descriptor resolver"
  return .data (word cfg.descriptor ++ off)

/-- Separate lookup and validation from the value supplied by a resolver.
Delayed jumps retain their plan until the first binding event. -/
inductive Recipe where
  | ready (a : Action)
  | immediate (plan : Ifunc.Plan)

def Recipe.action (answer : Ifunc.Returns) (site : Nat) : Recipe → Action
  | .ready a => a
  | .immediate p => .data (word (p.value answer site))

/-- On glibc with the x86-64 PLT marker ABI, a nonzero JUMP_SLOT
addend locates a PLT instruction. It is never added to the result. -/
def marked (o : Image) (a : Nat) : Bool :=
  match o.dir.ts.lookup 0x70000000, o.dir.ts.lookup 0x70000001,
      o.dir.ts.lookup 0x70000003 with
  | some p, some n, some 16 => n % 16 == 0 && p ≤ a && a+6 ≤ p+n &&
    [0,4].contains ((a-p)%16) && permission o p n 0 &&
    (peek 2 (memory o.src o.dir) a == 0x25ff)
  | _, _, _ => false

def recipe (cfg : Config) (os : List Image) (mods : Modules) (o : Image)
    (r : Record) : Except String Recipe := do
  let a := r.addend
  let k := r.kind
  need (if r.plt then [7,36,37].contains k else [1,5,6,8,16,17,18,36,37].contains k)
    "unsupported runtime relocation or wrong table"
  if k == 8 || k == 37 then
    need (r.index == 0) "symbolic relative relocation"
    let v := (o.src.bias+a) % 2^64
    return .immediate ⟨if k == 8 then .direct v else .invoke v,0⟩
  if r.index == 0 && [16,17,18,36].contains k then
    return .ready (← tlsAction cfg mods r o.dir.soname 0)
  let some ref := atIndex o r.index | throw "bad relocation symbol"
  need (r.index > 0) "missing symbol"
  if k == 5 then
    need (os.head?.map (fun d => d.dir.soname) == some o.dir.soname &&
      ref.raw.value == r.offset && ref.sym.defined && ref.raw.info % 16 == 1 &&
      a == 0) "invalid COPY destination"
    let some x ← choose cfg.dynamicWeak (entries os.tail) ref.sym | throw "missing COPY source"
    need (x.raw.info % 16 == 1 && os.tail.any fun d => d.dir.soname == x.sym.owner &&
      holds d x.raw.value x.size && x.raw.shndx < 0xff00) "invalid COPY source"
    return .ready (.copy x.sym.addr ref.size x.size)
  let winner ← if ref.sym.bindLocal || ref.sym.visibility != 0 then do
      need ref.sym.defined "undefined local symbol"
      pure (some ref)
    else choose cfg.dynamicWeak (entries os) ref.sym
  if [16,17,18,36].contains k then
    let some x := winner | throw "missing TLS provider"
    need (x.raw.info % 16 == 6) "wrong TLS definition type"
    return .ready (← tlsAction cfg mods r x.sym.owner x.raw.value)
  need (k == 1 || a == 0 || (k == 7 && marked o a)) "invalid GLOB_DAT or JUMP_SLOT addend"
  let a := if k == 7 then 0 else a
  let plan ← match winner with
    | none => pure (if ref.sym.weak then some (Ifunc.Plan.mk (.direct 0) a) else none)
    | some x => do
      let ty := x.raw.info % 16
      need ([0,1,2,10].contains ty) "invalid provider symbol type"
      pure (some (Ifunc.Plan.mk (if ty == 10 then .invoke x.sym.addr else .direct x.sym.addr) a))
  if k == 7 && !Lazy.eager ⟨cfg.policy == .now,cfg.dynamicWeak,true⟩ o.dir.ts then
    let some got := o.dir.ts.lookup 3 | throw "missing GOT"
    let m := memory o.src o.dir
    let stub := peek 8 m r.offset
    need (peek 8 m (got+8) == 0 && permission o stub 1 0) "invalid lazy target"
    return .ready (.jump (o.src.bias+stub) plan)
  let some p := plan | throw "missing strong import"
  return .immediate p

def lower (cfg : Config) (os : List Image) (mods : Modules) (o : Image)
    (r : Record) : Except String Action := do
  let p ← recipe cfg os mods o r
  return p.action cfg.answer (o.src.bias+r.offset)

def lowerCell (cfg : Config) (os : List Image) (mods : Modules) (o : Image)
    (r : Record) : Except String Cell := do
  return ⟨o.src.bias+r.offset,← lower cfg os mods o r⟩

def batch (cfg : Config) (os : List Image) (mods : Modules) (o : Image) :
    Except String (List Cell) := do
  immutableLookup o.src o.dir o.raw.length
  let rs ← records o
  rs.mapM (lowerCell cfg os mods o)

def supported (os : List Image) (o : Image) :=
  o.src.machine == 62 && satisfies os o &&
    -- The mixed loader checks static TLS placement before lowering TPOFF records.
    validTags 62 true (o.dir.ts.filter fun t =>
      ![0x6ffffef6,0x6ffffef7,0x70000000,0x70000001,0x70000003].contains t.1) (staticTls := true) &&
    o.raw.all (fun s => ([0,1,2].contains (s.info / 16) && [0,1,2,3,4,6,10].contains (s.info % 16)) ||
      (s.info == 0xa1 && !s.name.isEmpty && s.shndx > 0 && s.shndx < 0xff00))

def reservation (c : Cell) := match c.action with
  | .copy _ n _ => n
  | _ => c.size

/-- Stores after relocation must avoid every page sealed by the loader,
including bytes preceding an unaligned PT_GNU_RELRO start. -/
def outsideRelro (o : Image) (site n : Nat) :=
  o.dir.ss.all fun s =>
    let (p,len) := Lazy.protectedPages o.src.bias s
    let start := o.src.bias+p
    s.kind != 0x6474e552 || len == 0 || site+n ≤ start || start+len ≤ site

def deferred (c : Cell) :=
  match c.action with
  | .jump .. => true
  | _ => false

def protects (os : List Image) (cs : List Cell) :=
  cs.all fun c =>
    (cs.all fun d => c.site == d.site || c.site + reservation c ≤ d.site ||
      d.site + reservation d ≤ c.site) &&
    os.all fun o =>
      (!deferred c || outsideRelro o c.site 8) &&
      (o.dir.ts.lookup 3).all fun got =>
        c.site + reservation c ≤ o.src.bias + got || o.src.bias + got + 24 ≤ c.site

theorem unprotected {o : Image} {s : Segment} {site n : Nat} (ok : outsideRelro o site n)
    (seg : s ∈ o.dir.ss) (kind : s.kind = 0x6474e552) :
    let (p,len) := Lazy.protectedPages o.src.bias s
    len = 0 ∨ site+n ≤ o.src.bias+p ∨ o.src.bias+p+len ≤ site := by
  have h := List.all_eq_true.mp ok s seg
  simpa [kind,or_assoc] using h

theorem jumpOutside {os : List Image} {cs : List Cell} {o : Image} {c : Cell}
    (safe : protects os cs) (image : o ∈ os) (cell : c ∈ cs) (jump : deferred c) :
    outsideRelro o c.site 8 := by
  have all := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp safe c cell)).2
  have openSite := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp all o image)).1
  simpa [jump] using openSite

structure Group (cfg : Config) (root : Image) (files : List Image) where
  names : List NameBytes
  os : List Image
  tlsRows : List (Option (NameBytes × Tls.Block))
  batches : List (List Cell)
  discovery : discover (node root) (files.map node) = .ok names
  objects : os = ordered (root::files) names
  exactOrder : os.map (fun o => o.dir.soname) = names
  admitted : os.all (supported os)
  modules : os.mapM (moduleOf cfg) = .ok tlsRows
  tlsSafe : Tls.layout (tlsRows.reduceOption.map Prod.snd)
  plans : os.mapM (batch cfg os tlsRows.reduceOption) = .ok batches
  safe : valid batches.flatten
  reserved : protects os batches.flatten
  distinct : separate os

private def witness {α : Type} (x : Except String α) :
    Except String {y : α // x = .ok y} :=
  match x with
  | .ok y => .ok ⟨y,rfl⟩
  | .error e => .error e

private def certifyTest (p : Prop) [Decidable p] (msg : String) :
    Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def check (cfg : Config) (root : Image) (files : List Image) :
    Except String (Group cfg root files) := do
  need (files.all (fun o => o.src.library o.dir)) "executable dependency"
  let ⟨names,hd⟩ ← witness (discover (node root) (files.map node))
  let os := ordered (root::files) names
  let ⟨hdso⟩ ← certifyTest (separate os) "overlapping load images"
  let ⟨ho⟩ ← certifyTest (os.map (fun o => o.dir.soname) = names) "missing object"
  let ⟨ha⟩ ← certifyTest (os.all (supported os)) "unsupported object or unsatisfied version"
  let ⟨ts,hm⟩ ← witness (os.mapM (moduleOf cfg))
  let ⟨ht⟩ ← certifyTest (Tls.layout (ts.reduceOption.map Prod.snd)) "invalid TLS layout"
  let ⟨batches,hb⟩ ← witness (os.mapM (batch cfg os ts.reduceOption))
  let ⟨hp⟩ ← certifyTest (protects os batches.flatten) "overlapping reserved storage or protected lazy slot"
  let ⟨hs⟩ ← certifyTest (valid batches.flatten) "conflicting runtime cells"
  return ⟨names,os,ts,batches,hd,rfl,ho,ha,hm,ht,hb,hs,hp,hdso⟩

variable {cfg : Config} {root : Image} {files : List Image}

def Group.mem (g : Group cfg root files) (h : List Call) :=
  loaded (mapped g.os) g.batches.flatten (if cfg.policy == .noCache then [] else h)

theorem graph (g : Group cfg root files) :
    Discovery (node root) (files.map node) (g.os.map (fun o => o.dir.soname)) ∧
    ∀ o ∈ g.os, HeaderSound o.src o.src.pathName o.dir ∧
      SymbolsSound o.src.bytes o.dir o.raw.length o.raw ∧
      VersionTable.Physical o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length o.ver ∧
      ∀ p v, (p,v) ∈ o.ver.requirements → p ∈ o.dir.needed ∧
        ∃ d ∈ g.os, d.dir.soname = p ∧ v ∈ d.ver.definitions := by
  refine ⟨g.exactOrder.symm ▸ discover_sound g.discovery,?_⟩
  intro o ho
  have h := List.all_eq_true.mp g.admitted _ ho
  simp only [supported,satisfies,Bool.and_eq_true,List.all_eq_true] at h
  have e := evidence o
  refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
  intro p v hv
  simpa [List.any_eq_true] using h.1.1.2.1 (p,v) hv

/-- No skipped input rows. For every discovered file and every physical
record, the corresponding cell occurs in the final memory certificate. -/
theorem complete (g : Group cfg root files) (o : Image) (ho : o ∈ g.os) :
    ∃ rs cs, records o = .ok rs ∧ cs ∈ g.batches ∧ cs.length = rs.length ∧
      ∀ (i : Nat) r, rs[i]? = some r → ∃ c, cs[i]? = some c ∧
        lower cfg g.os g.tlsRows.reduceOption o r = .ok c.action ∧
        c.site = o.src.bias + r.offset ∧
        ∀ h, read (g.mem h) c.site c.size = content (relocated (mapped g.os) g.batches.flatten)
          (if cfg.policy == .noCache then [] else h) c := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨cs,hc,hb⟩ := (Dir.mapped g.plans).2 _ _ hk
  unfold batch at hb
  obtain ⟨_,_,hb⟩ := Dir.bound hb
  obtain ⟨rs,hr,hb⟩ := Dir.bound hb
  have member := List.mem_iff_getElem?.mpr ⟨k,hc⟩
  refine ⟨rs,cs,hr,member,(Dir.mapped hb).1,?_⟩
  intro i r hi
  obtain ⟨c,hi',hl⟩ := (Dir.mapped hb).2 _ _ hi
  unfold lowerCell at hl
  obtain ⟨a,ha,hl⟩ := Dir.bound hl
  cases hl
  exact ⟨_,hi',ha,rfl,fun h => effect g.safe _ _ _
    (List.mem_flatten.mpr ⟨cs,member,List.mem_iff_getElem?.mpr ⟨i,hi'⟩⟩)⟩

def array (o : Image) (m : File) (tag size : Nat) : Except String (List Nat) :=
  match o.dir.ts.lookup tag, o.dir.ts.lookup size with
  | none, none => .ok []
  | some p, some n =>
    if n % 8 == 0 && holds o p n then
      .ok ((List.range (n/8)).map fun i => peek 8 m (o.src.bias+p+8*i))
    else .error "invalid runtime callback array"
  | _,_ => .error "incomplete callback tags"

def callbacks (o : Image) (m : File) : Except String Lifecycle.Item := do
  let pre ← array o m 32 33
  let init ← array o m 25 27
  let fini ← array o m 26 28
  let direct := fun tag => (o.dir.ts.lookup tag).toList.map (o.src.bias + ·)
  return ⟨node o,⟨pre,direct 12 ++ init,fini.reverse ++ direct 13⟩⟩

theorem array_exact {o : Image} {m : File} {t n : Nat} {xs : List Nat}
    (ok : array o m t n = .ok xs) (i : Nat) (hi : i < xs.length) :
    ∃ p, o.dir.ts.lookup t = some p ∧ o.dir.ts.lookup n = some (xs.length*8) ∧
      xs[i]? = some (peek 8 m (o.src.bias+p+8*i)) := by
  unfold array at ok
  split at ok
  · cases ok; simp at hi
  · rename_i p k hp hk
    split at ok
    · rename_i h
      cases ok
      simp only [List.length_map,List.length_range] at hi ⊢
      have div := eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1
      refine ⟨p,hp,by rw [hk]; congr; omega,?_⟩
      rw [List.getElem?_map,List.getElem?_range hi]
      rfl
    · cases ok
  · cases ok

end Relr.Dynamic.Runtime
