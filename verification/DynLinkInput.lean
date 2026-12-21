import IndexedList
import DynLink

/-! A raw x86-64 object and GNU archive. Only the input reader and policy
feed planning. The output is unavailable until comparison. -/
namespace Relr.Dynamic.Link
open Elf Flow.Input

structure Cmd where
  lld : Bool
  start : Option Nat := none
  forced : List NameBytes := []
  whole : Bool := false
  report : Bool := false
  imports : List NameBytes := []

def Cmd.policy (c : Cmd) : Archive.Policy := ⟨c.lld,!c.lld⟩
def Cmd.gc (c : Cmd) : Gc.Policy := ⟨c.lld,true,c.forced,false⟩
def Cmd.mode (c : Cmd) : Order.Mode := ⟨c.lld,true,false,if c.lld then .pool else .joined⟩
def Cmd.options (c : Cmd) : Backend.Options := {lld := c.lld}

/-- Shared object templates with a 4 KiB page for headers and dynamic
tables, followed by the RELRO page and data. An explicit VMA starts a
separate declared run, before RELRO in LLD's declared-section order. -/
def Cmd.config (c : Cmd) : Place.Config :=
  let file := if c.lld && c.start.isSome then 4096 else 8192
  ⟨4096,c.start.getD 8192,file,false⟩

def Cmd.init (c : Cmd) : Place.State := { v := c.config.base, f := c.config.offset }

structure Input where
  bodies : List ByteArray
  candidates : List Archive.File

def readFile (whole : Bool) (entry : Nat × ByteArray) : Except String Archive.File := do
  let (id,b) := entry
  let o ← Gc.readUnit b id true
  let table ← find o.headers ".symtab" 2
  let global := o.symbols.indexed.filter (fun e => e.2.bind != 0)
  need (global.all fun (_,s) => [1,2].contains s.bind && !s.name.isEmpty &&
    (s.shndx < o.headers.length || s.shndx == 0xfff2)) "unsupported input symbol"
  let syms := global.map fun (i,s) => (s.name,Archive.classify (number b (table.off+24*i+4) 1) s.shndx)
  return ⟨id+1,if id == 0 then 1 else 2,if id == 0 then 1 else 2,whole || id == 0,syms⟩

def input (c : Cmd) (root ar : ByteArray) : Except String Input := do
  need ((ar.extract 0 8).data == "!<arch>\n".toUTF8.data) "bad ar magic"
  let index::ms ← Archive.members ar (ar.size/60+1) 8 | throw "empty archive"
  need (index.name == "/" && ms.all (fun m => m.name.endsWith ".o/")) "expected indexed archive"
  let bs := root :: ms.map Archive.Member.bytes
  let fs ← bs.indexed.mapM (readFile c.whole)
  return ⟨bs,fs⟩

def extract (c : Cmd) (x : Input) :=
  Archive.run c.policy x.candidates.length (Archive.initial c.forced) x.candidates

theorem extraction (c : Cmd) (x : Input) :
    let r := extract c x
    Archive.Trace c.policy (Archive.initial c.forced) x.candidates r.chosen r.rest r.state ∧
    x.candidates.Perm (r.chosen ++ r.rest) ∧ ∀ a ∈ r.rest, ¬Archive.eligible c.policy r.state a := by
  have h := Archive.sound c.policy x.candidates.length (Archive.initial c.forced) x.candidates
    (Nat.le_refl _)
  exact ⟨h,Archive.partition h⟩

/-- Arrival of a definition can satisfy an earlier demand. A reference
to a previously seen member extracts it immediately, even from a
section which will later be swept. Each event consumes one file or
one reference. The time is the latest physical ordinal seen. -/
def provides (f : Archive.File) (n : NameBytes) :=
  f.syms.any fun s => s.1 == n && s.2 != .strongRef && s.2 != .weakRef

abbrev Event := Sum Archive.File NameBytes
abbrev Schedule := List (Nat × Archive.File)

def demands (f : Archive.File) : List Event :=
  f.syms.filterMap fun s => if s.2 == .strongRef then some (.inr s.1) else none

def visit : Nat → Nat → List Archive.File → List NameBytes → Schedule → List Event → Schedule
  | 0, _, _, _, acc, _ => acc.reverse
  | _+1, _, _, _, acc, [] => acc.reverse
  | k+1, _, pool, pending, acc, (.inl f)::es =>
    if f.eager || pending.any (provides f) then
      visit k f.id pool (pending.filter (fun n => !(provides f n))) ((f.id,f)::acc) (demands f ++ es)
    else visit k f.id (pool ++ [f]) pending acc es
  | k+1, time, pool, pending, acc, (.inr n)::es =>
    if acc.any (fun x => provides x.2 n) then visit k time pool pending acc es
    else match pool.find? (fun f => provides f n) with
    | none => visit k time pool (n::pending) acc es
    | some f => visit k time (pool.erase f) (pending.filter (fun n => !(provides f n))) ((time,f)::acc) (demands f ++ es)

def schedule (c : Cmd) (x : Input) :=
  let fuel := x.candidates.length + x.candidates.foldl (fun k f => k+f.syms.length) 0
  visit fuel 0 [] c.forced [] (x.candidates.map .inl)

def earlier (a b : Nat × Archive.File) :=
  a.1 < b.1 || (a.1 == b.1 && a.2.id ≤ b.2.id)

/-- Versioned archive names disable Bald's one-pass selector. As with
extraction reports the ordered engine uses extraction order for ties. -/
def ordered (c : Cmd) (x : Input) :=
  c.report || x.candidates.any fun f => !f.eager && f.syms.any (·.1.contains 64)

/-- One-pass equal-time claims use physical position as the tie breaker. -/
def population (c : Cmd) (x : Input) :=
  if c.lld then
    let seq := schedule c x
    (if ordered c x then seq else seq.mergeSort earlier).map Prod.snd
  else (extract c x).chosen

def agreement (c : Cmd) (x : Input) :=
  decide (((schedule c x).map Prod.snd).Perm (extract c x).chosen)

theorem population_perm (c : Cmd) (x : Input) (ok : !c.lld || agreement c x) :
    (population c x).Perm (extract c x).chosen := by
  unfold population
  split
  · rename_i h
    simp [h,agreement] at ok
    dsimp only
    split
    · exact ok
    · exact ((List.mergeSort_perm _ earlier).map Prod.snd).trans ok
  · exact .refl _

def units (c : Cmd) (x : Input) : Except String (List Gc.UnitFile) :=
  (population c x).mapM fun f => do
    let some b := x.bodies[f.id-1]? | throw "invalid archive id"
    Gc.readUnit b (f.id-1) true

def node (i : Merge.Input) := Gc.node i.file i.index

def pieces (os : List Gc.UnitFile) :=
  os.flatMap fun o => (o.headers.map (Merge.source o.id o.b)).filter Merge.ordinary

def sectionName := string ".data"

def group (c : Cmd) (os : List Gc.UnitFile) :=
  let alive := Gc.mark (Gc.derive os c.gc)
  Merge.bucket (((pieces os).filter (fun x => alive.contains (node x))).filterMap
    (Merge.route c.lld [])) sectionName

theorem contribution (c : Cmd) (os : List Gc.UnitFile) (x : Merge.Claim) :
    x ∈ group c os ↔ x.out = sectionName ∧ ∃ s ∈ pieces os,
      Gc.Reach (Gc.derive os c.gc) (node s) ∧ Merge.route c.lld [] s = some x := by
  unfold group
  rw [Merge.members,List.mem_filterMap,and_comm]
  simp [List.mem_filter,(Gc.fixed _).2,and_assoc]

def slots (c : Cmd) (os : List Gc.UnitFile) := Merge.pack false 0 (group c os)

def groups (c : Cmd) (os : List Gc.UnitFile) := [Merge.geometry false false (group c os)]

def position (c : Cmd) (os : List Gc.UnitFile) :=
  Place.walk c.config c.init (groups c os)

theorem aligned {c : Cmd} {os : List Gc.UnitFile} {row : Place.Row} {s : Place.State}
    (base : c.config.base < 2^64)
    (walk : position c os = some ([row],s)) (valid : Merge.valid false 0 (group c os))
    (r : Merge.Slot) (hr : r ∈ slots c os) :
    (row.v + r.start) % r.claim.input.align = 0 ∧
    row.v + r.start + r.claim.len < 2^64 ∧
    (Merge.nobits (group c os) = false →
      row.f+r.start+c.config.base = row.v+r.start+c.config.offset ∧
      row.f+r.start+r.claim.len ≤ s.f) := by
  have bound : c.config.offset < 2^64 := by simp [Cmd.config]; split <;> decide
  have h : Place.Coherent c.config c.init := by
    simp [Place.Coherent,Cmd.init,Place.bound,base,bound,Nat.add_comm]
  exact Merge.positioned (relro := false) h walk (by simp [groups]) valid hr

def slotAt (xs : List Merge.Slot) (n : Nat) :=
  xs.find? (fun x => node x.claim.input == n)

def target (os : List Gc.UnitFile) (xs : List Merge.Slot) (name : NameBytes) :
    Except String (Nat × Nat) := do
  let some d := Gc.lookup (Gc.defs os) name | throw "unresolved data target"
  let some dst := slotAt xs d.target | throw "discarded data target"
  let some o := os.find? (·.id == dst.claim.input.file) | throw "no defining file"
  let some (i,sym) := o.symbols.indexed.find? (fun e => e.2 == d.sym)
    | throw "no defining symbol"
  let table ← find o.headers ".symtab" 2
  let off := number o.b (table.off+24*i+8) 8
  need (sym.visibility == 2 && sym.bind == 1 && off < dst.claim.len) "expected hidden global"
  return (dst.start,off)

def site (imports : List NameBytes) (os : List Gc.UnitFile) (xs : List Merge.Slot) (row : Place.Row)
    (o : Gc.UnitFile) (src : Merge.Slot) (r : Rel) : Except String Backend.Site := do
  let some sym := o.symbols[r.sym]? | throw "bad symbol index"
  need (r.kind == 1 && r.offset+8 ≤ src.claim.len && sym.bind == 1) "unsupported data relocation"
  if let some (i,_) := imports.indexed.find? (fun e => e.2 == sym.name) then
    need (sym.shndx == 0 && sym.visibility == 0 && (Gc.lookup (Gc.defs os) sym.name).isNone)
      "expected unshadowed import"
    let f : Backend.Ref := { isGlobal := true, dynamic := true, interpose := true, index := i+1 }
    return {address := row.v+src.start+r.offset, offset := r.offset, kind := r.kind,
            addend := Backend.signed r.addend, sym := f, align := src.claim.input.align}
  let (start,off) ← target os xs sym.name
  let f : Backend.Ref := { isGlobal := true, moving := true, value := row.v+start+off }
  return {address := row.v+src.start+r.offset, offset := r.offset, kind := r.kind,
          addend := Backend.signed r.addend, sym := f, align := src.claim.input.align}

structure Source where
  table : Section
  slot : Merge.Slot
  index : Nat

def references (xs : List Merge.Slot) (o : Gc.UnitFile) : List Source :=
  o.headers.flatMap fun sec =>
    if sec.kind != 4 then [] else
    match slotAt xs (Gc.node o.id sec.info) with
    | none => []
    | some src => (List.range (sec.size/24)).map (fun i => ⟨sec,src,i⟩)

def translate (imports : List NameBytes) (os : List Gc.UnitFile) (xs : List Merge.Slot)
    (row : Place.Row) (o : Gc.UnitFile) (r : Source) :=
  site imports os xs row o r.slot (relAt o.b r.table r.index)

def sites (imports : List NameBytes) (os : List Gc.UnitFile) (xs : List Merge.Slot) (row : Place.Row) :
    Except String (List (List Backend.Site)) :=
  os.mapM fun o => (references xs o).mapM (translate imports os xs row o)

structure Plan where
  os : List Gc.UnitFile
  row : Place.Row
  endState : Place.State
  files : List (List Backend.Site)
  payload : List Nat

def writes (c : Cmd) (row : Place.Row) (files : List (List Backend.Site)) : List Store.Write :=
  files.flatten.map fun s =>
    let value := match Backend.action .X86_64 c.options s with
      | .symbolic => if c.lld then s.addend else 0
      | _ => s.sym.value + s.addend
    ⟨s.address-row.v,octets 8 (value % (2^64 : Int)).toNat⟩

def plan (c : Cmd) (x : Input) : Except String Plan := do
  need (!c.lld || agreement c x) "inconsistent archive membership"
  let os ← units c x
  let g := group c os
  need (c.config.base < 2^64 && !g.isEmpty && Merge.valid false 0 g &&
    g.all (fun e => e.input.kind == 1 && e.input.flags == 3)) "unsupported data section"
  let some ([row],last) := position c os | throw "cannot place data"
  let files ← sites c.imports os (slots c os) row
  let raw := Merge.payload x.bodies c.lld false sectionName g
  let base := fun p => raw.getD p 0
  let (disk,ok) := Store.commit raw.length base (writes c row files)
  need ok "data write overflow"
  return ⟨os,row,last,files,Store.read disk 0 raw.length⟩

end Relr.Dynamic.Link
