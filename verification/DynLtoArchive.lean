import IndexedList
import DynLto
import DynArchiveInput

/-! The frontend's GCC symbol summary and the archive pull trace drive
plugin answers. The linker receives the answers before native codegen. -/
namespace Relr.Dynamic.Lto
open Elf Flow.Input

structure Row where
  name : NameBytes
  kind : Nat
  vis : Nat
  size : Nat
  slot : Nat
  deriving DecidableEq, Repr

def readRow (b : ByteArray) (sec : Section) (i : Nat) : Except String (Row × Nat) := do
  let n ← Dir.nameAt b sec.table i
  let q := i+n.length+1
  let key ← Dir.nameAt b sec.table q
  let p := q+key.length+1
  let k := number b (sec.off+p) 1
  need (!n.isEmpty && key.isEmpty && p+14 ≤ sec.size && k < 5) "bad or grouped GCC LTO symbol"
  return (⟨n,k,number b (sec.off+p+1) 1,number b (sec.off+p+2) 8,
    number b (sec.off+p+10) 4⟩,p+14)

private theorem passed {t : Bool} {e : String} {u : Unit} (ok : need t e = .ok u) : t := by
  cases t
  · cases ok
  · rfl

theorem physical {b : ByteArray} {sec : Section} {i j : Nat} {r : Row}
    (h : readRow b sec i = .ok (r,j)) :
    let p := sec.off + (i+r.name.length+2)
    Dir.StringAt b sec.table i r.name ∧ Dir.StringAt b sec.table (i+r.name.length+1) [] ∧
    j = i+r.name.length+16 ∧ j ≤ sec.size ∧ r.kind < 5 ∧ r.kind = number b p 1 ∧
    r.vis = number b (p+1) 1 ∧ r.size = number b (p+2) 8 ∧ r.slot = number b (p+10) 4 := by
  unfold readRow at h
  obtain ⟨n,hn,h⟩ := Dir.bound h
  dsimp only at h
  obtain ⟨key,hk,h⟩ := Dir.bound h
  obtain ⟨_,ht,h⟩ := Dir.bound h
  have t := passed ht
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at t
  have nil := t.1.1.2
  subst key
  cases h
  exact ⟨Dir.name_sound hn,Dir.name_sound hk,rfl,t.1.2,t.2,rfl,rfl,rfl,rfl⟩

def readRows (b : ByteArray) (sec : Section) : Nat → Nat → Except String (List Row)
  | 0,i => if i == sec.size then pure [] else throw "truncated LTO summary"
  | fuel+1,i => do
    if i == sec.size then return []
    let (r,j) ← readRow b sec i
    return r :: (← readRows b sec fuel j)

inductive Covers (b : ByteArray) (sec : Section) : Nat → List Row → Prop where
  | done : Covers b sec sec.size []
  | step {i j r rs} : readRow b sec i = .ok (r,j) → Covers b sec j rs → Covers b sec i (r::rs)

theorem coverage {b : ByteArray} {sec : Section} {fuel i : Nat} {rs : List Row}
    (ok : readRows b sec fuel i = .ok rs) : Covers b sec i rs := by
  induction fuel generalizing i rs with
  | zero =>
    rw [readRows] at ok
    split at ok
    · rename_i eq; simp at eq; subst i; cases ok; exact .done
    · contradiction
  | succ n ih =>
    rw [readRows] at ok
    split at ok
    · rename_i eq; simp at eq; subst i; cases ok; exact .done
    · obtain ⟨⟨r,j⟩,hr,ok⟩ := Dir.bound ok
      obtain ⟨tail,ht,ok⟩ := Dir.bound ok
      cases ok
      exact .step hr (ih ht)

def Row.summary (r : Row) : Archive.Sym :=
  (r.name,match r.kind with
    | 0 => .strongCode
    | 1 => .weakDef
    | 2 => .strongRef
    | 3 => .weakRef
    | _ => .common)

def rank : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 4 => 2
  | _ => 0

structure UnitInfo where
  label : String
  file : Archive.File
  rows : List Row
  deriving DecidableEq, Repr

def unitInfo (i : Nat) (name : String) (b : ByteArray) : Except String UnitInfo := do
  let ss ← sections b true
  let tables := ss.filter fun s => (string ".gnu.lto_.symtab.").isPrefixOf s.name
  let group := if i == 1 then 1 else 2
  match tables with
  | [] => return ⟨name,⟨i,group,group,i == 1,← Archive.symbols b true⟩,[]⟩
  | [t] =>
    let rows ← readRows b t (t.size/16+1) 0
    need (!rows.isEmpty) "empty LTO claim"
    return ⟨name,⟨i,group,group,i == 1,rows.map Row.summary⟩,rows⟩
  | _ => throw "multiple GCC claims per object"

def read (root ar : ByteArray) : Except String (List UnitInfo) := do
  need ((ar.extract 0 8).data == "!<arch>\n".toUTF8.data) "bad archive"
  let index::members ← Archive.members ar (ar.size/60+1) 8 | throw "empty archive"
  need (index.name == "/") "expected symbol index"
  let entry ← unitInfo 1 "entry.o" root
  let files ← members.indexed.mapM fun (i,m) => do
    need (m.name.endsWith ".o/") "expected short name"
    unitInfo (i+2) (m.name.dropEnd 1 |>.toString) m.bytes
  return entry::files

structure Options where
  lld : Bool
  exclude : Bool
  exports : NameBytes → Bool
  shared : List NameBytes
  forced : List NameBytes := []

def extraction (c : Options) (us : List UnitInfo) :=
  Archive.run ⟨c.lld,!c.lld⟩ us.length (Archive.initial c.forced) (us.map UnitInfo.file)

def selected (c : Options) (us : List UnitInfo) :=
  us.filter fun u => (extraction c us).chosen.contains u.file

theorem membership (c : Options) (us : List UnitInfo) (u : UnitInfo) :
    let r := extraction c us
    (u ∈ selected c us ↔ u ∈ us ∧ u.file ∈ r.chosen) ∧
    Archive.Trace ⟨c.lld,!c.lld⟩ (Archive.initial c.forced) (us.map UnitInfo.file)
      r.chosen r.rest r.state ∧
    (us.map UnitInfo.file).Perm (r.chosen ++ r.rest) ∧
    (∀ x ∈ r.rest, ¬Archive.eligible ⟨c.lld,!c.lld⟩ r.state x) := by
  have h := Archive.sound ⟨c.lld,!c.lld⟩ us.length (Archive.initial c.forced)
    (us.map UnitInfo.file) (by simp)
  exact ⟨by simp [selected],h,Archive.partition h⟩

def candidates (live : List UnitInfo) (n : NameBytes) :=
  live.flatMap fun u => u.rows.filterMap fun r =>
    if r.name == n && rank r.kind != 0 then
      some (Candidate.mk u.file.id ⟨u.file.id,0⟩ false (rank r.kind) r.size)
    else none

def regular (live : List UnitInfo) (n : NameBytes) (ref : Bool) :=
  live.any fun u => u.rows.isEmpty && u.file.syms.any fun s =>
    s.1 == n && ((s.2 == .strongRef || s.2 == .weakRef) == ref)

def facts (c : Options) (live : List UnitInfo) (r : Row) : Facts :=
  {lld := c.lld, excluded := c.exclude, scripted := c.exports r.name, visibility := r.vis,
   nativeRef := regular live r.name true || c.forced.contains r.name, exportAll := true,
   native := regular live r.name false, dynamic := c.shared.contains r.name,
   rawDynamic := c.shared.contains r.name}

def choose (live : List UnitInfo) (n : NameBytes) : Option Winner :=
  if regular live n false then some .regular else
    winner false {} (candidates live n)

abbrev Response := String × Nat × NameBytes × Nat

def replies (c : Options) (us : List UnitInfo) : List Response :=
  let live := selected c us
  live.flatMap fun u => u.rows.map fun r =>
    (u.label,r.slot,r.name,answer (facts c live r) (choose live r.name) u.file.id r.kind)

theorem provenance (c : Options) (us : List UnitInfo) (q : Response) :
    let live := selected c us
    q ∈ replies c us ↔ ∃ u ∈ us, u.file ∈ (extraction c us).chosen ∧ ∃ r ∈ u.rows,
      (u.label,r.slot,r.name,answer (facts c live r) (choose live r.name) u.file.id r.kind) = q := by
  simp only [replies,List.mem_flatMap,List.mem_map,(membership ..).1,and_assoc]

def verify (c : Options) (us : List UnitInfo) (out : List Response) :=
  decide (out.Perm (replies c us))

theorem complete {c : Options} {us : List UnitInfo} {out : List Response} (h : verify c us out) :
    out.length = ((selected c us).flatMap UnitInfo.rows).length ∧
    (∀ q, q ∈ out ↔ q ∈ replies c us) := by
  have p := of_decide_eq_true h
  refine ⟨p.length_eq.trans ?_,fun _ => p.mem_iff⟩
  simp only [replies,List.flatMap,List.length_flatten,List.map_map]
  simp [Function.comp_def]

end Relr.Dynamic.Lto
