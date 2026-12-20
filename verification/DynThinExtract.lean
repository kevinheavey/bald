import IndexedList
import DynThin

/-! The archive map does not distinguish weak and strong definitions.
Selection uses parsed ELF symbols. Independently check that the map
represents exactly the defining occurrences, with multiplicity. -/
namespace Relr.Dynamic.Thin
open Elf Archive

structure Input where
  ar : ByteArray
  thin : Bool
  dir : NameBytes
  fs : Files

structure Object where
  h : Span
  name : NameBytes
  origin : Option Nat
  data : ByteArray
  syms : List Sym

def longNames (b : ByteArray) (hs : List Span) : NameBytes :=
  match hs.reverse.find? (fun h => role h.name == .paths) with
  | none => []
  | some h => Store.read (bytes b) (h.pos+60) h.size

def supplied (a : Input) (h : Span) (n : NameBytes) (p : Option Nat) :=
  if a.thin then fetch a.fs a.dir n p else .ok (h.body a.ar)

def loadOne (a : Input) (pool : NameBytes) (h : Span) : Except String Object := do
  let (n,p) ← rawName h.name pool
  need (!n.isEmpty && !n.contains 0) "empty or invalid member name"
  let data ← supplied a h n p
  let syms ← symbols data true
  return ⟨h,n,p,data,syms⟩

theorem loaded {a : Input} {pool : NameBytes} {h : Span} {o : Object}
    (ok : loadOne a pool h = .ok o) :
    o.h = h ∧ rawName h.name pool = .ok (o.name,o.origin) ∧
    (a.thin → fetch a.fs a.dir o.name o.origin = .ok o.data) ∧
    (a.thin = false → o.data = h.body a.ar) ∧ symbols o.data true = .ok o.syms := by
  unfold loadOne at ok
  obtain ⟨⟨n,p⟩,name,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨data,read,ok⟩ := Dir.bound ok
  obtain ⟨syms,table,ok⟩ := Dir.bound ok
  cases ok
  unfold supplied at read
  refine ⟨rfl,name,fun t => ?_,fun t => ?_,table⟩
  · simpa only [t,ite_true] using read
  · simp only [t,Bool.false_eq_true,ite_false,Except.ok.injEq] at read
    exact read.symm

def definitions (o : Object) : List Row :=
  (o.syms.filter (fun s => s.2 != .strongRef && s.2 != .weakRef)).map (fun s => (o.h.pos,s.1))

def index (b : ByteArray) (hs : List Span) : Except String (Option (List Row)) :=
  match hs.find? (fun h => match role h.name with | .index _ => true | _ => false) with
  | none => .ok none
  | some h => do
    let .index w := role h.name | throw "expected GNU armap"
    return some (← decode (h.body b) w)

theorem indexed {b : ByteArray} {hs : List Span} {rs : List Row}
    (ok : index b hs = .ok (some rs)) :
    ∃ h ∈ hs, ∃ wide, role h.name = .index wide ∧ decode (h.body b) wide = .ok rs := by
  unfold index at ok
  split at ok
  · cases ok
  · rename_i h found
    split at ok
    · rename_i wide hdr
      obtain ⟨r,read,ok⟩ := Dir.bound ok
      cases ok
      exact ⟨h,List.mem_of_find?_eq_some found,wide,hdr,read⟩
    · contradiction

structure ArchiveView where
  headers : List Span
  objects : List Object
  directory : Option (List Row)

def prepare (a : Input) (lld : Bool) : Except String ArchiveView := do
  need (magic a.ar a.thin && 8 ≤ a.ar.size) "wrong archive magic"
  let hs ← walk a.ar a.thin (a.ar.size/60+1) 8
  let dir ← index a.ar hs
  let os ← (hs.filter (fun h => role h.name == .object)).mapM (loadOne a (longNames a.ar hs))
  need (dir.isSome || lld || os.isEmpty) "GNU mode needs a map"
  need (dir.all (fun rs => decide (rs.Perm (os.flatMap definitions)))) "incorrect index coverage"
  return ⟨hs,os,dir⟩

inductive Pairs (a : Input) (pool : NameBytes) : List Span → List Object → Prop where
  | nil : Pairs a pool [] []
  | cons {h hs o os} : loadOne a pool h = .ok o → Pairs a pool hs os → Pairs a pool (h::hs) (o::os)

theorem matching {a : Input} {pool : NameBytes} {hs : List Span} {os : List Object}
    (ok : hs.mapM (loadOne a pool) = .ok os) : Pairs a pool hs os := by
  induction hs generalizing os with
  | nil => cases ok; exact .nil
  | cons h hs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨o,head,ok⟩ := Dir.bound ok
    obtain ⟨tail,rest,ok⟩ := Dir.bound ok
    cases ok
    exact .cons head (ih rest)

theorem offsets {a : Input} {pool : NameBytes} {hs : List Span} {os : List Object}
    (ok : Pairs a pool hs os) :
    os.map Object.h = hs ∧ ∀ o ∈ os, loadOne a pool o.h = .ok o := by
  induction ok with
  | nil => simp
  | cons head _ ih =>
    refine ⟨by rw [List.map_cons,(loaded head).1,ih.1],?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl|ho
    · rw [(loaded head).1]; exact head
    · exact ih.2 o ho

structure Prepared (a : Input) (lld : Bool) (v : ArchiveView) : Prop where
  magicOk : magic a.ar a.thin
  chain : Chain a.ar a.thin 8 v.headers
  directory : index a.ar v.headers = .ok v.directory
  members : Pairs a (longNames a.ar v.headers) (v.headers.filter (fun h => role h.name == .object)) v.objects
  required : v.directory = none → lld ∨ v.objects = []
  complete : ∀ rs, v.directory = some rs → rs.Perm (v.objects.flatMap definitions)

theorem prepared {a : Input} {lld : Bool} {v : ArchiveView} (ok : prepare a lld = .ok v) :
    Prepared a lld v := by
  unfold prepare at ok
  obtain ⟨_,magicOk,ok⟩ := Dir.bound ok
  obtain ⟨hs,read,ok⟩ := Dir.bound ok
  obtain ⟨dir,idx,ok⟩ := Dir.bound ok
  obtain ⟨os,objs,ok⟩ := Dir.bound ok
  obtain ⟨_,required,ok⟩ := Dir.bound ok
  obtain ⟨_,full,ok⟩ := Dir.bound ok
  cases ok
  have h := passed magicOk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,coverage read (by omega),idx,matching objs,?_,?_⟩
  · intro absent
    have g := passed required
    change dir = none at absent
    subst dir
    simpa using g
  · intro rs eq
    change dir = some rs at eq
    subst dir
    simpa using passed full

theorem unique {a : Input} {lld : Bool} {v : ArchiveView} (h : Prepared a lld v) :
    (v.objects.map (fun o => o.h.pos)).Nodup := by
  have ord := (positions h.chain).2.filter (fun h => role h.name == .object)
  rw [← (offsets h.members).1] at ord
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp ord).imp (fun h => Nat.ne_of_lt h.2)

theorem providers {a : Input} {lld : Bool} {v : ArchiveView} (h : Prepared a lld v)
    {rs : List Row} (has : v.directory = some rs) (pos : Nat) (k : NameBytes) :
    k ∈ atHeader rs pos ↔ ∃ o ∈ v.objects, o.h.pos = pos ∧
      ∃ s ∈ o.syms, s.2 ≠ .strongRef ∧ s.2 ≠ .weakRef ∧ s.1 = k := by
  rw [Thin.lookup,(h.complete rs has).mem_iff]
  simp only [List.mem_flatMap,definitions,List.mem_map,List.mem_filter,Bool.and_eq_true,
    bne_iff_ne,Prod.mk.injEq]
  constructor
  · rintro ⟨o,ho,s,⟨mem,str,weak⟩,atPos,n⟩
    exact ⟨o,ho,atPos,s,mem,str,weak,n⟩
  · rintro ⟨o,ho,atPos,s,mem,str,weak,n⟩
    exact ⟨o,ho,s,⟨mem,str,weak⟩,atPos,n⟩

def candidates (os : List Object) (whole : Bool) : List File :=
  os.indexed.map (fun (i,o) => ⟨i+1,1,1,whole,o.syms⟩)

def verify (a : Input) (p : Policy) (roots : List Bytes) (whole : Bool) (out : ByteArray) :
    Except String ArchiveView := do
  let v ← prepare a p.lld
  Archive.verify p roots (candidates v.objects whole) out
  return v

theorem verified {a : Input} {p : Policy} {roots : List Bytes} {whole : Bool} {out : ByteArray}
    {v : ArchiveView} (ok : verify a p roots whole out = .ok v) :
    let fs := candidates v.objects whole
    Prepared a p.lld v ∧ ∃ syms, symbols out false = .ok syms ∧
      ∃ r : Result, Trace p (initial roots) fs r.chosen r.rest r.state ∧
        (∀ z : Result, Trace p (initial roots) fs z.chosen z.rest z.state → r = z) ∧
        (∀ x ∈ fs, x ∈ r.chosen ↔ ∃ k ∈ namesOf x.syms, ∃ row ∈ syms, marker row ∧ row.1 = k) ∧
        (∀ x ∈ r.rest, ¬eligible p r.state x) := by
  unfold verify at ok
  obtain ⟨w,read,ok⟩ := Dir.bound ok
  obtain ⟨⟨⟩,check,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨prepared read,Archive.verified check⟩

end Relr.Dynamic.Thin
