import DynArchiveInput
import DynThinIndex

/-! GNU regular and thin member preparation, including external paths,
archives nested by GNU ar and the optional last alignment byte. -/
namespace Relr.Dynamic.Thin
open Elf Flow.Input

inductive Role where
  | index (wide : Bool) | paths | object
  deriving DecidableEq, Repr

def role (name : NameBytes) : Role :=
  if [47,32].isPrefixOf name then .index false
  else if (string "/SYM64/").isPrefixOf name then .index true
  else if [47,47,32].isPrefixOf name then .paths else .object

structure Span where
  pos : Nat
  size : Nat
  name : NameBytes
  deriving DecidableEq, Repr

def Span.stored (h : Span) (thin : Bool) : Nat :=
  if thin && role h.name == .object then 0 else h.size

def Span.next (h : Span) (thin : Bool) :=
  let endPos := h.pos+60+h.stored thin
  endPos + endPos%2

def Span.body (h : Span) (b : ByteArray) :=
  b.extract (h.pos+60) (h.pos+60+h.size)

def digit (x : Nat) := 48 ≤ x && x ≤ 57

def decimal (xs : List Nat) : Option Nat := do
  let ds := xs.takeWhile digit
  guard (!ds.isEmpty && (xs.drop ds.length).all (· == 32))
  return ds.foldl (fun n d => 10*n+(d-48)) 0

def header (b : ByteArray) (p : Nat) (thin : Bool) : Except String Span := do
  need (p+60 ≤ b.size && number b (p+58) 2 == 0xa60) "bad archive header"
  let some length := decimal (Store.read (bytes b) (p+48) 10) | throw "bad member size"
  let h : Span := ⟨p,length,Store.read (bytes b) p 16⟩
  need (p+60+h.stored thin ≤ b.size && h.next thin < 2^64) "member body out of bounds"
  return h

theorem bounds {b : ByteArray} {p : Nat} {thin : Bool} {h : Span}
    (ok : header b p thin = .ok h) :
    h.pos = p ∧ h.name = Store.read (bytes b) p 16 ∧
    decimal (Store.read (bytes b) (p+48) 10) = some h.size ∧
    number b (p+58) 2 = 0xa60 ∧ p+60+h.stored thin ≤ b.size ∧
    p+60+h.stored thin ≤ h.next thin ∧ h.next thin ≤ b.size+1 ∧
    h.next thin < 2^64 ∧ h.next thin % 2 = 0 := by
  unfold header at ok
  obtain ⟨_,a,ok⟩ := Dir.bound ok
  split at ok
  · rename_i len dec
    obtain ⟨_,limit,ok⟩ := Dir.bound ok
    cases ok
    have x := passed a
    have y := passed limit
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at x y
    refine ⟨rfl,rfl,dec,x.2,y.1,?_,?_,y.2,?_⟩ <;>
      dsimp only [Span.next] at * <;> omega
  · simp at ok

theorem externalStep (h : Span) (obj : role h.name = .object) (even : h.pos % 2 = 0) :
    h.next true = h.pos + 60 := by
  simp [Span.next,Span.stored,obj]
  omega

theorem special (h : Span) (aux : role h.name ≠ .object) : h.next true = h.next false := by
  simp [Span.next,Span.stored,aux]

def walk (b : ByteArray) (thin : Bool) : Nat → Nat → Except String (List Span)
  | 0,p => if p ≥ b.size then .ok [] else .error "member budget exhausted"
  | n+1,p => if p ≥ b.size then .ok [] else do
    let h ← header b p thin
    return h::(← walk b thin n (h.next thin))

inductive Chain (b : ByteArray) (t : Bool) : Nat → List Span → Prop where
  | stop {p} : b.size ≤ p → p ≤ b.size+1 → Chain b t p []
  | step {p h hs} : header b p t = .ok h → Chain b t (h.next t) hs → Chain b t p (h::hs)

theorem coverage {b : ByteArray} {t : Bool} {n p : Nat} {hs : List Span}
    (ok : walk b t n p = .ok hs) (lim : p ≤ b.size+1) : Chain b t p hs := by
  induction n generalizing p hs with
  | zero =>
    rw [walk] at ok
    split at ok
    · cases ok; exact .stop (by assumption) lim
    · simp at ok
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · cases ok; exact .stop (by assumption) lim
    · obtain ⟨h,read,ok⟩ := Dir.bound ok
      obtain ⟨rest,tail,ok⟩ := Dir.bound ok
      cases ok
      obtain ⟨_,_,_,_,_,_,bound,_⟩ := bounds read
      exact .step read (ih tail bound)

theorem positions {b : ByteArray} {t : Bool} {p : Nat} {hs : List Span}
    (chain : Chain b t p hs) :
    (∀ h ∈ hs, p ≤ h.pos ∧ header b h.pos t = .ok h) ∧
    hs.Pairwise (fun a c => a.next t ≤ c.pos ∧ a.pos < c.pos) := by
  induction chain with
  | stop => simp
  | @step p h rest read _ ih =>
    obtain ⟨pos,_,_,_,_,progress,_⟩ := bounds read
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · rw [pos]; exact ⟨Nat.le_refl _,read⟩
      · have fact := ih.1 r hr
        exact ⟨by omega,fact.2⟩
    · refine List.pairwise_cons.mpr ⟨?_,ih.2⟩
      intro other ho
      have ord := (ih.1 other ho).1
      exact ⟨ord,by omega⟩

def longPart : NameBytes → NameBytes
  | [] => []
  | 47::10::_ => []
  | d::ds => d :: longPart ds

def rawName (field pool : NameBytes) : Except String (NameBytes × Option Nat) := do
  if let 47::rest := field then
    let ds := rest.takeWhile digit
    let off := ds.foldl (fun n d => 10*n+(d-48)) 0
    need (!ds.isEmpty && off < pool.length) "invalid GNU name offset"
    let part := pool.drop off
    let name := longPart part
    let name := if name.length == part.length then part.takeWhile (· != 10) else name
    let origin := match rest.drop ds.length with
      | 58::tail => decimal tail
      | _ => none
    return (name,origin)
  need (![35,49,47].isPrefixOf field) "BSD member header"
  let name := if field.contains 47 then field.takeWhile (· != 47)
              else (field.reverse.dropWhile (· == 32)).reverse
  return (name,none)

abbrev Files := List (NameBytes × ByteArray)

def path (dir n : NameBytes) : NameBytes :=
  if n.head? == some 47 || dir.isEmpty then n else dir ++ 47::n

def magic (b : ByteArray) (t : Bool) :=
  Store.read (bytes b) 0 8 == string (if t then "!<thin>\n" else "!<arch>\n")

def fetch (fs : Files) (dir n : NameBytes) (origin : Option Nat) : Except String ByteArray := do
  let some b := fs.lookup (path dir n) | throw "missing external member"
  match origin with
  | none => return b
  | some p =>
    need (p ≥ 8 && magic b false) "bad nested archive origin"
    let h ← header b p false
    return h.body b

theorem opened {fs : Files} {dir n : NameBytes} {origin : Option Nat} {obj : ByteArray}
    (ok : fetch fs dir n origin = .ok obj) :
    ∃ b, fs.lookup (path dir n) = some b ∧
      match origin with
      | none => obj = b
      | some p => 8 ≤ p ∧ magic b false ∧ ∃ h, header b p false = .ok h ∧
        p+60+h.size ≤ b.size ∧ obj = b.extract (p+60) (p+60+h.size) := by
  unfold fetch at ok
  split at ok
  · rename_i b hit
    refine ⟨b,hit,?_⟩
    cases origin with
    | none => dsimp only at ok; cases ok; rfl
    | some p =>
      dsimp only at ok ⊢
      obtain ⟨_,check,ok⟩ := Dir.bound ok
      obtain ⟨h,eq,ok⟩ := Dir.bound ok
      have body : h.body b = obj := Except.ok.inj ok
      obtain ⟨pos,_,_,_,size,_⟩ := bounds eq
      have g := passed check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at g
      exact ⟨g.1,g.2,h,eq,by simpa [Span.stored] using size,by rw [← body,Span.body,pos]⟩
  · contradiction

end Relr.Dynamic.Thin
