import DynCopy
import DynIfunc
import DynLazy
import DynTls

/-! One address space through startup, a constructor's lazy IFUNC call,
and repeated calls. COPY and the TLS offset are installed first. -/
namespace Relr.Dynamic.Mixed
open Elf Store

structure Plan where
  exe : File
  lib : File
  dst : Nat
  src : Nat
  size : Nat
  supplied : Nat
  tls : Nat
  block : Tls.Block
  offset : Nat
  slot : Nat
  exports : Ifunc.Exports
  ref : Symbol
  resolver : Nat

def Plan.offsetWord (p : Plan) := Tls.tpoff p.block p.offset 0

def Plan.installed (p : Plan) :=
  applyWrite p.exe ⟨p.tls,order false (octets 8 p.offsetWord)⟩

def Plan.start (p : Plan) : Lazy.State :=
  ⟨Copy.transfer p.installed p.lib p.dst p.src p.size p.supplied, fun _ => true⟩

/-- Resolver answers may change. A second call observes the patched
slot even when it would have obtained a different resolver answer. -/
def call (p : Plan) (s : Lazy.State) (answer : Ifunc.Returns) : Option Nat × Lazy.State :=
  if s.pending p.slot then
    match Ifunc.dispatch p.exports 0 (.named p.ref 0) with
    | none => (none,s)
    | some plan =>
      let v := plan.value answer p.slot
      (some (v % 2^64),Lazy.patch s p.slot v)
  else (some (peek 8 s.mem p.slot),s)

def valid (p : Plan) : Bool :=
  Tls.layout [p.block] && decide (Tls.dtpoff p.offset 0 < p.block.init.length) &&
  decide (p.tls + 8 ≤ p.dst ∨ p.dst + p.size ≤ p.tls) &&
  decide (p.slot + 8 ≤ p.dst ∨ p.dst + p.size ≤ p.slot) &&
  decide (p.slot + 8 ≤ p.tls ∨ p.tls + 8 ≤ p.slot) &&
  Ifunc.dispatch p.exports 0 (.named p.ref 0) == some ⟨.invoke p.resolver,0⟩

def Plan.after (p : Plan) (ans : Ifunc.Returns) :=
  Lazy.patch p.start p.slot (ans p.slot p.resolver)

variable {p : Plan}

theorem cached (ok : valid p) (ans : Ifunc.Returns) :
    Ifunc.Chosen p.exports 0 (.named p.ref 0) ⟨.invoke p.resolver,0⟩ ∧
    call p p.start ans = (some (ans p.slot p.resolver % 2^64),p.after ans) ∧
    peek 8 (p.after ans).mem p.slot = ans p.slot p.resolver % 2^64 ∧
    ∀ other, call p (p.after ans) other = (some (ans p.slot p.resolver % 2^64),p.after ans) := by
  have chosen := eq_of_beq (Bool.and_eq_true _ _ |>.mp ok).2
  have read : peek 8 (p.after ans).mem p.slot = ans p.slot p.resolver % 2^64 :=
    read_word p.start.mem p.slot 8 _ false (Nat.mod_lt _ (by decide))
  refine ⟨Ifunc.dispatch_sound chosen,?_,read,?_⟩
  · rw [call,ite_eq_left (show p.start.pending p.slot by rfl),chosen]
    rfl
  · intro other
    rw [call,ite_eq_right (by simp [Plan.after,Lazy.patch]),read]

theorem history (ok : valid p) (ans : Ifunc.Returns) (rest : List Ifunc.Returns) :
    rest.foldl (fun s a => (call p s a).2) (call p p.start ans).2 = p.after ans := by
  rw [(cached ok ans).2.1]
  induction rest with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons]
    change xs.foldl _ (call p (p.after ans) a).2 = _
    rw [(cached ok ans).2.2.2 a]
    exact ih

/-- A lazy patch preserves every copied byte and the TLS address, and
does not touch any location outside the three reservations. -/
theorem preserved (ok : valid p) (ans : Ifunc.Returns) :
    (∀ i < p.size, (p.after ans).mem (p.dst+i) =
      if i < p.supplied then p.lib (p.src+i) else p.exe (p.dst+i)) ∧
    Tls.ie p.block.tp (peek 8 (p.after ans).mem p.tls) = p.block.base + Tls.dtpoff p.offset 0 ∧
    (∀ i, (i < p.dst ∨ p.dst + p.size ≤ i) → (i < p.tls ∨ p.tls + 8 ≤ i) →
      (i < p.slot ∨ p.slot + 8 ≤ i) → (p.after ans).mem i = p.exe i) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨layout,live⟩,tc⟩,sc⟩,st⟩,_⟩ := ok
  have outer (i : Nat) (h : i < p.slot ∨ p.slot + 8 ≤ i) :
      (p.after ans).mem i = p.start.mem i :=
    unchanged _ _ _ (by simpa only [word_size] using h)
  have inner (i : Nat) (h : i < p.tls ∨ p.tls + 8 ≤ i) :
      p.installed i = p.exe i :=
    unchanged _ _ _ (by simpa only [word_size] using h)
  have cp := Copy.transfer_exact p.installed p.lib p.dst p.src p.size p.supplied
  constructor
  · intro i hi
    rw [outer _ (by omega)]
    exact (cp.1 i hi).trans (by rw [inner _ (by omega)])
  constructor
  · have eq : peek 8 (p.after ans).mem p.tls = p.offsetWord := by
      unfold Plan.after Lazy.patch peek
      rw [read_disjoint _ _ _ _ (by simp only [word_size]; omega)]
      unfold Plan.start Copy.transfer
      rw [read_disjoint _ _ _ _ (by simp only [read_length]; omega)]
      have small : p.offsetWord < 256^8 := Nat.mod_lt _ (by decide : 0 < 2^64)
      exact read_word p.exe p.tls 8 p.offsetWord false small
    rw [eq]
    exact (Tls.addresses (x := p.block) layout (by simp) 0 p.offset 0 live).2.1
  · intro i a b c
    exact (outer i c).trans ((cp.2 i a).trans (inner i b))

end Relr.Dynamic.Mixed

namespace Relr.Dynamic.Mixed
open Elf

inductive Policy where
  | lazy
  | now
  | noCache
  deriving DecidableEq, Repr

def before (p : Plan) (policy : Policy) (ans : Ifunc.Returns) :=
  if policy == .now then (call p p.start ans).2 else p.start

def invoke (p : Plan) (policy : Policy) (st : Lazy.State) (ans : Ifunc.Returns) :=
  let (v,updated) := call p st ans
  (v, if policy == Policy.noCache then st else updated)

theorem uncached {p : Plan} (ok : valid p) (ans : Ifunc.Returns) :
    invoke p .noCache p.start ans = (some (ans p.slot p.resolver % 2^64),p.start) := by
  rw [invoke,(cached ok ans).2.1]
  rfl

theorem immediate {p : Plan} (ok : valid p) (ans later : Ifunc.Returns) :
    before p .now ans = p.after ans ∧
    invoke p .now (before p .now ans) later = (some (ans p.slot p.resolver % 2^64),p.after ans) := by
  have h : before p .now ans = p.after ans := by
    simp [before,(cached ok ans).2.1]
  exact ⟨h,by rw [h,invoke,(cached ok ans).2.2.2]; rfl⟩

end Relr.Dynamic.Mixed
