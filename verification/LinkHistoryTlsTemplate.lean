import LinkReferenceDynamicTlsProofs
import DynMixedElf

/-! Module comparison for dynamic histories. Allow different ELF
addresses, section indices, symbol ordering and file offsets. Compare
the decoded TLS offsets, symbol extents, template and alignment. -/
namespace LinkHistoryTls
open LinkReference.Dynamic Relr.Dynamic.Tls Relr.Dynamic Relr.Store

structure Definition where
  name : NameBytes
  offset : Nat
  size : Nat
  deriving DecidableEq

structure Provider (b : ByteArray) where
  mod : Relr.Dynamic.Tls.Module
  obj : Mixed.Image
  decoded : provider b mod.id mod.delta = .ok mod
  physical : Mixed.image ⟨b,0,none⟩ = .ok obj
  actual : mod.file = b
  symbols : mod.defs = obj.raw.drop 1
  names : mod.name = obj.dir.soname

def decode (b : ByteArray) (id delta : Nat) : Except String (Provider b) := do
  match raw : provider b id delta with
  | .error e => throw e
  | .ok m =>
    match file : Mixed.image ⟨b,0,none⟩ with
    | .error e => throw e
    | .ok o =>
      if h : m.id = id ∧ m.delta = delta ∧ m.file.data = b.data ∧
          m.defs = o.raw.drop 1 ∧ m.name = o.dir.soname then
        return ⟨m,o,by rw [h.1,h.2.1,raw],file,congrArg ByteArray.mk h.2.2.1,
          h.2.2.2.1,h.2.2.2.2⟩
      throw "inconsistent TLS module"

variable {a b : ByteArray}

def Provider.definitions (p : Provider a) := p.mod.defs.indexed.map fun (i,s) =>
  Definition.mk s.name s.value (p.obj.size (i+1))

def Provider.init (p : Provider a) := template p.mod.file p.mod.segment

def Provider.Valid (p : Provider a) :=
  p.mod.defs ≠ [] ∧ p.mod.segment.filesz ≤ p.mod.segment.memsz ∧
  ∀ d ∈ p.definitions, 0 < d.size ∧ d.offset + d.size ≤ p.mod.segment.memsz

instance (p : Provider a) : Decidable p.Valid := by
  unfold Provider.Valid
  infer_instance

def Same (p : Provider a) (q : Provider b) :=
  p.Valid ∧ q.Valid ∧ p.mod.name = q.mod.name ∧ p.mod.align = q.mod.align ∧
  p.init = q.init ∧ ∀ d ∈ p.definitions ++ q.definitions,
    d ∈ p.definitions ↔ d ∈ q.definitions

instance (p : Provider a) (q : Provider b) : Decidable (Same p q) := by
  unfold Same
  infer_instance

variable {p : Provider a} {q : Provider b}

theorem Same.symm (h : Same p q) : Same q p := by
  obtain ⟨v,w,n,k,t,r⟩ := h
  refine ⟨w,v,n.symm,k.symm,t.symm,?_⟩
  intro d mem
  exact (r d (by simpa [List.mem_append,or_comm] using mem)).symm

theorem Same.definition (h : Same p q) {d : Definition} (m : d ∈ p.definitions) :
    d ∈ q.definitions ∧ 0 < d.size ∧ d.offset + d.size ≤ p.init.length := by
  have len : p.init.length = p.mod.segment.memsz := template_size h.1.2.1
  rw [len]
  exact ⟨(h.2.2.2.2.2 d (List.mem_append_left _ m)).mp m,h.1.2.2 d m⟩

/-- Compare initialized storage at arbitrary, unrelated thread pointers
and placement deltas. The initial contents of both memories are free. -/
theorem Same.initial (h : Same p q) {xs ys : List Block} {s t : Nat}
    (left : layout xs) (right : layout ys)
    (hp : p.mod.block s ∈ xs) (hq : q.mod.block t ∈ ys) (u v : File) :
    read (initialMemory u xs) (p.mod.block s).base p.init.length =
      read (initialMemory v ys) (q.mod.block t).base q.init.length := by
  exact (initialized left hp u).trans (h.2.2.2.2.1.trans (initialized right hq v).symm)

/-- Arbitrary intervening writes to other modules and threads cannot
change this observation, on either side of a repair. -/
theorem Same.isolated (h : Same p q) {xs ys : List Block} {s t : Nat}
    (left : layout xs) (right : layout ys)
    (hp : p.mod.block s ∈ xs) (hq : q.mod.block t ∈ ys) (u v : File)
    (us vs : List Change)
    (lc : ∀ c ∈ us, admitted xs c ∧ c.owner.key ≠ (p.mod.block s).key)
    (rc : ∀ c ∈ vs, admitted ys c ∧ c.owner.key ≠ (q.mod.block t).key) :
    read (queue (initialMemory u xs) (us.map Change.write)) (p.mod.block s).base p.init.length =
      read (queue (initialMemory v ys) (vs.map Change.write)) (q.mod.block t).base q.init.length := by
  have l := isolation left hp (initialMemory u xs) us (fun c m => (lc c m).1)
  have r := isolation right hq (initialMemory v ys) vs (fun c m => (rc c m).1)
  have a : (us.filter fun c => c.owner.key == (p.mod.block s).key) = [] := by
    simp only [List.filter_eq_nil_iff,beq_iff_eq]
    exact fun c m => (lc c m).2
  have b : (vs.filter fun c => c.owner.key == (q.mod.block t).key) = [] := by
    simp only [List.filter_eq_nil_iff,beq_iff_eq]
    exact fun c m => (rc c m).2
  rw [a,List.map_nil] at l
  rw [b,List.map_nil] at r
  exact l.trans ((h.initial left right hp hq u v).trans r.symm)

end LinkHistoryTls
