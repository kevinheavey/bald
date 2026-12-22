import LinkHistoryLookupTls
import LinkHistoryTlsMemory

/-! A sufficient interface for future symbol lookups. The TLS part
is taken from each actual program header, including private modules
that advertise no TLS names to consumers. -/
namespace LinkHistoryLookup
open LinkReference.Dynamic
open Relr.Dynamic.Tls

variable {a b : ByteArray}

def Library.tls (l : Library a) := l.elf.dir.ss.any (·.kind == 7)

def Library.module (l : Library a) := TlsUse.Public.self a l.elf 0 0

def Library.block (l : Library a) (tp id delta : Nat) : Block :=
  ⟨tp,id,delta,template a l.module.segment⟩

def Pair.Storage (p : Pair a b) :=
  p.left.tls = p.right.tls ∧ (p.left.tls = true →
    TlsUse.Public.Template a p.left.elf ∧ TlsUse.Public.Template b p.right.elf ∧
    Local.Same p.left.module p.right.module)

instance (p : Pair a b) : Decidable p.Storage := by
  unfold Pair.Storage
  infer_instance

def keys (es : List Relr.Dynamic.Runtime.Entry) : List Relr.Dynamic.Symbol :=
  (es.map shape).map Shape.sym

structure Signature (a b : ByteArray) extends Pair a b where
  storage : toPair.Storage
  distinct : (keys (Relr.Dynamic.Runtime.entries [left.elf])).Nodup

def sign (a b : ByteArray) : Except String (Signature a b) := do
  let p ← compare a b
  if h : p.Storage then
    if ok : (keys (Relr.Dynamic.Runtime.entries [p.left.elf])).Nodup then return ⟨p,h,ok⟩
    throw "indistinguishable public symbols"
  throw "different exported TLS offsets or module image"

theorem Signature.tlsLookup (p : Signature a b) (present : p.left.tls)
    (i d e : Nat) {xs ys us vs : List Module}
    (pre : Local.Matches xs ys) (post : Local.Matches us vs) (name : Relr.Dynamic.NameBytes) :
    (Relr.Dynamic.Tls.lookup (xs ++ Local.place p.left.module i d :: us) name).map Local.key =
    (Relr.Dynamic.Tls.lookup (ys ++ Local.place p.right.module i e :: vs) name).map Local.key :=
  (pre.append (((p.storage.2 present).2.2.place i d e).append post)).lookup name

open LinkHistoryTls in
theorem Signature.memory (p : Signature a b) (present : p.left.tls)
    {xs ys : List Block} {tp tq id i j k off : Nat} (f g : Relr.Store.File) (us vs : List Change)
    (left : layout xs) (right : layout ys)
    (first : p.left.block tp id i ∈ xs) (second : p.right.block tq k j ∈ ys)
    (l : ∀ c ∈ us, admitted xs c) (r : ∀ c ∈ vs, admitted ys c)
    (changes : relative (p.left.block tp id i) us = relative (p.right.block tq k j) vs)
    (lt : off < p.left.module.segment.memsz) :
    memory f xs us ((p.left.block tp id i).base+off) =
      memory g ys vs ((p.right.block tq k j).base+off) := by
  obtain ⟨valid,_,same⟩ := p.storage.2 present
  apply memory_eq f g us vs left right first second l r same.image changes
  have fits : p.left.module.segment.filesz ≤ p.left.module.segment.memsz :=
    valid.2.2.2.2.2.2.2.1
  change off < (template a p.left.module.segment).length
  rwa [template_size fits]

end LinkHistoryLookup
