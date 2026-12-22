import LinkReferenceDynamicRuntimeInitializers
import LinkReferenceDynamicRuntimeCrt

/-! Account for relative callback slots in a replaced TLS dependency.
An unexported function need not have a surviving symbol. In that case
use a unique indexed body, allowing a moved initial-exec GOT word. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Routines
open Relr.Elf
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsCompare (initial)
open TlsUse.Dependencies

structure Access where
  name : Name
  size : Nat
  byte : Nat
  deriving DecidableEq

/-- Only the displacement of a leading movq (optionally after ENDBR64)
may vary. Keep the opcode and register bytes, and require the same TLS
definition on the physical TPOFF64 relocation. -/
def access (s : View) (p n i : Nat) : Option Access := do
  let q := Crt.skip s p
  guard (q+7 ≤ p+n && q+3 ≤ p+i && p+i < q+7)
  let m := initial s.obj
  guard ((m q == 0x48 || m q == 0x4c) && m (q+1) == 0x8b && m (q+2) % 8 == 5 &&
    m (q+2) < 0x40)
  let slot := dest s.obj (q+3)
  let r ← s.rows.find? (·.offset == slot)
  guard (r.kind == 18 && !r.plt && r.addend == 0)
  let d ← s.obj.raw[r.index]?
  guard (d.info == 0x16 && d.shndx != 0 && d.visibility == 0)
  return ⟨d.name,s.obj.size r.index,p+i-(q+3)⟩

def leading (s : View) (p n : Nat) := access s p n (Crt.skip s p + 3 - p)

abbrev Token := Nat ⊕ Access

def token (s : View) (p n i : Nat) : Token :=
  match access s p n i with
  | none => .inl (initial s.obj (p+i))
  | some a => .inr a

def body (s : View) (p n : Nat) := (List.range n).map (token s p n)

def functions (s : View) :=
  (symbols s.obj).filter fun f =>
    f.kind == 2 && f.sect != 0 && f.sect < 0xff00 && !f.name.isEmpty && f.size != 0

def namesAt (s : View) (p : Nat) :=
  (functions s).filter (·.value == p)

def named (s : View) (name : Name) (n : Nat) :=
  (((functions s).filter fun f => f.name == name && f.size == n).map (·.value)).eraseDups

def Named (l r : View) (p q : Nat) :=
  ∃ f ∈ namesAt l p, named l f.name f.size = [p] ∧ named r f.name f.size = [q] ∧
    Code l.obj l.rows p f.size ∧ Code r.obj r.rows q f.size ∧
    leading l p f.size = leading r q f.size

def matchingBodies (s : View) (n : Nat) (bs : List Token) :=
  (frameAddresses s.obj n).filter fun p =>
    decide (Code s.obj s.rows p n) && body s p n == bs

def Indexed (l r : View) (p q : Nat) :=
  ∃ h ∈ (directory l.obj).toOption, ∃ f ∈ h.rows,
    let n := f.span.size
    f.span.start = p ∧ 0 < n ∧ Code l.obj l.rows p n ∧ Code r.obj r.rows q n ∧
    matchingBodies l n (body l p n) = [p] ∧ matchingBodies r n (body l p n) = [q]

def Identified (l r : View) (p q : Nat) :=
  if (namesAt l p).isEmpty || (namesAt r q).isEmpty then Indexed l r p q
  else Named l r p q

instance (l r p q) : Decidable (Identified l r p q) := by
  unfold Identified Indexed Named
  split <;> infer_instance

def extra (s : View) (init : Bool) (r : Record) :=
  (s.obj.dir.ts.lookup 12).isSome && r.kind == 8 &&
    Crt.supplemental s (if init then .init else .fini) r.addend

def slots (s : View) (init : Bool) :=
  (Initializers.ordered s.obj s.rows init).filter (!extra s init ·)

def Shape (s : View) (init : Bool) :=
  ((Initializers.ordered s.obj s.rows init).filter (extra s init)).length =
    (s.obj.dir.ts.lookup 12).toList.length

def Relative (r : Record) := r = Record.mk r.offset 8 0 r.addend false

def Matched (l r : View) (a b : Record) :=
  (a.kind = 1 ∧ b.kind = 1) ∨
  (Relative a ∧ Relative b ∧ Identified l r a.addend b.addend)

def Sequence (l r : View) (init : Bool) :=
  let ls := slots l init
  let rs := slots r init
  Shape l init ∧ Shape r init ∧ ls.length = rs.length ∧
  ∀ v ∈ ls.zip rs, Matched l r v.1 v.2

def Aligned (l r : View) :=
  Crt.direct l = true ∧ Crt.direct r = true ∧ Sequence l r true ∧ Sequence l r false

instance (l r) : Decidable (Aligned l r) := by
  unfold Aligned Sequence Shape Matched Relative
  infer_instance

/-- Identical files already have the same relative callbacks. Symbol
resolution still runs independently on both sides. -/
def Equivalent (l r : Object) :=
  l.dir.soname = r.dir.soname ∧
  (l.src.bytes = r.src.bytes ∨
   ∃ ls ∈ (Relr.Dynamic.Runtime.records l).toOption, ∃ rs ∈ (Relr.Dynamic.Runtime.records r).toOption,
     Aligned ⟨l,ls⟩ ⟨r,rs⟩)

instance (l r) : Decidable (Equivalent l r) := by unfold Equivalent; infer_instance

variable {x y : TlsUse.Image} {a b : Object}

def providers (g : Group x a) := g.libs.filter fun o => (names x).contains o.dir.soname

def Same (l : Group x a) (r : Group y b) :=
  let ls := providers l
  let rs := providers r
  ls.length = rs.length ∧ ∀ v ∈ ls.zip rs, Equivalent v.1 v.2

instance (l : Group x a) (r : Group y b) : Decidable (Same l r) := by
  unfold Same
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.Routines
