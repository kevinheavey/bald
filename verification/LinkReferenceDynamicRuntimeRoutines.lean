import LinkReferenceDynamicRuntimeRoutineAccess
import LinkReferenceDynamicRuntimeIndex
import LinkReferenceDynamicRuntimeInitializers

/-! Account for relative callback slots and calls in a replaced dependency.
An unexported function need not have a surviving symbol. In that case
use a unique indexed body, allowing moved GOT and TLS slots. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Routines
open Relr.Elf
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsUse.Dependencies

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
    requests l p f.size = requests r q f.size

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
  Crt.system s && r.kind == 8 &&
    Crt.supplemental s (if init then .init else .fini) r.addend

def slots (s : View) (init : Bool) :=
  (Initializers.ordered s.obj s.rows init).filter (!extra s init ·)

def Shape (s : View) (init : Bool) :=
  ((Initializers.ordered s.obj s.rows init).filter (extra s init)).length =
    (if Crt.system s then 1 else 0)

def Relative (r : Record) := r = Record.mk r.offset 8 0 r.addend false

def Matched (l r : View) (a b : Record) :=
  (a.kind = 1 ∧ b.kind = 1) ∨
  (Relative a ∧ Relative b ∧ Identified l r a.addend b.addend)

def Sequence (l r : View) (init : Bool) :=
  let ls := slots l init
  let rs := slots r init
  Shape l init ∧ Shape r init ∧ ls.length = rs.length ∧
  ∀ v ∈ ls.zip rs, Matched l r v.1 v.2

/-- The symbolic cases are additionally paired in Initializers.Same.
Use independent evidence for both local destinations. -/
def Transfer (l r : View) (f g : Nat) :=
  match Initializers.jump l f, Initializers.jump r g with
  | some _,some _ => True
  | none,none =>
    Target l.obj f (dest l.obj f) ∧ Target r.obj g (dest r.obj g) ∧
    Identified l r (dest l.obj f) (dest r.obj g)
  | _,_ => False

instance (l r f g) : Decidable (Transfer l r f g) := by
  unfold Transfer
  split <;> infer_instance

def Calls (l r : View) (tag : Nat) :=
  let fs := (Crt.trace l tag).fields
  let gs := (Crt.trace r tag).fields
  Crt.Checked l tag ∧ Crt.Checked r tag ∧ fs.length = gs.length ∧
    ∀ e ∈ fs.zip gs, Transfer l r e.1 e.2

def Aligned (l r : View) :=
  Calls l r 12 ∧ Calls l r 13 ∧
  (TlsCrt.Valid l.obj l.rows ∧ TlsCrt.Valid r.obj r.rows) ∧
  Sequence l r true ∧ Sequence l r false

instance (l r) : Decidable (Aligned l r) := by
  unfold Aligned Calls Sequence Shape Matched Relative
  infer_instance

/-- Identical files already have the same relative callbacks. Symbol
resolution still runs independently on both sides. -/
def Equivalent (l r : Object) :=
  l.dir.soname = r.dir.soname ∧
  (l.src.bytes = r.src.bytes ∨
   ∃ ls ∈ (Relr.Dynamic.Runtime.records l).toOption, ∃ rs ∈ (Relr.Dynamic.Runtime.records r).toOption,
     Aligned ⟨l,ls⟩ ⟨r,rs⟩)

instance (l r) : Decidable (Equivalent l r) := by unfold Equivalent; infer_instance

variable {x y : TlsUse.Dependencies.Program} {a b : Object}

def providers (g : Group x a) := g.libs

def Same (l : Group x a) (r : Group y b) :=
  let ls := providers l
  let rs := providers r
  ls.length = rs.length ∧ ∀ v ∈ ls.zip rs, Equivalent v.1 v.2

instance (l : Group x a) (r : Group y b) : Decidable (Same l r) := by
  unfold Same
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.Routines
