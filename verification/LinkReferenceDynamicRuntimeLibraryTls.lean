import LinkReferenceDynamicRuntimeScope
import LinkReferenceDynamicRuntimeCrt

/-! A dependency can refer to its own TLS without any public TLS
symbol. Preserve its template and private relocation targets across
replacement, independently of GOT order and module number. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.PrivateTls
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsCompare (initial)

def owns (r : Record) := r.index == 0 && [16,18,36].contains r.kind

def offset (s : View) (r : Record) :=
  if r.kind == 16 then peek 8 (initial s.obj) (r.offset+8) else r.addend

def views (libs : List Mixed.Image) :=
  libs.filterMap fun o => do
    guard (o.dir.ss.any (·.kind == 7))
    let rs ← (Runtime.records o).toOption
    guard (rs.any owns)
    return View.mk o rs

def Compatible (l r : View) :=
  let a := TlsUse.Public.self l.obj.src.bytes l.obj 0 0
  let b := TlsUse.Public.self r.obj.src.bytes r.obj 0 0
  a.name = b.name ∧ a.align = b.align ∧
    a.segment.memsz = b.segment.memsz ∧ a.segment.filesz = b.segment.filesz ∧
    Relr.Store.read (bytes a.file) a.segment.offset a.segment.filesz =
      Relr.Store.read (bytes b.file) b.segment.offset b.segment.filesz

instance (l r) : Decidable (Compatible l r) := by unfold Compatible; infer_instance

/-- An additional constraint on pairs of providers with sized exports.
Check the position and target of recognizable references within each
function. No bytes are masked or rewritten by this test. -/
def instruction (s : View) (p stop kind : Nat) : Option Nat := do
  guard (p+7 ≤ stop)
  let m := initial s.obj
  let op := peek 3 m p
  if kind == 18 then
    guard ([0x48,0x4c].contains (m p) && [0x8b,0x03].contains (m (p+1)) &&
      m (p+2) &&& 0xc7 == 5)
  else if kind == 36 then
    guard (op == 0x058d48 && p+9 ≤ stop && peek 2 m (p+7) == 0x10ff)
  else
    guard (kind == 16 && op == 0x3d8d48)
  return op

def uses (s : View) (r : Record) :=
  s.obj.raw.indexed.flatMap fun (i,d) =>
    let n := s.obj.size i
    if d.info%16 != 2 || d.shndx == 0 || n < 7 || !decide (Code s.obj s.rows d.value n) then []
    else (List.range (n-6)).filterMap fun off => do
      let p := d.value+off
      let op ← instruction s p (d.value+n) r.kind
      guard (dest s.obj (p+3) == r.offset && decide (Target s.obj (p+3) r.offset))
      return (d.name,n,off,op)

def Corresponds (l r : View) (a b : Record) :=
  owns b = true ∧ a.kind = b.kind ∧ offset l a = offset r b ∧
    offset l a < (TlsLocal.segment l.obj).memsz ∧
    ∀ u ∈ uses l a, u ∈ uses r b

instance (l r a b) : Decidable (Corresponds l r a b) := by unfold Corresponds; infer_instance

def Covers (a b : List Mixed.Image) :=
  ∀ l ∈ views a, ∃ r ∈ views b, Compatible l r ∧
    ∀ x ∈ l.rows, owns x = true → ∃ y ∈ r.rows, Corresponds l r x y

instance (a b) : Decidable (Covers a b) := by unfold Covers; infer_instance

def Same (a b : List Mixed.Image) := Covers a b ∧ Covers b a

instance (a b) : Decidable (Same a b) := by unfold Same; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.PrivateTls
