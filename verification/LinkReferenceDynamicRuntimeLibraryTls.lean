import LinkReferenceDynamicRuntimeRoutines

/-! A dependency can refer to its own TLS without any public TLS
symbol. Preserve its template and private relocation targets across
replacement, independently of GOT order and module number. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.PrivateTls
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsCompare (initial)

def owns (r : Record) := r.index == 0 && [16,18,36].contains r.kind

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

/-- Match a tuple use to the rewritten TP load and IE add, or a
descriptor to the load padded with a two-byte NOP. Keep the beginning
of the input sequence as the position in either image. -/
def instruction (s : View) (lo p stop kind : Nat) : Option (Nat × Form) := do
  guard (p+7 ≤ stop)
  let m := initial s.obj
  let op := peek 3 m p
  if kind == 18 then
    guard ([0x48,0x4c].contains (m p) && [0x8b,0x03].contains (m (p+1)) &&
      m (p+2) &&& 0xc7 == 5)
    if op == 0x050348 && lo+9 ≤ p && Relr.Store.read m (p-9) 9 == ExecTls.tpLoad then
      return (p-9-lo,.gd)
    if op == 0x058b48 && p+9 ≤ stop && peek 2 m (p+7) == 0x9066 then return (p-lo,.desc)
    return (p-lo,.ie op)
  if kind == 36 then
    guard (op == 0x058d48 && p+9 ≤ stop && peek 2 m (p+7) == 0x10ff)
    return (p-lo,.desc)
  guard (kind == 16 && op == 0x3d8d48)
  if p == lo || m (p-1) != 0x66 then return (p-lo,.ld)
  let call := peek 4 m (p+7)
  guard (p+15 ≤ stop && (call == 0xe8486666 || call == 0x15ff4866))
  let got := call == 0x15ff4866
  let i := s.obj.raw.findIdx (·.name == TlsUse.resolverName)
  guard (decide (Imported s.obj i TlsUse.service ∧
    Branch s.obj s.rows (p+11) got (cell s.obj (p+11) got) i))
  return (p-1-lo,.gd)

def uses (s : View) (r : Record) :=
  s.obj.raw.indexed.flatMap fun (i,d) =>
    let n := s.obj.size i
    if d.info%16 != 2 || d.shndx == 0 || n < 7 || !decide (Code s.obj s.rows d.value n) then []
    else (List.range (n-6)).filterMap fun off => do
      let p := d.value+off
      let op ← instruction s d.value p (d.value+n) r.kind
      guard (dest s.obj (p+3) == r.offset && decide (Target s.obj (p+3) r.offset))
      return (d.name,n,op)

/-- A constructor or finalizer can contain the only dynamic use of a
private variable. Pair such requests by execution position, even if
neither library has a symbol for the routine. -/
structure Callback where
  tag : Nat
  index : Nat
  pc : Nat
  deriving DecidableEq

def callbacks (s : View) : List Callback :=
  [true,false].flatMap fun init =>
    let tag := if init then 12 else 13
    let array := if init then 25 else 26
    let entries := (Routines.slots s init).indexed.filterMap fun (i,r) =>
      if r == Record.mk r.offset 8 0 r.addend false then some (Callback.mk array i r.addend) else none
    let calls := if decide (Crt.Checked s tag) then
      (Crt.trace s tag).fields.indexed.filterMap fun (i,f) =>
        if (Initializers.jump s f).isNone && decide (Target s.obj f (dest s.obj f)) then
          some (Callback.mk tag i (dest s.obj f)) else none
      else []
    entries ++ calls

def sizes (s : View) (pc : Nat) :=
  let names := (Routines.namesAt s pc).map (·.size)
  let indexed := (directory s.obj).toOption.toList.flatMap fun h =>
    (h.rows.filter (·.span.start == pc)).map (·.span.size)
  (names ++ indexed).eraseDups

def At (s : View) (r : Record) (c : Callback) (n : Nat) (a : Routines.Operation) :=
  Code s.obj s.rows c.pc n ∧ a.target = .owned (offset s r) ∧
    dest s.obj (c.pc+a.site.field) = r.offset ∧ a.Row s r.offset r

instance (s r c n a) : Decidable (At s r c n a) := by unfold At; infer_instance

def InFunctions (l r : View) (x y : Record) (f g : Callback) (n : Nat) :=
  ∃ a ∈ Routines.operations l f.pc n, At l x f n a ∧
    ∃ b ∈ Routines.operations r g.pc n, At r y g n b ∧ a.key = b.key

instance (l r x y f g n) : Decidable (InFunctions l r x y f g n) := by
  unfold InFunctions
  infer_instance

def CommonCallback (l r : View) (x y : Record) :=
  ∃ f ∈ callbacks l, ∃ g ∈ callbacks r, f.tag = g.tag ∧ f.index = g.index ∧
    ∃ n ∈ sizes l f.pc, n ∈ sizes r g.pc ∧ InFunctions l r x y f g n

instance (l r x y) : Decidable (CommonCallback l r x y) := by
  unfold CommonCallback
  infer_instance

def Common (l r : View) (x y : Record) :=
  (∃ u ∈ uses l x, u ∈ uses r y) ∨ CommonCallback l r x y

instance (l r x y) : Decidable (Common l r x y) := by unfold Common; infer_instance

/-- An IE word can serve several different sequences. A change of
relocation kind requires a common, decoded caller. -/
def SameTarget (l r : View) (a b : Record) :=
  owns b = true ∧
    (a.kind = b.kind ∨ ((a.kind = 18 ∨ b.kind = 18) ∧ Common l r a b)) ∧
    offset l a = offset r b ∧ offset l a < (TlsLocal.segment l.obj).memsz

instance (l r a b) : Decidable (SameTarget l r a b) := by unfold SameTarget; infer_instance

def Corresponds (l r : View) (a b : Record) :=
  SameTarget l r a b ∧ ∀ u ∈ uses l a,
    ∃ y ∈ r.rows, u ∈ uses r y ∧ SameTarget l r a y

instance (l r a b) : Decidable (Corresponds l r a b) := by unfold Corresponds; infer_instance

def Covers (a b : List Mixed.Image) :=
  ∀ l ∈ views a, ∃ r ∈ views b, Compatible l r ∧
    ∀ x ∈ l.rows, owns x = true → ∃ y ∈ r.rows, Corresponds l r x y

instance (a b) : Decidable (Covers a b) := by unfold Covers; infer_instance

def Same (a b : List Mixed.Image) := Covers a b ∧ Covers b a

instance (a b) : Decidable (Same a b) := by unfold Same; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.PrivateTls
