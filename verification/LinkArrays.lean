import LinkReserved

/-! Static x86-64 function pointer arrays. Initialization priorities
are decimal numbers. GCC can pad the same value that Clang emits
without leading zeroes. Ordinary entries follow numbered entries. -/
namespace LinkArrays
open LinkReserved

inductive Family where
  | preinit | init | fini
  deriving DecidableEq

def Family.name : Family → List Nat
  | .preinit => ascii ".preinit_array"
  | .init => ascii ".init_array"
  | .fini => ascii ".fini_array"

def Family.kind : Family → Nat
  | .preinit => 16
  | .init => 14
  | .fini => 15

def Family.rank : Family → Nat
  | .preinit => 0
  | .init => 1
  | .fini => 2

def Family.marker (k : Family) (stop : Bool) :=
  ascii "__" ++ k.name.tail ++ ascii (if stop then "_end" else "_start")

def boundary (name : List Nat) :=
  [Family.preinit,.init,.fini].any fun k => name == k.marker false || name == k.marker true

def isArray (kind : Nat) := kind == 14 || kind == 15 || kind == 16

def suffix (xs : List Nat) : Option Nat := do
  guard (!xs.isEmpty && xs.length ≤ 5 && xs.all fun c => '0'.toNat ≤ c && c ≤ '9'.toNat)
  let n := xs.foldl (fun x c => x * 10 + (c-'0'.toNat)) 0
  guard (n ≤ 65535)
  return n

def modern (name : List Nat) : Option (Family × Nat) := do
  -- Avoid scanning the entire names of ordinary sections during grouping.
  guard (name.head? == some '.'.toNat && (ascii "pif").contains (name[1]?.getD 0))
  [Family.preinit,.init,.fini].findSome? fun k => do
    if name == k.name then return (k,65536)
    guard (k != .preinit && (k.name ++ ['.'.toNat]).isPrefixOf name)
    return (k,← suffix (name.drop (k.name.length+1)))

/-- Legacy lists count down from 65535. Preserve the special last
position of unnumbered lists, after all explicit priorities. -/
def legacy (name : List Nat) : Option (Family × Nat) := do
  guard (name.head? == some '.'.toNat && (ascii "cd").contains (name[1]?.getD 0))
  [(Family.init,ascii ".ctors"),(.fini,ascii ".dtors")].findSome? fun (k,base) => do
    if name == base then return (k,65536)
    guard ((base ++ ['.'.toNat]).isPrefixOf name)
    return (k,65535 - (← suffix (name.drop (base.length+1))))

def classify (name : List Nat) := modern name <|> legacy name

def family (name : List Nat) := (classify name).map Prod.fst
def rename (name : List Nat) := (family name).map Family.name
def canonical (name : List Nat) := (rename name).getD name

def order (name : List Nat) :=
  match classify name with
  | none => 3*65537
  | some (k,n) => k.rank*65537+n

theorem clean (name : List Nat) : ∀ n ∈ rename name, 0 ∉ n := by
  intro n m
  obtain ⟨k,_,rfl⟩ := Option.map_eq_some_iff.mp (show (family name).map Family.name = some n from m)
  cases k <;> decide

def initialized (kind : Nat) : Prop :=
  kind = 1 ∨ kind = 7 ∨ kind = 14 ∨ kind = 15 ∨ kind = 16

/-- The array must have its own ELF kind and contain whole ELF64
pointers. ELF producers use either 0 or 8 for sh_entsize. -/
def valid (name : List Nat) (kind flags size stride alignment : Nat) :=
  isArray kind && (legacy name).isNone && (family name).any (·.kind == kind) && flags &&& 0x10000087 == 3 &&
    size % 8 == 0 && (stride == 0 || stride == 8) && alignment ≤ 8

def code (k : Option Family) := (k.map Family.kind).getD 1

theorem ordinary_or_array (k : Option Family) : code k ≠ 2 := by
  cases k with
  | none => decide
  | some f => cases f <;> decide

end LinkArrays
