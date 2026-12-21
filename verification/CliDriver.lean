import CliGroups

/-! Driver selection on a shared subset of the GNU and ELF grammars.
This decision takes the program and Darwin marker result as inputs.
CliStartupRefines derives the marker result from the same argv as the
emulation and quoting scans. -/
namespace CliDriver

inductive Origin where
  | native | bfd | ld | elf | macho | coff
  deriving DecidableEq, Repr

inductive Grammar where
  | native | bfd | ld | gnuPe | elf | mingw | macho | coff
  deriving DecidableEq, Repr

inductive Target where
  | other | pe | pe32 | pe64
  deriving DecidableEq, Repr

def Target.isPe (t : Target) := t != .other

def grammar (origin : Origin) (pe darwin : Bool) : Grammar :=
  match origin with
  | .macho => .macho
  | .coff => .coff
  | .elf => if pe then .mingw else .elf
  | .native => if pe then .gnuPe else .native
  | .bfd => if pe then .gnuPe else .bfd
  | .ld => if pe then .gnuPe else if darwin then .macho else .ld

theorem darwin_only_ld (o : Origin) (pe : Bool) (h : o ≠ .ld ∨ pe = true) :
    grammar o pe true = grammar o pe false := by
  cases o <;> cases pe <;> first | rfl | simp at h

def llvm : Grammar → Bool
  | .elf | .mingw | .coff | .macho => true
  | _ => false

def elfSyntax (g : Grammar) := g == .elf || g == .mingw

def lldSemantics (g : Grammar) (bfdAlias : Bool) :=
  g == .native || g == .ld || g == .mingw || (g == .elf && !bfdAlias)

inductive Search where
  | before | first | parsed
  deriving DecidableEq, Repr

def search (g : Grammar) : Search :=
  if elfSyntax g then .before
  else if g == .native || g == .ld then .first
  else .parsed

def table (g : Grammar) (t : Target) : Option Bool :=
  if g != .gnuPe then none
  else if t == .pe32 then some true else if t == .pe64 then some false else none

def target (gnu : Bool) (name : String) : Target :=
  match (if gnu && name.startsWith "gld" then (name.drop 3).toString else name) with
  | "i386pe" => .pe32
  | "i386pep" => .pe64
  | "arm64pe" | "arm64ecpe" | "thumb2pe" => .pe
  | _ => .other

def fallback (front : Bool) (env : Option String) : Target :=
  let configured := env.map (target true) |>.getD .other
  if front && !configured.isPe then .pe else configured

/-- The five explicit prefixes, the implicit octal prefix and decimal.
A lone zero still has a digit. Uppercase O is not a recognized prefix. -/
def radix : List Nat → Nat × List Nat
  | a :: b :: bs =>
    if a ≠ 48 then (10, a :: b :: bs)
    else if b = 120 ∨ b = 88 then (16, bs)
    else if b = 98 ∨ b = 66 then (2, bs)
    else if b = 111 then (8, bs)
    else (8, b :: bs)
  | bs => (10, bs)

def decimal (b : Nat) := decide (48 ≤ b ∧ b ≤ 57)

def digit (base b : Nat) : Bool :=
  decimal b || (base == 16 && decide (65 ≤ b ∧ b ≤ 70 ∨ 97 ≤ b ∧ b ≤ 102))

/-- An optional count includes malformed octal/binary digits. Validation
happens after the scanner has assigned the numeric-looking word. -/
def numericBytes (bs : List Nat) : Bool :=
  let (base, digits) := radix bs
  !digits.isEmpty && digits.all (digit base)

def bytes (s : String) := s.toByteArray.toList.map UInt8.toNat

def numeric (s : String) : Bool := numericBytes (bytes s)

def smallData (s : String) : Bool := (bytes s).head?.any decimal

/-- Canonical -m, -o, -L, --threads, -threads and zero-arity words,
plus -G for the GNU and native drivers. -/
def arity (elf : Bool) (w : String) (next : Option String) : Nat :=
  if w == "-m" || w == "-L" || w == "-o" then 1
  else if w == "--threads" && (elf || next.any numeric) then 1
  else if !elf && w == "-threads" && next.any numeric then 1
  else if !elf && w == "-G" && next.any smallData then 1
  else 0

def selector (elf : Bool) (g : CliGroups.Group) : Option (Option String) :=
  if g.head == "-m" then some g.values.head?
  else if !elf && g.head.startsWith "-m" then some (some (g.head.drop 2).toString)
  else none

/-- On the shared fragment switching PE on or off preserves group boundaries.
LLVM takes the first selector. GNU takes the last, even a missing one. -/
def winner (elf : Bool) (words : List String) : Option String :=
  let selections := (CliGroups.split (arity elf) words).options.filterMap (selector elf)
  (if elf then selections.head? else selections.getLast?).join

theorem owned (elf : Bool) (w : String) (h : w = "-o" ∨ w = "-L") (value : String)
    (rest : List String) : winner elf (w :: value :: rest) = winner elf rest := by
  have step := CliGroups.owned (arity elf) w [value] rest
    (by rcases h with rfl | rfl <;> decide) (by rcases h with rfl | rfl <;> rfl)
  change CliGroups.split _ (w :: value :: rest) = _ at step
  unfold winner
  rw [step]
  have o : "-o".startsWith "-m" = false := by decide +kernel
  have l : "-L".startsWith "-m" = false := by decide +kernel
  have skip : selector elf ⟨w, [value]⟩ = none := by
    rcases h with rfl | rfl <;> simp [selector, o, l]
  simp only [List.filterMap_cons, skip]

theorem stop (elf : Bool) (ws : List String) : winner elf ("--" :: ws) = none := by
  unfold winner
  rw [CliGroups.stop]
  cases elf <;> rfl

theorem first_elf (value : String) (rest : List String) :
    winner true ("-m" :: value :: rest) = some value := by
  unfold winner
  rw [CliGroups.split, ite_eq_right (by decide)]
  rfl

theorem last_gnu (value : String) (rest : List String) :
    winner false ("-m" :: value :: rest) =
      match (CliGroups.split (arity false) rest).options.filterMap (selector false) with
      | [] => some value
      | x :: xs => (x :: xs).getLast?.join := by
  unfold winner
  rw [CliGroups.split, ite_eq_right (by decide)]
  change (some value :: (CliGroups.split (arity false) rest).options.filterMap
    (selector false)).getLast?.join = _
  cases (CliGroups.split (arity false) rest).options.filterMap (selector false) <;> rfl

def resolve (o : Origin) (front : Bool) (env : Option String) (words : List String) : Target :=
  match winner (o == .elf) words with
  | none => fallback front env
  | some name => target (o == .bfd || o == .ld) name

theorem overrides (o : Origin) (front : Bool) (env : Option String) (words : List String)
    (name : String) (h : winner (o == .elf) words = some name) :
    resolve o front env words = target (o == .bfd || o == .ld) name := by
  simp [resolve, h]

end CliDriver
