import SystemLinkOptions
import CoreLinkPatch

/-! How relocations are described for every machine. The psABI letters are
S the symbol, A the addend, P the field, L the PLT entry, G a GOT slot
and GOT the table. The writer and the checker share the tables of rules. -/
namespace SystemLink

/-- The GOT entries that code can ask for. -/
inductive Slot where
  /-- The address of a symbol. -/
  | address
  /-- Its offset from the thread pointer. -/
  | threadOffset
  /-- A module and offset pair for `__tls_get_addr`. -/
  | general
  /-- The pair for this module with offset zero. -/
  | module
  | descriptor
  deriving DecidableEq, Repr, Hashable, Inhabited

def Slot.words : Slot → Nat
  | .address | .threadOffset => 1
  | _ => 2

/-- Page addresses use pages of 4 KiB, whatever the kernel does. Some
machines round to the nearest page, because the low part is signed. -/
inductive Value where
  /-- S + A -/
  | address
  /-- S + A - P -/
  | relative
  /-- L + A - P -/
  | branch
  /-- G + A - P -/
  | slotRelative (s : Slot)
  /-- G + A - GOT -/
  | slotOffset (s : Slot)
  /-- G + A -/
  | slotAddress (s : Slot)
  /-- G less a second symbol, less A -/
  | slotFrom (s : Slot)
  /-- S + A - GOT -/
  | fromTable
  /-- L + A - GOT -/
  | branchFromTable
  /-- GOT + A - P -/
  | tableRelative
  /-- The size of S plus A -/
  | size
  /-- S + A from the start of the TLS template -/
  | templateOffset
  /-- S + A from the thread pointer -/
  | threadOffset
  /-- S + A less a second symbol -/
  | difference
  /-- Page(S + A) - Page(P) -/
  | pageRelative (round : Nat)
  /-- S + A, where only the position in a page counts -/
  | pageOffset
  /-- Page(G + A) - Page(P) -/
  | slotPage (s : Slot) (round : Nat)
  /-- G + A, where only the position in a page counts -/
  | slotLow (s : Slot)
  /-- G + A - Page(GOT) -/
  | slotTable (s : Slot)
  /-- What remains of S + A - P for a third and fourth instruction,
  `back` bytes after the one with the page. See `beyond`. -/
  | pageRest (back : Nat)
  | slotRest (s : Slot) (back : Nat)
  deriving DecidableEq, Repr

export CoreLink.Patch (Fit)

/-- `count` bits of the value, from bit `from_`, which go to bit `to` of
the field. A bias rounds the value for a signed part below. -/
structure Part where
  from_ : Nat
  count : Nat
  to : Nat
  bias : Nat := 0
  deriving DecidableEq, Repr

/-- How the bits of a value change before they are stored. Long Thumb branches
invert bits 22 and 23 unless they equal the sign, and one that switches to
the ARM set counts from the last multiple of four. -/
inductive Shape where
  | plain | thumb | thumbWord
  /-- A negative value has all its bits inverted, as SPARC wants. -/
  | magnitude
  /-- The low ten bits of the value and then this number. -/
  | lowPlus (more : Nat)
  deriving DecidableEq, Repr

structure Rule where
  value : Value
  /-- Bytes in the field. -/
  width : Nat
  fit : Fit
  /-- The number of bits that the value must fit in, once `bias` has been
  added, and the number that must divide it. -/
  bits : Nat
  bias : Nat := 0
  scale : Nat := 1
  /-- Where the bits go. The rest of the field stays as it is. -/
  parts : List Part
  shape : Shape := .plain
  deriving DecidableEq, Repr

/-- A field that holds nothing but the value. -/
def Rule.whole (value : Value) (width : Nat) (fit : Fit) : Rule :=
  {value, width, fit, bits := 8*width, parts := [⟨0,8*width,0,0⟩]}

/-- The field is a pointer: an address and nothing else. -/
def Rule.pointer (r : Rule) (word : Nat) : Bool := r.value == .address && r.width == word && r.parts == [⟨0,8*word,0,0⟩]

/-- Relocations that only make sense for a thread-local symbol. -/
def Value.tls : Value → Bool
  | .slotRelative s | .slotOffset s | .slotAddress s | .slotFrom s | .slotPage s _ | .slotLow s | .slotTable s | .slotRest s _ => s != .address
  | .templateOffset | .threadOffset => true
  | _ => false

/-- The GOT entry that a relocation needs. -/
def Value.slot : Value → Option Slot
  | .slotRelative s | .slotOffset s | .slotAddress s | .slotFrom s | .slotPage s _ | .slotLow s | .slotTable s | .slotRest s _ => some s
  | _ => none

/-- Distances between the code and a symbol, which survive a move of both. -/
def Value.distance : Value → Bool
  | .relative | .fromTable | .pageRelative _ | .pageOffset | .pageRest _ => true
  | _ => false

/-- The addresses that a relocation can mention, as seen by the program
before the loader adds its bias. -/
structure Meaning where
  symbol : Nat
  branch : Nat
  size : Nat
  slot : Slot → Nat
  table : Nat
  /-- The address that offsets in the TLS block count from. -/
  template : Nat
  thread : Nat
  /-- The symbol subtracted from the first. -/
  less : Nat

def page (n : Int) : Int := n/4096*4096

/-- Reading the low `n` bits of a number as signed. -/
def signExtend (n : Nat) (v : Int) : Int := (v+2^(n-1)) % 2^n - 2^(n-1)

/-- LoongArch reaches any address with four instructions. The first adds a
page distance of 32 bits, and the second loads a signed low part, whose
sign fills 32 bits. This is the multiple of 2^32 still missing. -/
def beyond (target code : Int) : Int :=
  target - (page code + signExtend 32 (page (target+0x800) - page code)) - signExtend 12 target % 2^32

def Value.compute (m : Meaning) (addend : Int) (field : Nat) : Value → Int
  | .address | .pageOffset => m.symbol + addend
  | .relative => m.symbol + addend - field
  | .branch => m.branch + addend - field
  | .slotRelative s => m.slot s + addend - field
  | .slotOffset s => m.slot s + addend - m.table
  | .slotAddress s => m.slot s + addend
  | .slotFrom s => m.slot s - m.less - addend
  | .fromTable => m.symbol + addend - m.table
  | .branchFromTable => m.branch + addend - m.table
  | .tableRelative => m.table + addend - field
  | .size => m.size + addend
  | .templateOffset => m.symbol + addend - m.template
  | .threadOffset => m.symbol + addend - m.thread
  | .difference => m.symbol + addend - m.less
  | .pageRelative round => page (m.symbol + addend + round) - page field
  | .slotPage s round => page (m.slot s + addend + round) - page field
  | .slotLow s => m.slot s + addend
  | .slotTable s => m.slot s + addend - page m.table
  | .pageRest back => beyond (m.symbol + addend) ((field : Int) - back)
  | .slotRest s back => beyond (m.slot s + addend) ((field : Int) - back)

/-- Address arithmetic wraps at the size of an address, usually 64 bits. A sum stands for the number that
the instruction sees: a kernel's addresses are small negative ones. -/
def reduce (f : Fit) (v : Int) (word := 8) : Int :=
  match f with
  | .wrap => v
  | .unsigned => v % 2^(8*word)
  | .signed | .either => (v+2^(8*word-1)) % 2^(8*word) - 2^(8*word-1)

theorem reduce_exact (f : Fit) (v : Int) (word : Nat) : reduce f v word % 2^(8*word) = v % 2^(8*word) := by
  cases f <;> simp only [reduce] <;>
    first
    | rfl
    | exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
    | (rw [Int.sub_emod,Int.emod_emod_of_dvd _ (Int.dvd_refl _),← Int.sub_emod]; congr 1; omega)

def Rule.holds (r : Rule) (v : Int) : Bool := r.fit.within r.bits (v+r.bias) && v % r.scale == 0

/-- Doing this twice gives the value back. -/
def swapSigns (v : Int) : Int :=
  let bit := fun (i : Nat) => v / 2^i % 2
  let new := fun (i : Nat) => (1+bit i+bit 24) % 2
  v + (new 23 - bit 23)*2^23 + (new 22 - bit 22)*2^22

def Shape.apply (s : Shape) (v : Int) : Int :=
  match s with
  | .plain => v
  | .thumb => swapSigns v
  | .thumbWord => swapSigns ((v+3)/4*4)
  | .magnitude => if v < 0 then -v-1 else v
  | .lowPlus n => v%1024 + n

/-- The bits that this part takes from a value. -/
def Part.take (p : Part) (v : Int) : Nat := ((v+p.bias) / 2^p.from_ % 2^p.count).toNat

/-- The bits that this part finds in a field. -/
def Part.read (p : Part) (word : Nat) : Nat := word / 2^p.to % 2^p.count

def Part.erase (p : Part) (word : Nat) : Nat := word - p.read word * 2^p.to

/-- The field with all relocated bits cleared. -/
def Rule.erase (r : Rule) (word : Nat) : Nat := r.parts.foldl (fun w p => p.erase w) word

/-- The field with the value in place of its old bits. -/
def Rule.insert (r : Rule) (word : Nat) (v : Int) : Nat :=
  r.parts.foldl (fun w p => p.erase w + p.take (r.shape.apply v) * 2^p.to) word

/-- The value whose bits are in the field, read as signed. -/
def Rule.implicit (r : Rule) (word : Nat) : Int :=
  let v := r.parts.foldl (fun v p => v + p.read word * 2^p.from_) (0 : Nat)
  signExtend r.bits (r.shape.apply v)

/-- Every part of the field holds its bits of the value. -/
def Rule.shows (r : Rule) (word : Nat) (v : Int) : Bool := r.parts.all fun p => p.read word == p.take (r.shape.apply v)

/-- A field without instruction bits holds the value itself. -/
theorem Rule.whole_shows {value : Value} {width word : Nat} {fit : Fit} {v : Int} (small : word < 2^(8*width))
    (ok : (Rule.whole value width fit).shows word v = true) : (word : Int) = v % 2^(8*width) := by
  simp only [Rule.whole,Rule.shows,Shape.apply,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq,Part.read,Part.take,
    Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt small] at ok
  rw [ok]
  have pos : (0:Int) < 2^(8*width) := Int.pow_pos (by decide)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by simpa using Int.ne_of_gt pos))]
  simp

/-- Sign extending the stored bits gives back the value that the
instruction needs, whenever the range check passed. -/
theorem signed_exact {bits : Nat} {v : Int} (some_ : 0 < bits) (fits : CoreLink.Patch.Fit.signed.within bits v = true) :
    signExtend bits (v % 2^bits) = v := by
  simp only [CoreLink.Patch.Fit.within,decide_eq_true_eq] at fits
  unfold signExtend
  obtain ⟨n,rfl⟩ : ∃ n, bits = n+1 := ⟨bits-1,by omega⟩
  have double : (2:Int)^(n+1) = 2*2^n := by rw [Int.pow_succ]; omega
  have pos : (0:Int) < 2^n := Int.pow_pos (by decide)
  simp only [Nat.add_sub_cancel]
  rw [double] at fits ⊢
  generalize (2:Int)^n = k at *
  rw [Int.emod_add_emod,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end SystemLink
