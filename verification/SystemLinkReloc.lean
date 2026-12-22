import SystemLinkOptions

/-! What each x86-64 relocation means. The psABI letters are
S the symbol, A the addend, P the field, L the PLT entry, G a GOT slot
and GOT the table. The writer and the checker share only this table. -/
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
  | slotOffset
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
  deriving DecidableEq, Repr

inductive Fit where
  | wrap | signed | unsigned | either
  deriving DecidableEq, Repr

structure Rule where
  value : Value
  width : Nat
  fit : Fit
  deriving DecidableEq, Repr

def rule : Nat → Option Rule
  | 1 => some ⟨.address,8,.wrap⟩            -- 64
  | 2 => some ⟨.relative,4,.signed⟩         -- PC32
  | 3 => some ⟨.slotOffset,4,.signed⟩       -- GOT32
  | 4 => some ⟨.branch,4,.signed⟩           -- PLT32
  | 9 | 41 | 42 | 43 | 46 | 49 =>           -- GOTPCREL and its relaxable forms
    some ⟨.slotRelative .address,4,.signed⟩
  | 10 => some ⟨.address,4,.unsigned⟩       -- 32
  | 11 => some ⟨.address,4,.signed⟩         -- 32S
  | 12 => some ⟨.address,2,.either⟩         -- 16
  | 13 => some ⟨.relative,2,.signed⟩        -- PC16
  | 14 => some ⟨.address,1,.either⟩         -- 8
  | 15 => some ⟨.relative,1,.signed⟩        -- PC8
  | 17 => some ⟨.templateOffset,8,.wrap⟩    -- DTPOFF64
  | 18 => some ⟨.threadOffset,8,.wrap⟩      -- TPOFF64
  | 19 => some ⟨.slotRelative .general,4,.signed⟩       -- TLSGD
  | 20 => some ⟨.slotRelative .module,4,.signed⟩        -- TLSLD
  | 21 => some ⟨.templateOffset,4,.signed⟩  -- DTPOFF32
  | 22 | 44 | 47 | 50 =>                    -- GOTTPOFF and its APX forms
    some ⟨.slotRelative .threadOffset,4,.signed⟩
  | 23 => some ⟨.threadOffset,4,.signed⟩    -- TPOFF32
  | 24 => some ⟨.relative,8,.wrap⟩          -- PC64
  | 25 => some ⟨.fromTable,8,.wrap⟩         -- GOTOFF64
  | 26 => some ⟨.tableRelative,4,.signed⟩   -- GOTPC32
  | 27 | 30 => some ⟨.slotOffset,8,.wrap⟩   -- GOT64, GOTPLT64
  | 28 => some ⟨.slotRelative .address,8,.wrap⟩         -- GOTPCREL64
  | 29 => some ⟨.tableRelative,8,.wrap⟩     -- GOTPC64
  | 31 => some ⟨.branchFromTable,8,.wrap⟩   -- PLTOFF64
  | 32 => some ⟨.size,4,.unsigned⟩          -- SIZE32
  | 33 => some ⟨.size,8,.wrap⟩              -- SIZE64
  | 34 | 45 | 48 | 51 =>                    -- GOTPC32_TLSDESC and its APX forms
    some ⟨.slotRelative .descriptor,4,.signed⟩
  | _ => none

/-- TLSDESC_CALL marks an instruction and changes no bytes. -/
def marker (code : Nat) : Bool := code == 35

/-- Relocations that only make sense for a thread-local symbol. -/
def Value.tls : Value → Bool
  | .slotRelative .address => false
  | .slotRelative _ | .templateOffset | .threadOffset => true
  | _ => false

/-- The addresses that a relocation can mention, as seen by the program
before the loader adds its bias. -/
structure Meaning where
  symbol : Nat
  branch : Nat
  size : Nat
  slot : Slot → Nat
  table : Nat
  template : Nat
  thread : Nat

def Value.compute (m : Meaning) (addend : Int) (field : Nat) : Value → Int
  | .address => m.symbol + addend
  | .relative => m.symbol + addend - field
  | .branch => m.branch + addend - field
  | .slotRelative s => m.slot s + addend - field
  | .slotOffset => m.slot .address + addend - m.table
  | .fromTable => m.symbol + addend - m.table
  | .branchFromTable => m.branch + addend - m.table
  | .tableRelative => m.table + addend - field
  | .size => m.size + addend
  | .templateOffset => m.symbol + addend - m.template
  | .threadOffset => m.symbol + addend - m.thread

def Fit.holds (f : Fit) (width : Nat) (v : Int) : Bool :=
  let n : Int := 2^(8*width)
  match f with
  | .wrap => true
  | .signed => decide (-n ≤ 2*v ∧ 2*v < n)
  | .unsigned => decide (0 ≤ v ∧ v < n)
  | .either => decide (-n ≤ 2*v ∧ v < n)

/-- The unsigned contents of a field. -/
def Rule.word (r : Rule) (v : Int) : Nat := (v % ((2^(8*r.width) : Nat) : Int)).toNat

/-- Sign extending the stored word gives back the value that the
instruction needs, whenever the range check passed. -/
theorem Rule.signed_exact {r : Rule} {v : Int} (kind : r.fit = .signed)
    (fits : r.fit.holds r.width v = true) :
    (if 2 * (r.word v : Int) < (2^(8*r.width) : Nat) then (r.word v : Int)
      else (r.word v : Int) - (2^(8*r.width) : Nat)) = v := by
  rw [kind] at fits
  simp only [Fit.holds,decide_eq_true_eq] at fits
  unfold Rule.word
  have cast : ((2:Int)^(8*r.width)) = ((2^(8*r.width) : Nat) : Int) := by simp
  rw [cast] at fits
  have pos : (0:Int) < ((2^(8*r.width) : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  generalize ((2^(8*r.width) : Nat) : Int) = n at *
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  by_cases h : 0 ≤ v
  · rw [Int.emod_eq_of_lt h (by omega)]
    split <;> omega
  · have e : v % n = v+n := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]
    split <;> omega

end SystemLink
