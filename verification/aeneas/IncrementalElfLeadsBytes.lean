import LinkRepairMir

/-! Read a direct x86-64 call from the four bytes of its displacement.
Offsets are relative to the beginning of the caller section. -/
namespace IncrementalElfLeads
open LinkLayout

def field (bytes : List Nat) (i : Nat) := (bytes.drop i).take 4

def destination (base i : Nat) (bytes : List Nat) : Option Nat :=
  let bs := field bytes i
  let x : Int := Relr.value bs
  let d := if x < 2147483648 then x else x - 4294967296
  if bs.length = 4 then some ((((base + i + 4 : Nat) : Int) + d) % modulus).toNat else none

def delta (base i body : Nat) : Int :=
  (((body : Int) + -4) % modulus - ((base : Int) + i) % modulus) % modulus

def encoded (z : Int) := Relr.octets 4 (z % 4294967296).toNat

theorem read_call {base i body : Nat} {bytes : List Nat} (small : body < 2^64)
    (fits : LinkRepair.Mir.fitsSigned (delta base i body) = true)
    (value : field bytes i = encoded (delta base i body)) :
    destination base i bytes = some body := by
  have size (z : Int) : (encoded z).length = 4 := rfl
  have decode (z : Int) : Relr.value (encoded z) = (z % 4294967296).toNat :=
    Relr.octetsValue 4 _ (by omega)
  unfold destination
  rw [value]
  simp only [size,decode,ite_true,Option.some.injEq]
  unfold LinkRepair.Mir.fitsSigned signed64 at fits
  simp only [decide_eq_true_eq] at fits
  unfold delta modulus at *
  split at fits <;> split <;> omega

theorem stored (bytes : List Nat) {i : Nat} (room : i + 4 ≤ bytes.length) (z : Int) :
    field (bytes.take i ++ encoded z ++ bytes.drop (i+4)) i = encoded z := by
  have len : (bytes.take i).length = i := by simp; omega
  rw [field,List.append_assoc,List.drop_left' len,List.take_left' (show (encoded z).length = 4 from rfl)]

theorem earlier (bytes : List Nat) {i j : Nat} (room : j + 4 ≤ bytes.length) (apart : i + 4 ≤ j)
    (z : Int) : field (bytes.take j ++ encoded z ++ bytes.drop (j+4)) i = field bytes i := by
  have len : (bytes.take j).length = j := by simp; omega
  unfold field
  rw [List.append_assoc,List.take_drop,List.take_append_of_le_length (by omega),
      List.take_take,Nat.min_eq_left (by omega),← List.take_drop]
end IncrementalElfLeads
