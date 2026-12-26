import SystemLinkRules

/-! The arithmetic premise of a direct x86-64 PC32 write. All addresses
are virtual addresses. The source interval must contain the entire field,
while a definition may denote the end of its contribution. -/
namespace LinkReference.Equivalence.DriverSignedDisp
open SystemLink CoreLink.Patch

abbrev pc : Rule := .whole .relative 4 .signed

theorem lookup : Machine.x86.rule 2 = some pc := rfl

/-- Budget each direction separately, allowing different source and target
contributions. The last possible P is four bytes before the source end. -/
structure LayoutBounds (src size dst extent : Nat) (lo hi : Int) : Prop where
  backward : (src : Int) + size - 4 ≤ dst + lo + 2^31
  forward : (dst : Int) + extent + hi < src + (2 : Int)^31

/-- This supplies the raw reach premise of the translated section applier,
before any machine-word reduction. -/
theorem reach {src size dst extent off sym : Nat} {lo hi a : Int}
    (layout : LayoutBounds src size dst extent lo hi)
    (field : off + 4 ≤ size) (definition : sym ≤ extent) (addend : lo ≤ a ∧ a ≤ hi) :
    let x := ((dst + sym : Nat) : Int) + a - (src + off : Nat)
    (-2^31) ≤ x ∧ x < 2^31 := by
  obtain ⟨back,front⟩ := layout
  dsimp
  omega

/-- The two endpoint tests are sharp for the full rectangle of offsets
and addends. Nonempty intervals ensure both extremal rows exist. -/
theorem uniform {src size dst extent : Nat} {lo hi : Int}
    (room : 4 ≤ size) (ordered : lo ≤ hi) :
    LayoutBounds src size dst extent lo hi ↔
      ∀ (off sym : Nat) (a : Int), off + 4 ≤ size → sym ≤ extent → lo ≤ a ∧ a ≤ hi →
        let x := ((dst + sym : Nat) : Int) + a - (src + off : Nat)
        (-2^31) ≤ x ∧ x < 2^31 := by
  constructor
  · exact fun layout _ _ _ => reach layout
  · intro all
    have back := (all (size-4) 0 lo (by omega) (Nat.zero_le _) ⟨Int.le_refl _,ordered⟩).1
    have front := (all 0 extent hi room (Nat.le_refl _) ⟨ordered,Int.le_refl _⟩).2
    constructor <;> omega

/-- A single bounded image suffices even if the two contributions are
placed in either order. -/
theorem inImage {base span src size dst extent : Nat} {lo hi : Int}
    (source : base ≤ src ∧ src + size ≤ base + span)
    (target : base ≤ dst ∧ dst + extent ≤ base + span)
    (back : (span : Int) - 4 - lo ≤ 2^31) (front : (span : Int) + hi < 2^31) :
    LayoutBounds src size dst extent lo hi := by
  constructor <;> omega

/-- The wide premise excludes aliasing a large displacement by wrapping
modulo 2^64. Within it the writer accepts exactly the signed 32-bit range. -/
theorem checked {x : Int} (wide : -2^63 ≤ x ∧ x < 2^63) :
    reduce .signed x 8 = x ∧
    (pc.holds (reduce .signed x 8) = true ↔ -2^31 ≤ x ∧ x < 2^31) := by
  have eq : reduce .signed x 8 = x := by
    change (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 = x
    omega
  refine ⟨eq,?_⟩
  rw [eq]
  change (decide (-(4294967296 : Int) ≤ 2*(x+0) ∧ 2*(x+0) < 4294967296) &&
    x % 1 == 0) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

private theorem oldWord (b : ByteArray) (p : Nat) : Machine.x86.read b p 4 < 2^32 := by
  have small (i : Nat) : Relr.Elf.bytes b i < 256 := by
    unfold Relr.Elf.bytes
    split
    · exact (b.get i (by assumption)).toNat_lt_size
    · decide
  let byte := Relr.Elf.bytes b
  change Relr.value [byte p,byte (p+1),byte (p+2),byte (p+3)] < 2^32
  simp only [Relr.value,byte]
  have := small p
  have := small (p+1)
  have := small (p+2)
  have := small (p+3)
  omega

theorem insert (b : ByteArray) (p : Nat) (x : Int) :
    pc.insert (Machine.x86.read b p 4) x = word 4 x := by
  have small := oldWord b p
  change _ < 2^(8*4) at small
  simp only [pc,Rule.whole,Rule.insert,Shape.apply,List.foldl_cons,List.foldl_nil,
    Part.erase,Part.read,Part.take,Nat.pow_zero,Nat.div_one,Nat.mul_one,Nat.mod_eq_of_lt small,
    Nat.sub_self,Nat.zero_add,word]
  simp

/-- Decode the four bytes supplied to put, including negative values. -/
theorem readStore (v : Nat) (small : v < 2^32) :
    Machine.x86.read (Machine.x86.store 4 v) 0 4 = v := by
  change v.toUInt8.toNat + 256 * ((v/256).toUInt8.toNat + 256 *
    ((v/256/256).toUInt8.toNat + 256 * ((v/256/256/256).toUInt8.toNat + 256 * 0))) = v
  simp only [Nat.toUInt8,UInt8.toNat_ofNat']
  omega

/-- The exact expression passed to put in SystemLinkWrite. -/
def payload (m : Machine) (rule : Rule) (b : ByteArray) (p : Nat) (x : Int) : ByteArray :=
  m.store rule.width (rule.insert (m.read b p rule.width) x)

theorem encode {x : Int} (range : -2^31 ≤ x ∧ x < 2^31) (b : ByteArray) (p : Nat) :
    reduce .signed x 8 = x ∧ pc.holds (reduce .signed x 8) = true ∧
    payload .x86 pc b p (reduce .signed x 8) = Machine.x86.store 4 (word 4 x) ∧
    signExtend 32 (Machine.x86.read (payload .x86 pc b p (reduce .signed x 8)) 0 4) = x := by
  obtain ⟨eq,iff⟩ := checked (x := x) (by omega)
  refine ⟨eq,iff.mpr range,?_⟩
  have bytes : payload .x86 pc b p (reduce .signed x 8) = Machine.x86.store 4 (word 4 x) := by
    rw [eq]
    exact congrArg (Machine.x86.store 4) (insert b p x)
  refine ⟨bytes,?_⟩
  rw [bytes,readStore _ (by change (x % 4294967296).toNat < 4294967296; omega)]
  change signExtend 32 ((x % 4294967296).toNat : Int) = x
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  apply SystemLink.signed_exact (by decide : 0 < 32)
  change decide (-(4294967296 : Int) ≤ 2*x ∧ 2*x < 4294967296) = true
  exact decide_eq_true (by omega)

#print axioms reach
#print axioms uniform
#print axioms inImage
#print axioms encode
end LinkReference.Equivalence.DriverSignedDisp
