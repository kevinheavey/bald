import RelrLayout
import RelrEncode

/-! Settlement from the ELF architecture through the exact table a caller sees.
The allocation bound is Rust's isize::MAX bytes on the 64-bit host. -/
open Aeneas Aeneas.Std Result layout layout.bald_elf_types bald_elf_relr
namespace Relr.Extracted
open History

/-- The ELF class of each supported target, independently of Rust's is_32bit. -/
def elfClass : Arch → WordSize
  | .X86 | .X32 | .Riscv32 | .Sh4 | .Arm | .LoongArch32 | .M68k
  | .ArmBe | .Riscv32Be | .Sh4Be | .Ppc32 => .Four
  | .X86_64 | .Aarch64 | .Riscv64 | .S390x | .LoongArch64 | .Ppc64
  | .Ppc64V1 | .Sparc64 | .Aarch64Be | .Riscv64Be | .Ppc64Be | .Amdgpu => .Eight

theorem entryWidth (arch : Arch) :
    EntrySize.of arch = ok (wordBytes (elfClass arch)) := by
  cases arch <;> simp [EntrySize.of, Arch.word_size, Arch.is_32bit, elfClass, wordBytes]

private abbrev Table := alloc.vec.Vec Std.U64

def settleFor (arch : Arch) (hint : Std.U64) (table : Option (ReservedTable Table))
    (fit : Bool) := do
  let size ← EntrySize.of arch
  actual hint table size fit

/-- Removing the section leaves the prior reservation intact, even if
another table still needs a retry. -/
theorem settleAbsent (arch : Arch) (prior : Std.U64) (fit : Bool) :
    settleFor arch prior none fit =
      ok (if fit then RelrPass.Ready none else RelrPass.Retry, prior) := by
  simp [settleFor, entryWidth, absent]

/-- X68. State readiness in whole slots, independently of the checked
multiplication in the implementation. On success the entire vector survives. -/
theorem settleReservation (arch : Arch) (prior available : Std.U64) (v : Table) (fit : Bool)
    (lengthBound : v.val.length ≤ (2^63 - 1) / 8) :
    let width := (wordBytes (elfClass arch)).val
    ∃ h : Std.U64, h.val = max available.val (v.val.length * width) ∧
      (available.val % width = 0 → h.val % width = 0) ∧
      (prior.val ≤ available.val → prior.val ≤ h.val) ∧
      settleFor arch prior (some ⟨available, v⟩) fit =
        ok (if fit ∧ v.val.length ≤ available.val / width then
            RelrPass.Ready (some v) else RelrPass.Retry, h) := by
  let w := wordBytes (elfClass arch)
  have width : w.val = 4 ∨ w.val = 8 := by
    unfold w
    cases elfClass arch <;> decide
  have positive : 0 < w.val := by omega
  have bound : v.val.length * w.val < 2^64 := by
    rcases width with hw | hw <;> rw [hw] <;> omega
  obtain ⟨h, amount, pass⟩ := settleTable prior available w v fit bound positive
  refine ⟨h, amount, ?_, ?_, ?_⟩
  · intro aligned
    rw [amount, Nat.max_def]
    split
    · exact Nat.mul_mod_left _ _
    · exact aligned
  · intro le
    rw [amount]
    exact le.trans (le_max_left _ _)
  · simp [settleFor, entryWidth]
    rw [pass]
    have same : v.val.length * w.val ≤ available.val ∧ fit ↔
        fit ∧ v.val.length ≤ available.val / w.val := by
      rw [Nat.le_div_iff_mul_le positive, and_comm]
    simp only [same]
    rfl

/-- The pair tests first reserve exactly the borrowed encoding, independently
of any padding supplied to the writer. The unreachable arm is never taken. -/
theorem borrowedTable (arch : Arch) (words : Slice Std.U64)
    (lengthBound : words.val.length ≤ (2^63 - 1) / 8) :
    layout.borrowed arch words = ok (some words) := by
  let w := wordBytes (elfClass arch)
  let n := UScalar.cast .U64 words.len
  have width : w.val = 4 ∨ w.val = 8 := by
    unfold w
    cases elfClass arch <;> decide
  have bound : words.val.length * w.val < 2^64 := by
    rcases width with hw | hw <;> rw [hw] <;> omega
  have len : n.val = words.val.length := by
    unfold n
    rw [UScalar.cast_val_eq]
    simp
    omega
  let bytes := Std.U64.wrapping_mul w n
  obtain ⟨mul, amount⟩ := byteProduct w n (by rw [len, Nat.mul_comm]; exact bound)
  change (w * n : Result Std.U64) = ok bytes at mul
  change bytes.val = w.val * n.val at amount
  rw [len, Nat.mul_comm] at amount
  obtain ⟨h, _, pass⟩ := settlePayload (core.convert.AsRefShared (core.convert.AsRefSlice _))
    words words rfl 0#u64 bytes w true bound (by omega)
  rw [ite_eq_left ⟨amount.ge, rfl⟩] at pass
  have cast : lift (UScalar.cast .U64 words.len) = ok n := rfl
  have pureMul : lift (Std.U64.wrapping_mul w n) = ok bytes := rfl
  simp only [layout.borrowed, entryWidth, EntrySize.bytes, cast, bind_ok]
  rw [show wordBytes (elfClass arch) = w from rfl]
  simp [*]

/-- The allocation limit is attainable in the model without materializing a
large vector. This is an exact fit on ELF64 and leaves spare room on ELF32. -/
theorem maximumTable (arch : Arch) (host : System.Platform.numBits = 64) :
    let bytes := 0x7ffffffffffffff8#u64
    ∃ v : Table, v.val.length = (2^63 - 1) / 8 ∧
      settleFor arch 0#u64 (some ⟨bytes, v⟩) true = ok (.Ready (some v), bytes) := by
  intro bytes
  let n : Nat := (2^63 - 1) / 8
  have limit : n ≤ Std.Usize.max := by
    rw [Std.Usize.max_def, Std.Usize.numBits_def, UScalarTy.numBits, host]
    decide
  let v := alloc.vec.Vec.from (List.replicate n 0#u64) (by simpa using limit)
  have len : v.val.length = n := by simp [v]
  obtain ⟨h, amount, _, _, pass⟩ := settleReservation arch 0#u64 bytes v true len.le
  have fits : v.val.length * (wordBytes (elfClass arch)).val ≤ bytes.val := by
    rw [len]
    cases elfClass arch <;> decide
  have positive : 0 < (wordBytes (elfClass arch)).val := by cases elfClass arch <;> decide
  have eq : h = bytes := UScalar.eq_of_val_eq (by rw [amount, Nat.max_eq_left fits])
  rw [ite_eq_left ⟨rfl, (Nat.le_div_iff_mul_le positive).mpr fits⟩, eq] at pass
  exact ⟨v, len, pass⟩

/-- X05. A retry carries no payload into an empty or a removed section.
A removed section retains the previous hint, even if it was nonzero. -/
theorem emptyAfterRetry (arch : Arch) (prior available : Std.U64) (v : Table)
    (lengthBound : v.val.length ≤ (2^63 - 1) / 8) (active : Bool) :
    let empty := alloc.vec.Vec.new Std.U64
    ∃ h, settleFor arch prior (some ⟨available, v⟩) false = ok (.Retry, h) ∧
      settleFor arch h (if active then some ⟨available, empty⟩ else none) true =
        ok (.Ready (if active then some empty else none), if active then available else h) := by
  obtain ⟨h, _, _, _, first⟩ := settleReservation arch prior available v false lengthBound
  refine ⟨h, by simpa using first, ?_⟩
  cases active with
  | false => simp [settleAbsent]
  | true =>
    obtain ⟨k, amount, _, _, next⟩ :=
      settleReservation arch h available (alloc.vec.Vec.new Std.U64) true (by simp [alloc.vec.Vec.new])
    have eq : k = available := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.new] using amount)
    simpa [alloc.vec.Vec.new, eq] using next

def pairOrder (a b : Nat) := if a = b then [a] else [min a b, max a b]

theorem orderedPair (a b : Nat) : canonical [a,b] = pairOrder a b := by
  change (if a < b then [a,b] else if a = b then [b] else [b,a]) = _
  unfold pairOrder
  split <;> split <;> simp <;> omega

private theorem singleSlot (n cursor i : Nat) (h : i < n) :
    window 8 n cursor [cursor + 8 * i] = (2 ^ i, []) := by
  induction n generalizing cursor i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases n <;> simp [window]
    | succ i =>
      have next := ih (cursor + 8) i (by omega)
      rw [show cursor + 8 * (i + 1) = cursor + 8 + 8 * i by omega]
      have miss : cursor + 8 + 8 * i ≠ cursor := by omega
      rw [window]
      simp [miss, next, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2]

private theorem bitmapPair (base i : Nat) (h : i < 63) :
    Relr.encode 8 (canonical [base, base + 8 * (i + 1)]) =
      [base, 2 ^ (i + 1) + 1] := by
  have ordered : canonical [base, base + 8 * (i + 1)] = [base, base + 8 * (i + 1)] := by
    rw [orderedPair, pairOrder, ite_eq_right (by omega),
      Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  rw [ordered, show base + 8 * (i + 1) = base + 8 + 8 * i by omega]
  have hit := singleSlot (slots 8) (base + 8) i h
  simp only [Relr.encode, List.length_cons, List.length_nil, pack, hit]
  simp [Nat.pow_succ, Nat.mul_comm]

private def pairSites (i : Fin 63) : Slice Std.U64 :=
  Slice.from [4096#u64, ⟨BitVec.ofNat 64 (4096 + 8 * (i.val + 1))⟩] (by scalar_tac)

private theorem encodePair (i : Fin 63) :
    bald_elf_relr.encode (pairSites i) .Eight ⦃ v _ =>
      v.val.length = 2 ∧ v.val.map UScalar.val = [4096, 2 ^ (i.val + 1) + 1] ⦄ := by
  have sites : (pairSites i).val.map UScalar.val = [4096, 4096 + 8 * (i.val + 1)] := by
    simp [pairSites, UScalar.val, BitVec.toNat_ofNat]
    omega
  have even : ∀ x ∈ (pairSites i).val, x.val % 2 = 0 := by
    intro x hx
    have h := List.mem_map_of_mem (f := UScalar.val) hx
    rw [sites] at h
    simp at h
    omega
  apply WP.spec_mono (encodeSites .Eight _ even)
  rintro ⟨v, _⟩ ⟨_, _, eq⟩
  rw [sites, show (wordBytes .Eight).val = 8 by rfl, bitmapPair _ _ i.isLt] at eq
  exact ⟨by rw [← List.length_map (f := UScalar.val), eq]; rfl, eq⟩

/-- X04. The first and last slot choices are independent. A retry can be
caused by the reservation or by any other table. Only the hint is reused. -/
theorem retryBitmap (old next : Fin 63) (bytes : Std.U64) (fit : Bool)
    (retry : bytes.val < 16 ∨ fit = false) :
    (do
      let first ← bald_elf_relr.encode (pairSites old) .Eight
      let pass ← settleFor .X86_64 0#u64 (some ⟨bytes, first.1⟩) fit
      let second ← bald_elf_relr.encode (pairSites next) .Eight
      let final ← settleFor .X86_64 pass.2 (some ⟨pass.2, second.1⟩) true
      ok (pass, final)) ⦃ pass final =>
        pass.1 = .Retry ∧ pass.2.val = max bytes.val 16 ∧ final.2 = pass.2 ∧
        ∃ v, final.1 = .Ready (some v) ∧
          (do let view ← SettledTableVecU64.as_view v
              let data ← SettledTableSharedASliceU64.words view
              ok (data.val.map UScalar.val)) = ok [4096, 2 ^ (next.val + 1) + 1] ⦄ := by
  apply WP.spec_bind (encodePair old)
  rintro ⟨v, _⟩ ⟨len, _⟩
  obtain ⟨h, amount, _, _, pass⟩ :=
    settleReservation .X86_64 0#u64 bytes v fit (by rw [len]; decide)
  have size : (wordBytes (elfClass .X86_64)).val = 8 := rfl
  have refused : ¬ (fit = true ∧ 2 ≤ bytes.val / 8) := by
    rintro ⟨rfl, room⟩
    simp at retry
    omega
  rw [size, len] at pass amount
  rw [ite_eq_right refused] at pass
  simp only [pass, bind_ok]
  apply WP.spec_bind (encodePair next)
  rintro ⟨u, _⟩ ⟨n, words⟩
  obtain ⟨k, final, _, _, run⟩ :=
    settleReservation .X86_64 h h u true (by rw [n]; decide)
  rw [size, n] at run final
  rw [ite_eq_left (by constructor <;> first | rfl | omega)] at run
  have eq : k = h := UScalar.eq_of_val_eq (by rw [final, Nat.max_eq_left (by omega)])
  simp only [run, bind_ok, WP.spec_ok]
  refine ⟨rfl, amount, eq, u, rfl, ?_⟩
  simp [SettledTableVecU64.as_view, SettledTableSharedASliceU64.words, alloc.vec.Vec.deref, words]

#print axioms settleAbsent
#print axioms settleReservation
#print axioms borrowedTable
#print axioms maximumTable
#print axioms emptyAfterRetry
#print axioms retryBitmap
end Relr.Extracted
