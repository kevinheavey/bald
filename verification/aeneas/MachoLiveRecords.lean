import MachoLive
import PartialLoop
import MachoLinkBaldPieces

/-! What the walk reads of a relocation record and of a symbol, and that it goes through all records of an atom. A record ADDEND goes with the one after it. -/
open Aeneas Aeneas.Std Result bald_macho_live
open PartialLoop (bound)
namespace MachoLiveRecords
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Info := bald_macho_types.RelocationInfo

/-- A record as `Record.decode` reads it. -/
def recordOf (r : Info) : MachoLink.Reloc.Record :=
  ⟨r.r_address.val.toNat, r.r_info.val % 2^24, r.r_info.val/2^24 % 2 == 1, r.r_info.val/2^25 % 4, r.r_info.val/2^27 % 2 == 1, r.r_info.val/2^28⟩

theorem number_is {r : Info} {i} (h : bald_macho_types.RelocationInfo.symbolnum r = ok i) : i.val = (recordOf r).number := by
  cases ok_injective h
  show (r.r_info.bv &&& 16777215#32).toNat = r.r_info.bv.toNat % 2^24
  rw [BitVec.toNat_and, show (16777215#32).toNat = 2^24 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem extern_is {r : Info} {b} (h : bald_macho_types.RelocationInfo.is_extern r = ok b) : b = (recordOf r).external := by
  have : bald_macho_types.RelocationInfo.is_extern r = ok ((r.r_info.bv >>> 27 &&& 1#32) != 0#32) := by
    straight [bald_macho_types.RelocationInfo.is_extern]
  cases ok_injective (h.symm.trans this)
  show _ = (r.r_info.bv.toNat/2^27 % 2 == 1)
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (1#32).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (0#32).toNat = 0 from rfl]
  omega

theorem type_is {r : Info} {i} (h : bald_macho_types.RelocationInfo.r_type r = ok i) : i.val = (recordOf r).code := by
  have : bald_macho_types.RelocationInfo.r_type r = ok ⟨((r.r_info.bv >>> 28) &&& 15#32).setWidth 8⟩ := by
    straight [bald_macho_types.RelocationInfo.r_type]
  cases ok_injective (h.symm.trans this)
  show (((r.r_info.bv >>> 28) &&& 15#32).setWidth 8).toNat = r.r_info.bv.toNat / 2^28
  have small : r.r_info.bv.toNat < 2^32 := r.r_info.bv.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (15#32).toNat = 2^4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## Symbols -/

abbrev Symbol := bald_macho_types.Nlist64

def external (y : Symbol) : Bool := y.n_type.val &&& 1 != 0
def inside (y : Symbol) : Bool := y.n_type.val &&& 0xe == 0xe
def weak (y : Symbol) : Bool := inside y && y.n_desc.val &&& 0x80 != 0

theorem external_is {y : Symbol} {b} (h : bald_macho_types.Nlist64.is_ext y = ok b) : b = external y := by
  have : bald_macho_types.Nlist64.is_ext y = ok ((y.n_type.bv &&& 1#8) != 0#8) := by
    simp only [bald_macho_types.Nlist64.is_ext, bald_macho_types.N_EXT, bind_ok, lift]
    congr 1
  cases ok_injective (h.symm.trans this)
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, external, bne_iff_ne]
  rfl

theorem inside_is {y : Symbol} {b} (h : bald_macho_types.Nlist64.is_defined_sect y = ok b) : b = inside y := by
  have : bald_macho_types.Nlist64.is_defined_sect y = ok (decide (y.n_type.bv &&& 14#8 = 14#8)) := by
    simp only [bald_macho_types.Nlist64.is_defined_sect, bald_macho_types.Nlist64.n_type_field, bald_macho_types.N_TYPE, bald_macho_types.N_SECT, bind_ok]
    congr 1
    rw [decide_eq_decide]
    exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  cases ok_injective (h.symm.trans this)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, inside, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
  rfl

theorem weak_is {y : Symbol} {b} (h : bald_macho_types.Nlist64.is_weak_def y = ok b) : b = weak y := by
  unfold bald_macho_types.Nlist64.is_weak_def at h
  obtain ⟨d, hd, h⟩ := bound h
  have hd := inside_is hd
  unfold weak
  rw [← hd]
  cases d with
  | false => cases ok_injective h; rfl
  | true =>
    have : (do let i ← lift (y.n_desc &&& bald_macho_types.N_WEAK_DEF); ok (i != 0#u16) : Result Bool) = ok ((y.n_desc.bv &&& 128#16) != 0#16) := by
      simp only [bald_macho_types.N_WEAK_DEF, bind_ok, lift]
      congr 1
    cases ok_injective (h.symm.trans this)
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, Bool.true_and]
    rfl

/-! ## The records of an atom -/

def isArm : bald_macho_read.pairs.Dialect → Bool
  | .Arm64 => true
  | _ => false

/-- Whether a record only has the addend of the next. -/
def carries (d : bald_macho_read.pairs.Dialect) (r : Info) : Bool := isArm d && (recordOf r).code == MachoLink.Reloc.ADDEND

/-- The addend that the record before `k` carries. -/
def Explicit (relocs : List Info) (d : bald_macho_read.pairs.Dialect) (k : Nat) (e : Option bald_macho_read.pairs.ExplicitAddend) : Prop :=
  match e with
  | none => ∀ j r, j+1 = k → relocs[j]? = some r → carries d r = false
  | some x => ∃ j r, j+1 = k ∧ relocs[j]? = some r ∧ carries d r = true ∧ x.index.val = j ∧ bald_macho_types.RelocationInfo.arm64_addend r = ok x.value

abbrev Paired := bald_macho_read.pairs.PairedRelocation
abbrev Records := bald_macho_read.pairs.PairedRelocations

/-- The next record that `it` gives, and that none before it is left out. -/
structure Next (relocs : List Info) (d : bald_macho_read.pairs.Dialect) (from_ : Nat) (p : Paired) : Prop where
  after : from_ ≤ p.index.val
  here : relocs[p.index.val]? = some p.reloc
  whole : carries d p.reloc = false
  skipped : ∀ (j : Nat) r, from_ ≤ j → j < p.index.val → relocs[j]? = some r → carries d r = true
  addend : Explicit relocs d p.index.val p.explicit_addend

/-- What the iterator gave from `it` on, if it goes on from place `next`. -/
def Given (it : Records) (o : Option Paired) (next : Nat) : Prop :=
  match o with
  | none => ∀ (j : Nat) r, it.next.val ≤ j → it.relocs.val[j]? = some r → carries it.dialect r = true
  | some p => Next it.relocs.val it.dialect it.next.val p ∧ next = p.index.val+1

theorem next_exact {it it' : Records} {o} (start : ∀ (j : Nat) r, j+1 = it.next.val → it.relocs.val[j]? = some r → carries it.dialect r = false)
    (run : bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next it = ok (o, it')) :
    Given it o it'.next.val ∧ it'.relocs = it.relocs ∧ it'.dialect = it.dialect := by
  unfold bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next at run
  obtain ⟨arm, harm, run⟩ := bound run
  have arm_ : arm = isArm it.dialect := by
    cases ok_injective harm
    cases it.dialect <;> simp [isArm, Discriminant.read_discriminant, bald_macho_read.pairs.Dialect.read_discriminant]
  subst arm_
  obtain ⟨⟨o', i, b⟩, ran, run⟩ := bound run
  cases ok_injective run
  refine ⟨?_, rfl, rfl⟩
  show Given it o i.val
  unfold bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop at ran
  have first : Explicit it.relocs.val it.dialect it.next.val none := by unfold Explicit; exact start
  refine PartialLoop.returns (fun x : Std.Usize × Option bald_macho_read.pairs.ExplicitAddend => it.next.val ≤ x.1.val ∧
      (∀ (j : Nat) r, it.next.val ≤ j → j < x.1.val → it.relocs.val[j]? = some r → carries it.dialect r = true) ∧ Explicit it.relocs.val it.dialect x.1.val x.2)
    (fun y : Option Paired × Std.Usize × Bool => Given it y.1 y.2.1.val)
    ?_ ⟨Nat.le_refl _, fun j r a (b : j < it.next.val) => absurd a (Nat.not_le.mpr b), first⟩ ran
  rintro ⟨k, e⟩ y ⟨le, before, had⟩ step
  dsimp only at le before had step
  unfold bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body at step
  obtain ⟨r, hr, step⟩ := bound step
  have hr : it.relocs.val[k.val]? = r := by
    cases ok_injective hr; simp
  cases r with
  | none =>
    obtain ⟨cf, hc, step⟩ := bound step
    cases ok_injective hc
    obtain ⟨o1, ho, step⟩ := bound step
    cases ok_injective step
    cases ok_injective ho
    exact fun j r ge at_ => before j r ge (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 (List.getElem?_eq_none_iff.mp hr)) at_
  | some r =>
    obtain ⟨cf, hc, step⟩ := bound step
    cases ok_injective hc
    dsimp only at step
    obtain ⟨i, hi, step⟩ := bound step
    have hi : i.val = k.val+1 := by
      obtain ⟨z, one, two, val⟩ := Straight.plusSize k 1#usize (by
        have := (List.getElem?_eq_some_iff.mp hr).1; have := it.relocs.property; simp; omega)
      have : i = z := by
        first
          | exact ok_injective (hi.symm.trans one)
          | exact (ok_injective hi).symm.trans two
      subst this
      simpa using val
    -- Unless the record only has an addend, it is given.
    have gives : carries it.dialect r = false → ∀ pairing, Given it (some ⟨k, r, e, pairing⟩) i.val :=
      fun whole _ => ⟨⟨le, hr, whole, before, had⟩, hi⟩
    split at step
    · rename_i arm
      obtain ⟨c, hc, step⟩ := bound step
      have hc := type_is hc
      split at step
      · rename_i is
        have yes : carries it.dialect r = true := by
          simp only [carries, arm, Bool.true_and, beq_iff_eq, ← hc, is]
          simp [bald_macho_types.ARM64_RELOC_ADDEND, MachoLink.Reloc.ADDEND]
        obtain ⟨v, hv, step⟩ := bound step
        cases ok_injective step
        refine ⟨by dsimp only; omega, fun j q ge lt at_ => ?_, k.val, r, hi.symm, hr, yes, rfl, hv⟩
        dsimp only at lt
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (hi ▸ lt)) with e | lt
        · rw [e, hr] at at_; cases at_; exact yes
        · exact before j q ge lt at_
      · rename_i not_
        have no : carries it.dialect r = false := by
          simp only [carries, arm, Bool.true_and, beq_eq_false_iff_ne, ne_eq, ← hc]
          exact fun h => not_ (UScalar.eq_of_val_eq (h.trans (by simp [bald_macho_types.ARM64_RELOC_ADDEND, MachoLink.Reloc.ADDEND])))
        repeat' first
          | (cases ok_injective step; exact gives no _)
          | (obtain ⟨⟨_, _⟩, _, step⟩ := bound step)
          | (obtain ⟨_, _, step⟩ := bound step)
          | simp only [uncurry] at step
          | split at step
    · rename_i arm
      have no : carries it.dialect r = false := by
        have : isArm it.dialect = false := by simpa using arm
        simp [carries, this]
      repeat' first
        | (cases ok_injective step; exact gives no _)
        | (obtain ⟨⟨_, _⟩, _, step⟩ := bound step)
          | (obtain ⟨_, _, step⟩ := bound step)
          | simp only [uncurry] at step
        | split at step

/-- How the records of a processor are read. -/
def speaks (cpu : Std.I32) : bald_macho_read.pairs.Dialect :=
  if cpu.val = 16777228 then .Arm64 else if cpu.val = 12 then .Arm else if cpu.val = 16777223 then .X86_64 else .Other

theorem starts {relocs : Slice Info} {cpu : Std.I32} {it : Records} (run : bald_macho_read.pairs.paired_relocations relocs cpu = ok it) :
    it.relocs = relocs ∧ it.next.val = 0 ∧ it.dialect = speaks cpu := by
  unfold bald_macho_read.pairs.paired_relocations at run
  split at run
  · cases ok_injective run; exact ⟨rfl, rfl, show bald_macho_read.pairs.Dialect.Arm64 = _ from by simp [speaks, IScalar.val]⟩
  · cases ok_injective run; exact ⟨rfl, rfl, show bald_macho_read.pairs.Dialect.Arm = _ from by simp [speaks, IScalar.val]⟩
  · cases ok_injective run; exact ⟨rfl, rfl, show bald_macho_read.pairs.Dialect.X86_64 = _ from by simp [speaks, IScalar.val]⟩
  · rename_i a b c
    cases ok_injective run
    have a' : ¬cpu.val = 16777228 := fun h => a (IScalar.eq_of_val_eq h)
    have b' : ¬cpu.val = 12 := fun h => b (IScalar.eq_of_val_eq h)
    have c' : ¬cpu.val = 16777223 := fun h => c (IScalar.eq_of_val_eq h)
    exact ⟨rfl, rfl, by simp only [speaks, a', b', c', ite_false]⟩

#print axioms weak_is
#print axioms next_exact
end MachoLiveRecords
