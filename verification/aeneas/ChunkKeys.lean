import ChunkTypes
import Straight

/-! A file with many names finds its runs in a hash table. Two sections have
the same key exactly if their script rule and class agree, so the table finds
what the search through the runs finds (`ChunkTypes.found`). -/
open Aeneas Aeneas.Std Result bald_layout_bin_chunks
namespace ChunkKeys
open ChunkTypes (note nobits together)
-- Addition and shifts are checked or wrap, depending on the build.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Rank := bald_layout_bin_script.ContribRank

/-- The rule's number from 1, and 0 without a script rule. -/
def number : Rank → Std.U32
  | none => 0#u32
  | some e => core.num.nonzero.ZeroablePrimitiveU32.fromInner e.inner

private theorem number_injective {a b : Rank} (h : number a = number b) : a = b := by
  match a,b with
  | none,none => rfl
  | none,some ⟨⟨x,hx⟩⟩ => exact absurd h.symm (by simpa [number] using hx)
  | some ⟨⟨x,hx⟩⟩,none => exact absurd h (by simpa [number] using hx)
  | some ⟨⟨x,hx⟩⟩,some ⟨⟨y,hy⟩⟩ => simp_all [number]

private theorem same_bit (x y m : BitVec 64) (i : Nat) (is : m = BitVec.twoPow 64 i) (some_ : m ≠ 0#64) :
    (x ^^^ y) &&& m = 0#64 ↔ (x &&& m ≠ 0#64 ↔ y &&& m ≠ 0#64) := by
  subst is
  rw [BitVec.and_twoPow,BitVec.and_twoPow,BitVec.and_twoPow,BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp [some_]

private theorem word (x y : Std.U64) : (x &&& y) = 0#u64 ↔ x.bv &&& y.bv = 0#64 := UScalar.eq_equiv_bv_eq _ _

private theorem no_bit (x y : Std.U64) : (x &&& y != 0#u64) = decide (x.bv &&& y.bv ≠ 0#64) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne,ne_eq,decide_eq_true_eq,word]

/-- The class of a section type and its flags. -/
def bits (f : Std.U64) (t : Std.U32) : Nat :=
  16 * (decide (f.bv &&& 0x1000000#64 ≠ 0#64)).toNat + (decide (t = note)).toNat + 2 * (decide (t = nobits)).toNat +
    4 * (decide (f.bv &&& 2#64 ≠ 0#64)).toNat + 8 * (decide (f.bv &&& 0x80000000#64 ≠ 0#64)).toNat

private theorem compatibility_exact (f : Std.U64) (t : Std.U32) :
    ∃ c, bald_layout_section_init.compatibility f t = ok c ∧ c.val = bits f t := by
  have mask : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]
    rw [Straight.shl _ _ (by decide)]
    rfl
  unfold bald_layout_section_init.compatibility bits
  simp only [lift,bind_ok,mask,no_bit,bald_elf_types.SHF_EXCLUDE,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_NOBITS,note,nobits]
  -- With wrapping arithmetic there is nothing to do here.
  try rw [Straight.shl _ _ (by decide),bind_ok,Straight.shl _ _ (by decide),bind_ok,Straight.shl _ _ (by decide),bind_ok,
    Straight.shl _ _ (by decide),bind_ok]
  refine ⟨_,rfl,?_⟩
  simp only [show (16777216#u64).bv = 0x1000000#64 from rfl,show (2#u64).bv = 2#64 from rfl,
    show (2147483648#u64).bv = 0x80000000#64 from rfl]
  generalize decide (f.bv &&& 0x1000000#64 ≠ 0#64) = a
  generalize decide (f.bv &&& 2#64 ≠ 0#64) = b
  generalize decide (f.bv &&& 0x80000000#64 ≠ 0#64) = c
  by_cases d : t = 7#u32 <;> by_cases e : t = 8#u32 <;> simp only [d,e,decide_true,decide_false] <;>
    cases a <;> cases b <;> cases c <;> rfl

private theorem apart : ∀ a d e b c a' d' e' b' c' : Bool,
    16 * a.toNat + d.toNat + 2 * e.toNat + 4 * b.toNat + 8 * c.toNat =
      16 * a'.toNat + d'.toNat + 2 * e'.toNat + 4 * b'.toNat + 8 * c'.toNat ↔
    (a = a' ∧ b = b' ∧ c = c') ∧ d = d' ∧ e = e' := by decide

private theorem bits_together (f g : Std.U64) (t u : Std.U32) : bits f t = bits g u ↔ together false f t g u = true := by
  have split_ : (f ^^^ g) &&& 0x81000002#u64 = 0#u64 ↔ ((f.bv ^^^ g.bv) &&& 0x1000000#64 = 0#64 ∧
      (f.bv ^^^ g.bv) &&& 2#64 = 0#64 ∧ (f.bv ^^^ g.bv) &&& 0x80000000#64 = 0#64) := by
    rw [word]
    change (f.bv ^^^ g.bv) &&& (0x1000000#64 ||| (2#64 ||| 0x80000000#64)) = 0#64 ↔ _
    rw [BitVec.and_or_distrib_left,BitVec.and_or_distrib_left,BitVec.or_eq_zero_iff,BitVec.or_eq_zero_iff]
  rw [same_bit _ _ _ 24 (by decide) (by decide),same_bit _ _ _ 1 (by decide) (by decide),
    same_bit _ _ _ 31 (by decide) (by decide)] at split_
  unfold bits together
  rw [apart]
  simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq,split_,decide_eq_decide]

/-- The bits of a key above its rule. -/
def class_ (lld : Bool) (f : Std.U64) (t : Std.U32) : Nat := if lld then (decide (t = note)).toNat else bits f t

theorem key_exact (r : Rank) (t : Std.U32) (f : Std.U64) (lld : Bool) :
    ∃ k, lookup.rank_key r t f lld = ok k ∧ k.val = 2^32 * class_ lld f t + (number r).val := by
  have low : (number r).val < 2^32 := (number r).hBounds
  obtain ⟨c,high,cv⟩ : ∃ c : Std.U8, (if lld then ok (core.convert.num.FromU8Bool.from (t = bald_elf_types.SHT_NOTE))
      else bald_layout_section_init.compatibility f t) = ok c ∧ c.val = class_ lld f t := by
    cases lld
    · exact compatibility_exact f t
    · refine ⟨_,rfl,?_⟩
      simp only [class_,ite_true,note,bald_elf_types.SHT_NOTE]
      by_cases d : t = 7#u32 <;> simp only [d,decide_true,decide_false] <;> rfl
  have rule : ∃ o i, bald_layout_bin_script.ContribRank.spec r = ok o ∧
      core.option.Option.map_or lookup.rank_key.closure.Insts.CoreOpsFunctionFnOnceTupleInputSpecIdU64 o 0#u64 () = ok i ∧
      i.val = (number r).val := by
    cases r with
    | none => exact ⟨none,0#u64,rfl,rfl,rfl⟩
    | some e =>
      have pos : 1 ≤ (number (some e)).val := by
        obtain ⟨⟨x,hx⟩⟩ := e
        have : x.val ≠ 0 := fun h => hx h
        simp only [number]
        change 1 ≤ x.val
        omega
      obtain ⟨m,sub,wrap,mv⟩ := Straight.minus32 (number (some e)) 1#u32 (by scalar_tac)
      have small : (core.convert.num.FromU64U32.from m).val = m.val := by simp
      obtain ⟨n,add,wrap',nv⟩ := Straight.plus64 (core.convert.num.FromU64U32.from m) 1#u64 (by scalar_tac)
      refine ⟨some m,n,?_,?_,by scalar_tac⟩
      · simp only [bald_layout_bin_script.ContribRank.spec,core.num.nonzero.NonZero.get,bind_ok,lift,
          bald_script_sections.InputSpecId.from_u32]
        simp only [number] at sub wrap
        simp only [sub,wrap,bind_ok]
      · simp only [add,wrap',lift,bind_ok,bald_script_sections.InputSpecId.get,
        core.option.Option.map_or,lookup.rank_key.closure.Insts.CoreOpsFunctionFnOnceTupleInputSpecIdU64.call_once]
  obtain ⟨o,i,spec,run,iv⟩ := rule
  unfold lookup.rank_key
  rw [high]
  simp only [bind_ok,spec,run,lift]
  first
    | rw [Straight.shl _ _ (by decide),bind_ok]
    | rw [Straight.shlU64 _ _ (by decide)]
  refine ⟨_,rfl,?_⟩
  have wide : (core.convert.num.FromU64U8.from c).val = c.val := by simp
  have small : c.val < 2^8 := c.hBounds
  have up_ : (⟨(core.convert.num.FromU64U8.from c).bv <<< (32#i32).toNat⟩ : Std.U64).val = 2^32 * c.val := by
    change ((core.convert.num.FromU64U8.from c).bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change ((core.convert.num.FromU64U8.from c).val <<< 32) % 2^64 = _
    rw [wide,Nat.shiftLeft_eq]
    omega
  rw [UScalar.val_or,up_,iv,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt low,cv]

theorem classes_exact (lld : Bool) (f g : Std.U64) (t u : Std.U32) :
    class_ lld f t = class_ lld g u ↔ together lld f t g u = true := by
  cases lld
  · exact bits_together f g t u
  · simp only [class_,together,ite_true,decide_eq_true_eq]
    by_cases d : t = note <;> by_cases d' : u = note <;> simp [d,d']

/-- Keys agree exactly if the rules and the classes do. -/
theorem keys_exact {a b : Rank} {t u : Std.U32} {f g : Std.U64} {lld : Bool} {j k : Std.U64}
    (left : lookup.rank_key a t f lld = ok j) (right : lookup.rank_key b u g lld = ok k) :
    j = k ↔ a = b ∧ together lld f t g u = true := by
  obtain ⟨j',run,jv⟩ := key_exact a t f lld
  obtain rfl := Result.ok.injEq.mp (left.symm.trans run)
  obtain ⟨k',run,kv⟩ := key_exact b u g lld
  obtain rfl := Result.ok.injEq.mp (right.symm.trans run)
  have small : (number a).val < 2^32 := (number a).hBounds
  have small' : (number b).val < 2^32 := (number b).hBounds
  rw [← classes_exact]
  constructor
  · intro same
    subst same
    have : (number a).val = (number b).val ∧ class_ lld f t = class_ lld g u := by omega
    exact ⟨number_injective (UScalar.eq_of_val_eq this.1),this.2⟩
  · rintro ⟨rfl,same⟩
    apply UScalar.eq_of_val_eq
    rw [jv,kv,same]

#print axioms keys_exact
end ChunkKeys
