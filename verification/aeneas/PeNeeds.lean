import PeSectionPlacement
import PeLinkRead
import Straight
import PartialLoop
import SliceParts
import LowestBit

/-! What a section asks for in its output section: at least its size, and a multiple of its alignment, whatever room incremental links add. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_section_placement PartialLoop
open bald_coff_types (SectionHeader)
open SliceParts (ok_same)
namespace PeNeeds
-- The two overflow modes take different branches of some proofs.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- The alignment that the header of a section has, with 16 where it has none. -/
def alignOf (flags : Nat) : Nat := if flags &&& 8 ≠ 0 then 1 else if flags/2^20%16 = 0 then 16 else 2^(flags/2^20%16-1)

/-- It is the one that the claim reads. -/
theorem same_align {flags : Nat} {a : Option Nat} (h : PeLink.alignment flags = .ok a) : a.getD 16 = alignOf flags := by
  unfold PeLink.alignment CoreLink.require at h
  by_cases c : decide (flags/2^20%16 < 15) = true
  · simp only [c,ite_true] at h
    obtain rfl := Except.ok.inj (show Except.ok _ = Except.ok a from h)
    unfold alignOf PeLink.hasFlag
    simp only [bne_iff_ne,ne_eq,beq_iff_eq]
    split
    · rfl
    · split <;> rfl
  · simp only [c] at h
    cases h

/-- The size that a section has in memory. -/
def sizeOf (sh : SectionHeader) : Nat := if sh.characteristics.val &&& 0x80 ≠ 0 then max sh.size_of_raw_data.val sh.virtual_size.val else sh.size_of_raw_data.val

private theorem zero_iff (x : Std.U32) : (x != 0#u32) = true ↔ x.val ≠ 0 := by
  rw [bne_iff_ne,ne_eq,not_iff_not]
  exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩

private theorem size_ok (sh : SectionHeader) : Gives sh.contribution_size fun n => n.val = sizeOf sh := by
  unfold SectionHeader.contribution_size sizeOf
  refine Gives.step fun i h => ?_
  obtain rfl := ok_same h
  have is : (sh.characteristics &&& bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA).val = sh.characteristics.val &&& 0x80 := by
    simp [UScalar.val_and,bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA]
  split
  · rename_i yes
    rw [ite_eq_left (is ▸ (zero_iff _).mp yes)]
    exact Gives.ret (by simp)
  · rename_i no
    rw [ite_eq_right (fun h => no ((zero_iff _).mpr (is ▸ h)))]
    exact Gives.ret rfl

private theorem power (k : Nat) (h : k < 64) : (⟨1#64 <<< k⟩ : Std.U64).val = 2^k := by
  change (1#64 <<< k).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  have : 2^k < 2^64 := Nat.pow_lt_pow_right (by omega) h
  omega

private theorem align_ok (c : Std.U32) : Gives (bald_coff_types.align_of_characteristics c) fun a => a.val = alignOf c.val := by
  unfold bald_coff_types.align_of_characteristics alignOf
  refine Gives.step fun i h => ?_
  obtain rfl := ok_same h
  have is : (c &&& bald_coff_types.IMAGE_SCN_TYPE_NO_PAD).val = c.val &&& 8 := by simp [UScalar.val_and,bald_coff_types.IMAGE_SCN_TYPE_NO_PAD]
  split
  · rename_i yes
    rw [ite_eq_left (is ▸ (zero_iff _).mp yes)]
    exact Gives.ret rfl
  · rename_i no
    rw [ite_eq_right (fun h => no ((zero_iff _).mpr (is ▸ h)))]
    refine Gives.step fun m h => Gives.step fun n hn => ?_
    obtain rfl := ok_same h
    have nv : n.val = c.val/2^20%16 := by
      first
        | rw [Straight.shr _ _ (by decide)] at hn
        | rw [Straight.shrU32 _ _ (by decide)] at hn
      obtain rfl := ok_same hn
      change ((c &&& bald_coff_types.IMAGE_SCN_ALIGN_MASK).bv >>> 20).toNat = _
      rw [BitVec.toNat_ushiftRight]
      change (c &&& bald_coff_types.IMAGE_SCN_ALIGN_MASK).val >>> 20 = _
      rw [UScalar.val_and,Nat.shiftRight_and_distrib,show bald_coff_types.IMAGE_SCN_ALIGN_MASK.val >>> 20 = 2^4-1 by simp [bald_coff_types.IMAGE_SCN_ALIGN_MASK],
        Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    split
    · rename_i none_
      rw [ite_eq_left (by rw [← nv,none_]; rfl)]
      exact Gives.ret rfl
    · rename_i some_
      have some_ : n.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
      rw [ite_eq_right (by rw [← nv]; exact some_)]
      obtain ⟨k,run,wrun,kv⟩ := Straight.minus32 n 1#u32 (by scalar_tac)
      have kv : k.val = n.val-1 := kv
      have small : k.val < 64 := by omega
      refine Gives.step fun k' hk => ?_
      first | rw [run] at hk | rw [wrun] at hk
      obtain rfl := ok_same (show ok k = ok k' from hk)
      intro a ha
      first | rw [Straight.shlBy _ _ small] at ha | rw [Straight.shlU64By _ _ small] at ha
      obtain rfl := ok_same ha
      rw [← nv,← kv]
      exact power _ small

private theorem multiple_ok (x m : Std.U64) (pos : 0 < m.val) : Gives (core.num.U64.next_multiple_of x m) fun r => x.val ≤ r.val := by
  have spec := UScalar.checked_next_multiple_of_spec x m
  unfold core.num.U64.next_multiple_of UScalar.next_multiple_of
  cases h : UScalar.checked_next_multiple_of x m with
  | none => intro r hr; simp at hr
  | some n =>
    rw [h] at spec
    refine Gives.ret ?_
    rw [spec.2]
    exact (UScalar.roundUp_spec _ _ pos).1

/-- The rung for a size that a section can have. -/
private theorem slot_ok (size : Std.U64) (small : size.val < 2^32) : Gives (bald_incremental_slots.incremental_slot_of size) fun r => size.val ≤ r.val := by
  unfold bald_incremental_slots.incremental_slot_of
  refine Gives.step fun o h => ?_
  refine Gives.ret ?_
  suffices all : ∀ r, o = some r → size.val ≤ r.val by
    cases o with
    | none => exact Nat.le_refl _
    | some r => exact all r rfl
  revert h
  refine (show Gives (bald_incremental_slots.checked_incremental_slot size) fun o => ∀ r, o = some r → size.val ≤ r.val from ?_) o
  unfold bald_incremental_slots.checked_incremental_slot
  split
  · rename_i none_
    exact Gives.ret fun r e => by cases e; rw [none_]
  refine Gives.step fun top ht => Gives.step fun i1 h1 => ?_
  split
  · exact Gives.ret fun r e => nomatch e
  have max : Std.U64.max = 2^64-1 := by scalar_tac
  obtain ⟨half,b,hv⟩ := Straight.result (Std.U64.div_spec size (y := 2#u64) (by simp))
  have hv : half.val = size.val/2 := by simpa using hv
  obtain ⟨x,c,c',xv⟩ := Straight.plus64 size half (by omega)
  obtain ⟨need,d,d',nv⟩ := Straight.plus64 x 48#u64 (by simp; omega)
  obtain ⟨y,e,e',yv⟩ := Straight.minus64 need 1#u64 (by simp at *; omega)
  have nv : need.val = size.val + size.val/2 + 48 := by simp at nv; omega
  have yv : y.val = size.val + size.val/2 + 48 - 1 := by simp at yv; omega
  obtain ⟨k,f,kv⟩ := Straight.result (UScalar.ilog2.spec y (by omega))
  have kv : k.val = Nat.log 2 y.val := by rw [← Nat.log2_eq_log_two]; exact kv
  have low : y.val < 2^(k.val+1) := by rw [kv]; exact Nat.lt_pow_succ_log_self (by omega) _
  have high : 2^k.val ≤ y.val := by rw [kv]; exact Nat.pow_log_le_self 2 (by omega)
  have k63 : k.val < 40 := by rw [kv]; exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  have g : (1#u64 : Std.U64) <<< k = ok ⟨1#64 <<< k.val⟩ := Straight.shlBy _ _ (show k.val < 64 by omega)
  have g' : Std.U64.wrapping_shl 1#u64 k = ⟨1#64 <<< k.val⟩ := Straight.shlU64By _ _ (by omega)
  have bv := power k.val (by omega)
  generalize (⟨1#64 <<< k.val⟩ : Std.U64) = base at *
  obtain ⟨mid,i,mv⟩ := Straight.result (Std.U64.div_spec base (y := 2#u64) (by simp))
  have mv : mid.val = base.val/2 := by simpa using mv
  obtain ⟨rung,j,j',rv⟩ := Straight.plus64 base mid (by omega)
  obtain ⟨twice,l,l',lv⟩ := Straight.times64 base 2#u64 (by simp; omega)
  have lv : twice.val = base.val*2 := by simpa using lv
  have f : core.num.U64.ilog2 y = ok k := f
  simp only [b,c,c',d,d',e,e',f,g,g',i,j,j',l,l',lift,bind_ok]
  split
  · rename_i fits
    exact Gives.ret fun r e => by cases e; have : need.val ≤ rung.val := by scalar_tac
                                  omega
  · exact Gives.ret fun r e => by cases e; rw [Nat.pow_succ] at low; omega

private theorem quarter (size m : Std.U64) (small : size.val < 2^32) (pos : 0 < m.val) :
    Gives (do let i ← size / 4#u64; let i1 ← size + i; core.num.U64.next_multiple_of i1 m) fun r => size.val ≤ r.val := by
  have max : Std.U64.max = 2^64-1 := by scalar_tac
  obtain ⟨half,b,hv⟩ := Straight.result (Std.U64.div_spec size (y := 4#u64) (by simp))
  have hv : half.val = size.val/4 := by simpa using hv
  obtain ⟨x,c,c',xv⟩ := Straight.plus64 size half (by omega)
  simp only [b,c,bind_ok]
  exact (multiple_ok x m pos).imp fun r h => by omega

private theorem quarter' (size m : Std.U64) (small : size.val < 2^32) (pos : 0 < m.val) :
    Gives (do let i ← size / 4#u64; let i1 ← lift (Std.U64.wrapping_add size i); core.num.U64.next_multiple_of i1 m) fun r => size.val ≤ r.val := by
  have max : Std.U64.max = 2^64-1 := by scalar_tac
  obtain ⟨half,b,hv⟩ := Straight.result (Std.U64.div_spec size (y := 4#u64) (by simp))
  have hv : half.val = size.val/4 := by simpa using hv
  obtain ⟨x,c,c',xv⟩ := Straight.plus64 size half (by omega)
  simp only [b,c',lift,bind_ok]
  exact (multiple_ok x m pos).imp fun r h => by omega

private theorem hot_ok (size : Std.U64) (small : size.val < 2^32) : Gives (bald_incremental_slots.pe_slot_of size) fun r => size.val ≤ r.val := by
  unfold bald_incremental_slots.pe_slot_of
  split
  · first | exact quarter _ _ small (by simp) | exact quarter' _ _ small (by simp)
  · exact slot_ok size small

private theorem cold_ok (size : Std.U64) (small : size.val < 2^32) (a b : Bool) : Gives (bald_incremental_slots.cold_slot_of size a b) fun r => size.val ≤ r.val := by
  unfold bald_incremental_slots.cold_slot_of
  split
  · first | exact quarter _ _ small (by simp) | exact quarter' _ _ small (by simp)
  split
  · split
    · first | exact quarter _ _ small (by simp) | exact quarter' _ _ small (by simp)
    · exact Gives.ret (Nat.le_refl _)
  · exact Gives.ret (Nat.le_refl _)

private theorem wide (x : Std.U32) : (core.convert.num.FromU64U32.from x : Std.U64).val = x.val := by simp

private theorem raw_ok (sh : SectionHeader) (no : (sh.characteristics &&& bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA).val = 0) : sizeOf sh = sh.size_of_raw_data.val := by
  unfold sizeOf
  rw [ite_eq_right]
  simpa [UScalar.val_and,bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA] using no

private theorem under (x : Std.U32) : (core.convert.num.FromU64U32.from x : Std.U64).val < 2^32 := by rw [wide]; scalar_tac

private theorem own_power (c : Nat) : ∃ k < 64, alignOf c = 2^k := by
  unfold alignOf
  split
  · exact ⟨0,by omega,rfl⟩
  split
  · exact ⟨4,by omega,rfl⟩
  · exact ⟨c/2^20%16-1,by omega,rfl⟩

private theorem aligned_ok (sh : SectionHeader) (guarded : Bool) : Gives (sh.contribution_alignment guarded) fun a => ∃ k < 64, a.val = 2^k ∧ alignOf sh.characteristics.val ∣ 2^k := by
  unfold SectionHeader.contribution_alignment
  refine Gives.step fun a h => ?_
  have h := align_ok _ a h
  obtain ⟨k,small,kv⟩ := own_power sh.characteristics.val
  have plain : ∃ k < 64, a.val = 2^k ∧ alignOf sh.characteristics.val ∣ 2^k := ⟨k,small,h.trans kv,kv ▸ Nat.dvd_refl _⟩
  split
  · refine Gives.step fun e _ => ?_
    split
    · refine Gives.ret ⟨max k 4,by omega,?_,kv ▸ Nat.pow_dvd_pow 2 (Nat.le_max_left ..)⟩
      have : (core.cmp.impls.OrdU64.max a 16#u64).val = max a.val 16 := by simp
      rw [this,h,kv]
      rcases Nat.le_total k 4 with le | le
      · rw [Nat.max_eq_right le]; exact Nat.max_eq_right (Nat.pow_le_pow_right (n := 2) (by omega) le)
      · rw [Nat.max_eq_left le]; exact Nat.max_eq_left (Nat.pow_le_pow_right (n := 2) (by omega) le)
    · exact Gives.ret plain
  · exact Gives.ret plain

private theorem zeros (a : Std.U64) (k : Nat) (small : k < 64) (is : a.val = 2^k) : (UScalar.cast .U8 (core.num.U64.trailing_zeros a) : Std.U8).val = k := by
  obtain ⟨z,tz,_,top,_,_⟩ := LowestBit.lowest a (by rw [is]; exact (Nat.two_pow_pos k).ne')
  have : k = z := by
    rw [is,Nat.testBit_two_pow] at top
    simpa using top
  subst this
  have : (core.num.U64.trailing_zeros a).val = k := by rw [← tz]; simp
  rw [UScalar.cast_val_eq,this]
  exact Nat.mod_eq_of_lt (by simp; omega)

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Header `sh` is that of section `i` of the object. -/
def Has (object : bald_coff.CoffObject) (i : Std.Usize) (sh : SectionHeader) : Prop :=
  ∃ s, bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok s ∧ s.val[i.val]? = some sh

private theorem Has.one {object : bald_coff.CoffObject} {i : Std.Usize} {sh sh' : SectionHeader} (h : Has object i sh) (h' : Has object i sh') : sh = sh' := by
  obtain ⟨s,run,at_⟩ := h
  obtain ⟨s',run',at'⟩ := h'
  obtain rfl := ok_same (run.symm.trans run')
  exact Option.some.inj (at_.symm.trans at')

private theorem reserved_ok {object : bald_coff.CoffObject} {i : Std.Usize} {sh : SectionHeader} (is : Has object i sh) :
    Gives (bald_pe_write_plan.incremental_slot object i) (fun r => sizeOf sh ≤ r.val) ∧ Gives (bald_pe_write_plan.cold_slot object i) fun r => sizeOf sh ≤ r.val := by
  constructor
  · unfold bald_pe_write_plan.incremental_slot
    refine Gives.step fun s h1 => Gives.step fun sh' h2 => Gives.step fun _ _ => Gives.step fun b _ => ?_
    obtain rfl := is.one ⟨s,h1,SliceParts.got_slice _ h2⟩
    split
    · refine Gives.step fun f hf => ?_
      obtain rfl := ok_same hf
      split
      · rename_i none_
        refine Gives.step fun n hn => ?_
        obtain rfl := ok_same hn
        rw [raw_ok sh (by rw [none_]; rfl),← wide]
        exact hot_ok _ (under _)
      · exact Gives.step fun n h => Gives.ret (by rw [wide,size_ok sh n h])
    · exact Gives.step fun n h => Gives.ret (by rw [wide,size_ok sh n h])
  · unfold bald_pe_write_plan.cold_slot
    refine Gives.step fun s h1 => Gives.step fun sh' h2 => Gives.step fun f hf => ?_
    obtain rfl := is.one ⟨s,h1,SliceParts.got_slice _ h2⟩
    obtain rfl := ok_same hf
    split
    · refine Gives.step fun n hn => Gives.ret ?_
      obtain rfl := ok_same hn
      rw [wide]
      unfold sizeOf
      split <;> simp
    · rename_i no
      have no : (sh.characteristics &&& bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA).val = 0 := Classical.byContradiction fun h => no ((zero_iff _).mpr h)
      refine Gives.step fun n hn => Gives.step fun _ _ => Gives.step fun b _ => Gives.step fun _ _ => Gives.step fun b' _ => ?_
      obtain rfl := ok_same hn
      rw [raw_ok sh no,← wide]
      exact cold_ok _ (under _) b b'

/-- **A section gets what it asks for:** at least its size, and a multiple of its alignment, whatever else the link wants there. -/
theorem needs_ok (object : bald_coff.CoffObject) (i : Std.Usize) (guarded imports thunk : Bool) (room : Bool × Bool) : Gives (needs_of object i guarded imports thunk room) fun n =>
    ∃ sh, Has object i sh ∧ sizeOf sh ≤ n.reserved.val ∧ n.align.val < 64 ∧ alignOf sh.characteristics.val ∣ 2^n.align.val := by
  obtain ⟨slotted,incremental⟩ := room
  unfold needs_of
  refine Gives.step fun s h1 => Gives.step fun sh h2 => Gives.step fun a ha => Gives.step fun g _ => Gives.step fun c _ => Gives.step fun hot _ => Gives.step fun th _ =>
    Gives.step fun pad _ => Gives.step fun z _ => Gives.step fun r hr => Gives.step fun t ht => Gives.step fun e he => ?_
  have is : Has object i sh := ⟨s,h1,SliceParts.got_slice _ h2⟩
  have fits : sizeOf sh ≤ r.val := by
    revert hr
    refine (show Gives _ (fun r : Std.U64 => sizeOf sh ≤ r.val) from ?_) r
    split
    · exact (reserved_ok is).1
    · split
      · exact (reserved_ok is).2
      · exact Gives.step fun n h => Gives.ret (by rw [wide,size_ok sh n h])
  obtain ⟨k,small,av,own⟩ := aligned_ok sh guarded a ha
  obtain rfl := ok_same ht
  obtain rfl := ok_same he
  have ev := zeros a k small av
  split
  · exact Gives.ret ⟨sh,is,fits,ev ▸ small,ev ▸ own⟩
  · exact Gives.ret ⟨sh,is,fits,ev ▸ small,ev ▸ own⟩

#print axioms same_align
#print axioms needs_ok
end PeNeeds
