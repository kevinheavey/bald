import LayoutScriptOrder
import Straight

/-! Which rank `section_rank` can give a section, whatever its name is. Sections without memory come last, and `.tbss` comes
before other zero-filled data. -/
open Aeneas Aeneas.Std Result
open bald_layout_script_order
namespace RankBands
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def Within (P : Nat → Prop) (r : Result Std.U32) : Prop := ∃ v, r = ok v ∧ P v.val

private theorem compared {P : Nat → Prop} (key : Slice Std.U8) {n : Std.Usize} (x : Array Std.U8 n) (m : Std.Usize)
    (f : Std.I32 → Result Std.U32) (a : Slice.len key = m) (b : n.val = m.val) (rest : ∀ i, Within P (f i)) :
    Within P (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch key s m; f i) := by
  have a' : key.length = m.val := by rw [← a]; simp
  obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key (Array.to_slice x) m
    (by omega) (by simp [b]))
  rw [lift,bind_ok,run,bind_ok]
  exact rest i

private theorem started {P : Nat → Prop} (key : Slice Std.U8) {n : Std.Usize} (x : Array Std.U8 n)
    (f : Bool → Result Std.U32) (rest : ∀ i, Within P (f i)) :
    Within P (do let s ← lift (Array.to_slice x); let i ← core.slice.Slice.starts_with core.cmp.PartialEqU8 key s; f i) := by
  rw [lift,bind_ok,core.slice.Slice.starts_with_u8,bind_ok]
  exact rest _

private theorem Within.weaken {P Q : Nat → Prop} {r : Result Std.U32} (h : Within P r) (all : ∀ v, P v → Q v) : Within Q r := by
  obtain ⟨v,run,is⟩ := h
  exact ⟨v,run,all _ is⟩

private theorem either {P : Nat → Prop} {c : Prop} [Decidable c] {x y : Result Std.U32} (yes : c → Within P x) (no : ¬c → Within P y) :
    Within P (if c then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem large_bits (f : BitVec 64) (h : f &&& 268436484#64 = 268435456#64) : f &&& 1024#64 = 0#64 := by
  have : (f &&& 268436484#64) &&& 1024#64 = f &&& 1024#64 := by rw [BitVec.and_assoc]; rfl
  rw [← this,h]; rfl

/-- The bands of ranks. -/
def Bands (flags : Std.U64) (ty : Std.U32) (r : Nat) : Prop :=
  if flags &&& 2#u64 = 0#u64 then r = 100 else r ≤ 42 ∧
    (ty = 8#u32 → flags &&& 1#u64 ≠ 0#u64 → if flags &&& 1024#u64 = 0#u64 then 34 ≤ r else r = 30)

theorem bands (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) : ∃ r, rank.section_rank n flags ty = ok r ∧ Bands flags ty r.val := by
  have shift : ∀ (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64), 1#u64 <<< k = ok ⟨1#64 <<< k.toNat⟩ := fun k h => Straight.shl _ _ h
  have a : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rw [shift _ (by decide)]; rfl
  have w : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rw [shift _ (by decide)]; rfl
  have x : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rw [shift _ (by decide)]; rfl
  have t : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rw [shift _ (by decide)]; rfl
  have mask : (268435456#u64 ||| 4#u64) ||| 1024#u64 = 268436484#u64 := by decide
  change Within (Bands flags ty) _
  unfold rank.section_rank
  simp only [a,w,x,t,lift,bind_ok,mask]
  by_cases mem : flags &&& 2#u64 = 0#u64
  · rw [ite_eq_left mem]; exact ⟨_,rfl,by unfold Bands; rw [ite_eq_left mem]; rfl⟩
  rw [ite_eq_right mem]
  by_cases large : flags &&& 268436484#u64 = 268435456#u64
  · have calm : flags &&& 1024#u64 = 0#u64 := by
      rw [UScalar.eq_equiv_bv_eq] at large ⊢; exact large_bits flags.bv large
    rw [ite_eq_left large]
    by_cases wr : flags &&& 1#u64 = 0#u64
    · rw [ite_eq_left wr]; exact ⟨_,rfl,by unfold Bands; rw [ite_eq_right mem]; exact ⟨by decide,fun _ h => absurd wr h⟩⟩
    · rw [ite_eq_right wr]
      by_cases zero : ty = 8#u32
      · rw [ite_eq_left (by simpa only [global_simps] using zero)]
        exact ⟨_,rfl,by unfold Bands; rw [ite_eq_right mem,ite_eq_left calm]; exact ⟨by decide,fun _ _ => by decide⟩⟩
      · rw [ite_eq_right (by simpa only [global_simps] using zero)]
        exact ⟨_,rfl,by unfold Bands; rw [ite_eq_right mem]; exact ⟨by decide,fun h => absurd h zero⟩⟩
  rw [ite_eq_right large]
  by_cases wr : flags &&& 1#u64 = 0#u64
  · rw [ite_eq_right (by simp [wr])]
    refine Within.weaken (P := fun r => r ≤ 42) ?_ fun r low => by
      unfold Bands; rw [ite_eq_right mem]; exact ⟨low,fun _ h => absurd wr h⟩
    repeat' first
      | exact ⟨_,rfl,by decide⟩
      | refine either (fun _ => ?_) (fun _ => ?_)
      | refine compared n _ _ _ (by assumption) rfl (fun i => ?_)
      | refine started n _ _ (fun i => ?_)
      | split
  rw [ite_eq_left (by simpa using wr)]
  by_cases tls : flags &&& 1024#u64 = 0#u64
  · rw [ite_eq_right (by simp [tls])]
    by_cases zero : ty = 8#u32
    · rw [ite_eq_left (by simpa only [global_simps] using zero)]
      refine Within.weaken (P := fun r => 34 ≤ r ∧ r ≤ 42) ?_ fun r low => by
        unfold Bands; rw [ite_eq_right mem,ite_eq_left tls]; exact ⟨low.2,fun _ _ => low.1⟩
      repeat' first
        | exact ⟨_,rfl,by decide⟩
        | refine either (fun _ => ?_) (fun _ => ?_)
        | refine compared n _ _ _ (by assumption) rfl (fun i => ?_)
        | split
    · rw [ite_eq_right (by simpa only [global_simps] using zero)]
      refine Within.weaken (P := fun r => r ≤ 42) ?_ fun r low => by
        unfold Bands; rw [ite_eq_right mem]; exact ⟨low,fun h => absurd h zero⟩
      repeat' first
        | exact ⟨_,rfl,by decide⟩
        | refine either (fun _ => ?_) (fun _ => ?_)
        | refine compared n _ _ _ (by assumption) rfl (fun i => ?_)
        | split
  · rw [ite_eq_left (by simpa using tls)]
    by_cases zero : ty = 8#u32
    · rw [ite_eq_left (by simpa only [global_simps] using zero)]
      exact ⟨_,rfl,by unfold Bands; rw [ite_eq_right mem,ite_eq_right tls]; exact ⟨by decide,fun _ _ => rfl⟩⟩
    · rw [ite_eq_right (by simpa only [global_simps] using zero)]
      exact ⟨_,rfl,by unfold Bands; rw [ite_eq_right mem]; exact ⟨by decide,fun h => absurd h zero⟩⟩

#print axioms bands
end RankBands
