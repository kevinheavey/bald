import LayoutBinMergeFinish
import MergeRows

/-! The regions of one name's shards lie one after another in its output section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_dedup (next_range at_array set_array align_up_exact)

abbrev Region := Std.U64 × Std.U64

/-- Room for these regions wherever they start. -/
def need (rs : List Region) (k : Nat) : Nat := ((rs.drop k).map fun r => r.1.val + max r.2.val 1).sum

theorem need_step {rs : List Region} {k : Nat} {r : Region} (at_ : rs[k]? = some r) :
    need rs k = r.1.val + max r.2.val 1 + need rs (k+1) := by
  unfold need
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.drop_eq_getElem_cons lt,eq]
  simp

/-- The first k shards have their regions between these two sizes. -/
structure Laid (rs : List Region) (first : Nat) (bases : List Std.U64) (k size : Nat) : Prop where
  grows : first ≤ size
  each : ∀ (s : Nat) (r : Region), s < k → rs[s]? = some r → ∃ b, bases[s]? = some b ∧ (r.1.val = 0 → b.val = 0) ∧
    (0 < r.1.val → first ≤ b.val ∧ b.val % max r.2.val 1 = 0 ∧ b.val + r.1.val ≤ size)
  apart : ∀ (s t : Nat) (r q : Region) b c, s < t → t < k → rs[s]? = some r → rs[t]? = some q → bases[s]? = some b → bases[t]? = some c →
    0 < r.1.val → 0 < q.1.val → b.val + r.1.val ≤ c.val

theorem lay_shards_sound {shards : Std.Usize} (first : Std.U64) (regions : Array Region shards)
    (pow : ∀ r ∈ regions.val, ∃ k, max r.2.val 1 = 2^k) (room : first.val + need regions.val 0 < 2^63) :
    Gives (lay_shards first regions) fun r => Laid regions.val first.val r.1.val shards.val r.2.val := by
  unfold lay_shards lay_shards_loop
  dsimp only
  refine Gives.loops (fun x : core.ops.range.Range Std.Usize × Std.U64 × Array Std.U64 shards => x.1.end = shards ∧
    x.1.start.val ≤ shards.val ∧ Laid regions.val first.val x.2.2.val x.1.start.val x.2.1.val ∧
      x.2.1.val + need regions.val x.1.start.val ≤ first.val + need regions.val 0 ∧
      ∀ s : Nat, x.1.start.val ≤ s → s < shards.val → ∃ b, x.2.2.val[s]? = some b ∧ b.val = 0) ?_
    ⟨rfl,Nat.zero_le _,⟨le_refl _,fun s r lt => absurd lt (Nat.not_lt_zero _),fun s t r q b c _ lt => absurd lt (Nat.not_lt_zero _)⟩,le_refl _,
      fun s _ lt => ⟨0#u64,by simp [Array.repeat,lt],rfl⟩⟩
  rintro ⟨iter,size,bases⟩ ⟨ends,within,laid,spent,rest⟩
  dsimp only at ends within laid spent rest
  dsimp only [uncurry]
  unfold lay_shards_loop.body
  refine Gives.step fun x next => ?_
  obtain ⟨stop,go⟩ := next_range x next
  obtain ⟨o,iter1⟩ := x
  cases o with
  | none =>
    have over : shards.val ≤ iter.start.val := by rw [← ends]; exact stop rfl
    rw [show iter.start.val = shards.val by omega] at laid
    exact Gives.ret laid
  | some shard =>
    obtain ⟨rfl,lt,fwd,ends'⟩ := go _ rfl
    dsimp only at fwd ends' ⊢
    rw [ends] at lt
    generalize iter.start = i at *
    refine Gives.step fun p got_ => ?_
    have here := at_array p got_
    obtain ⟨length,alignment⟩ := p
    have cost := need_step here
    dsimp only at cost ⊢
    obtain ⟨b0,hb0,vb0⟩ := rest i.val (le_refl _) lt
    dsimp only [uncurry]
    split
    · rename_i some_
      have some_ : 0 < length.val := by simpa [UScalar.lt_equiv] using some_
      have least : (core.cmp.impls.OrdU64.max alignment 1#u64).val = max alignment.val 1 := by
        simp [core.cmp.impls.OrdU64.max]
        (split <;> simp_all); omega
      simp only [lift,bind_ok]
      generalize core.cmp.impls.OrdU64.max alignment 1#u64 = al at least
      obtain ⟨n,two⟩ := pow _ (List.mem_of_getElem? here)
      dsimp only at two
      refine Gives.step fun base up => ?_
      obtain ⟨above,near,even⟩ := align_up_exact size al ⟨n,by rw [least,two]⟩ (by omega) base up
      rw [least] at even near
      refine Gives.step fun bases1 set_ => Gives.step fun got1 read => ?_
      obtain ⟨inside,seta⟩ := set_array bases1 set_
      have read := at_array got1 read
      rw [seta,List.getElem?_set_self inside] at read
      cases read
      obtain ⟨z,run,wraps,sum⟩ := Straight.plus64 base length (by scalar_tac)
      simp only [run,wraps,lift,bind_ok]
      have other (s : Nat) (ne : s ≠ i.val) : bases1.val[s]? = bases.val[s]? := by
        rw [seta,List.getElem?_set_ne (Ne.symm ne)]
      have mine : bases1.val[i.val]? = some base := by rw [seta,List.getElem?_set_self inside]
      refine Gives.ret ⟨ends'.trans ends,by dsimp only; omega,⟨by have := laid.grows; dsimp only; omega,fun s r lts at_ => ?_,
        fun s t r q b c st tk hr hq hb hc pr pq => ?_⟩,by dsimp only; rw [fwd]; omega,fun s lo hi => ?_⟩
      · dsimp only at lts ⊢
        rw [fwd] at lts
        have := laid.grows
        rcases Nat.lt_succ_iff_lt_or_eq.mp lts with lts | rfl
        · obtain ⟨b,hb,zero,rest_⟩ := laid.each s r lts at_
          refine ⟨b,by rw [other s (by omega)]; exact hb,zero,fun p => ?_⟩
          obtain ⟨x,y,w⟩ := rest_ p
          exact ⟨x,y,by omega⟩
        · rw [here] at at_
          cases at_
          exact ⟨base,mine,fun p => by dsimp only at p; omega,fun _ => ⟨by omega,even,by dsimp only; omega⟩⟩
      · dsimp only at tk hb hc
        rw [fwd] at tk
        rw [other s (by omega)] at hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp tk with tk | rfl
        · rw [other t (by omega)] at hc
          exact laid.apart s t r q b c st tk hr hq hb hc pr pq
        · rw [mine] at hc
          cases hc
          obtain ⟨b',hb',_,rest_⟩ := laid.each s r st hr
          rw [hb] at hb'
          cases hb'
          have := (rest_ pr).2.2
          omega
      · dsimp only at lo ⊢
        rw [other s (by omega)]
        exact rest s (by omega) hi
    · rename_i none_
      have none_ : length.val = 0 := by
        have : ¬(0#u64 : Std.U64).val < length.val := by simpa [UScalar.lt_equiv] using none_
        have : (0#u64 : Std.U64).val = 0 := rfl
        omega
      refine Gives.ret ⟨ends'.trans ends,by dsimp only; omega,⟨laid.grows,fun s r lts at_ => ?_,fun s t r q b c st tk hr hq hb hc pr pq => ?_⟩,
        by dsimp only; rw [fwd]; omega,fun s lo hi => rest s (by dsimp only at lo; omega) hi⟩
      · dsimp only at lts ⊢
        rw [fwd] at lts
        rcases Nat.lt_succ_iff_lt_or_eq.mp lts with lts | rfl
        · exact laid.each s r lts at_
        · rw [here] at at_
          cases at_
          exact ⟨b0,hb0,fun _ => vb0,fun p => by dsimp only at p; omega⟩
      · dsimp only at tk hb hc
        rw [fwd] at tk
        rcases Nat.lt_succ_iff_lt_or_eq.mp tk with tk | rfl
        · exact laid.apart s t r q b c st tk hr hq hb hc pr pq
        · rw [here] at hq
          cases hq
          dsimp only at pq
          omega

def at_ {α : Type} (value : α → Nat) (l : List α) (s : Nat) : Nat := (l[s]?.map value).getD 0

/-- So two rows of different shards do not overlap (`rows_apart`). -/
theorem laid_apart {shards : Std.Usize} {rs : List Region} {first size : Nat} {bases : List Std.U64} (all : rs.length = shards.val)
    (h : Laid rs first bases shards.val size) : bald_layout_bin_merge_dedup.Laid (at_ (·.1.val) rs) (at_ (·.val) bases) := by
  refine ⟨fun s t lt ps pt => ?_⟩
  unfold at_ at ps pt ⊢
  cases hr : rs[s]? with
  | none => simp [hr] at ps
  | some r =>
    cases hq : rs[t]? with
    | none => simp [hq] at pt
    | some q =>
      have ls := (List.getElem?_eq_some_iff.mp hr).1
      have lt' := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨b,hb,_⟩ := h.each s r (by omega) hr
      obtain ⟨c,hc,_⟩ := h.each t q (by omega) hq
      rw [hr] at ps
      rw [hq] at pt
      rw [hb,hc]
      exact h.apart s t r q b c lt (by omega) hr hq hb hc ps pt

#print axioms lay_shards_sound
#print axioms laid_apart
end bald_layout_bin_merge_finish
