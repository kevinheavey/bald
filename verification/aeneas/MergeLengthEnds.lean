import MergeLength
import MergeDedupEnds

/-! The length of every record of a good scan is found. The long fragments are
listed in input order, so the search over their starts does not miss one. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core

theorem longs_sorted {st : List FragStage} (filled : ∀ f ∈ st, 0 < f.len.val) : ∀ k, (longs st k).Pairwise fun a b => a.1 < b.1
  | 0 => .nil
  | k+1 => by
    simp only [longs]
    refine List.pairwise_append.mpr ⟨longs_sorted filled k,?_,fun a ma b mb => ?_⟩
    · split
      · split <;> simp
      · simp
    · split at mb
      · rename_i f at_
        split at mb
        · obtain rfl := List.mem_singleton.mp mb
          have go : ∀ k (p : Nat × Nat), p ∈ longs st k → p.1 < startOf st k := by
            intro k
            induction k with
            | zero => intro p mp; cases mp
            | succ k ih =>
              intro p mp
              have up : startOf st k ≤ startOf st (k+1) := start_mono st (Nat.le_succ k)
              simp only [longs,List.mem_append] at mp
              rcases mp with mp | mp
              · exact Nat.lt_of_lt_of_le (ih p mp) up
              · split at mp
                · rename_i f at_
                  split at mp
                  · obtain rfl := List.mem_singleton.mp mp
                    rw [start_step at_]
                    have := filled f (List.mem_of_getElem? at_)
                    dsimp only; omega
                  · cases mp
                · cases mp
          exact go k a ma
        · cases mb
      · cases mb

theorem at_ends (long : Slice LongFrag) (sorted : long.val.Pairwise fun a b => a.in_off.val < b.in_off.val) {j : Nat} {x : LongFrag}
    (at_ : long.val[j]? = some x) : LongFrag.at long x.in_off = ok x.len := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have eq := (List.getElem?_eq_some_iff.mp at_).2
  have most := long.property
  unfold LongFrag.at core.slice.Slice.binary_search_by_key
  rw [core.slice.Slice.binary_search_by.eq _ long () j (j+1) (by omega) (by omega) (by
    intro i li
    dsimp only [core.slice.Slice.binary_search_by_key.compare]
    simp only [LongFrag.at.closure.Insts.CoreOpsFunctionFnMutTupleShared1LongFragU32.call_mut,bind_ok,uncurry,core.cmp.OrdU32,core.cmp.impls.OrdU32.cmp]
    rw [List.pairwise_iff_getElem] at sorted
    rcases Nat.lt_trichotomy i j with less | same | more
    · have := sorted i j li lt less
      rw [eq] at this
      simp [less,compare,compareOfLessAndEq,this]
    · subst same
      simp [eq,compare,compareOfLessAndEq]
    · have := sorted j i lt li more
      rw [eq] at this
      have a : ¬i < j := by omega
      have b : ¬i < j + 1 := by omega
      have c : ¬(long.val[i]).in_off.val < x.in_off.val := by omega
      have d : (long.val[i]).in_off.val ≠ x.in_off.val := by omega
      simp [a,b,c,d,compare,compareOfLessAndEq])]
  simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_succ_self,ite_true,Nat.add_sub_cancel,bind_ok,core.result.Result.expect]
  simp [Slice.index_usize,at_]

theorem length_ends {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) {k : Nat} {f : FragStage} (at_ : st[k]? = some f) {r : FragScan} {start : Std.U32}
    (made : FragScan.new f.h f.h2 start f.len = ok r) (begins : start.val = startOf st k) : FragScan.len r sec.long = ok f.len := by
  suffices h : Returns (FragScan.len r sec.long) by
    obtain ⟨l,run⟩ := h
    rw [run,length_exact good filled at_ made begins l run]
  unfold FragScan.new at made
  obtain ⟨id,named,made⟩ := bound made
  have made := (show _ = r by simpa using made)
  subst made
  have low := low_bits f.h2 f.len id named
  unfold FragScan.len
  simp only [order_long,lift,bind_ok]
  have short := short_length ⟨f.h,id,start⟩
  dsimp only at short ⊢
  rw [low] at short
  split
  swap
  · exact ⟨_,rfl⟩
  rename_i yes
  have big : 2047 ≤ f.len.val := by
    have := congrArg UScalar.val yes
    rw [short] at this
    have : min f.len.val 2047 = 2047 := this
    omega
  have listed : (startOf st k,f.len.val) ∈ longs st st.length := by
    refine (longs_grow st (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp at_).1)).subset ?_
    show _ ∈ longs st (k+1)
    rw [longs_step at_,ite_eq_left big]
    simp
  rw [← good.long] at listed
  obtain ⟨x,mx,same⟩ := List.mem_map.mp listed
  simp only [Prod.mk.injEq] at same
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp mx
  have sorted := longs_sorted filled st.length
  rw [← good.long,List.pairwise_map] at sorted
  have : start = x.in_off := UScalar.eq_of_val_eq (by omega)
  rw [this]
  exact ⟨_,at_ends _ sorted here⟩

/-- So a section's records can be merged (`dedup_hashed_ends`, `dedup_exact_ends`). -/
theorem scan_cuts {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) (data : Slice Std.U8) (whole : startOf st st.length ≤ data.val.length) (size : FragScan → Nat) (own : List FragScan)
    (records : ∀ r ∈ own, ∃ k f start, st[k]? = some f ∧ FragScan.new f.h f.h2 start f.len = ok r ∧ start.val = startOf st k ∧ f.len.val ≤ size r) :
    Cuts data sec.long size own := by
  intro r mr
  obtain ⟨k,f,start,at_,made,begins,fits⟩ := records r mr
  refine ⟨f.len,length_ends good filled at_ made begins,filled f (List.mem_of_getElem? at_),fits,?_⟩
  have upto := start_mono st (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp at_).1)
  rw [start_step at_] at upto
  have : r.in_off = start := by
    unfold FragScan.new at made
    obtain ⟨id,_,made⟩ := bound made
    have made := (show _ = r by simpa using made)
    rw [← made]
  rw [this]
  omega

#print axioms length_ends
#print axioms scan_cuts
end bald_layout_bin_merge_dedup
