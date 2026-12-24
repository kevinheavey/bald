import MergeBucket

/-! A record of a good scan has the length of its fragment, also when that is
too long for the bits beside the hash. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core

theorem search_equal {F T : Type} (cmp : core.ops.function.FnMut F T Ordering) (s : Slice T) (size : Nat) :
    ∀ (f : F) (base : Nat) (bound : base + size ≤ s.val.length),
      Gives (core.slice.Slice.binary_search_by.search cmp s f base size bound) fun r => ∀ i, r = .Ok i →
        ∃ x f' f'', s.val[i.val]? = some x ∧ cmp.call_mut f' x = ok (.eq,f'') := by
  induction size using Nat.strong_induction_on with
  | ind size ih =>
    intro f base bound
    rw [core.slice.Slice.binary_search_by.search]
    split
    · refine Gives.step fun r _ => ?_
      exact ih _ (by omega) _ _ _
    · split
      · refine Gives.step fun r called => ?_
        obtain ⟨o,f'⟩ := r
        cases o
        · exact Gives.ret fun i no => by cases no
        · refine Gives.ret fun i eq => ?_
          cases eq
          exact ⟨_,f,f',by simp [List.getElem?_eq_getElem (show base < s.val.length by omega)],called⟩
        · exact Gives.ret fun i no => by cases no
      · exact Gives.ret fun i no => by cases no

theorem at_sound (long : Slice LongFrag) (in_off : Std.U32) :
    Gives (LongFrag.at long in_off) fun len => ∃ l ∈ long.val, l.in_off = in_off ∧ l.len = len := by
  unfold LongFrag.at
  refine Gives.step fun r found => Gives.step fun i got_ => Gives.step fun l here => Gives.ret ?_
  have : r = .Ok i := by
    cases r with
    | Ok j => simpa [core.result.Result.expect] using got_
    | Err j => simp [core.result.Result.expect] at got_
  obtain ⟨x,f',f'',at_,equal⟩ := search_equal _ long _ () 0 _ r found i this
  have here := at_slice l here
  rw [at_] at here
  cases here
  refine ⟨l,List.mem_of_getElem? at_,?_,rfl⟩
  dsimp only [core.slice.Slice.binary_search_by_key.compare] at equal
  obtain ⟨p,keyed,equal⟩ := bound equal
  have keyed : p = (l.in_off,()) := by
    simpa [LongFrag.at.closure.Insts.CoreOpsFunctionFnMutTupleShared1LongFragU32.call_mut,eq_comm] using keyed
  subst keyed
  obtain ⟨c,compared,equal⟩ := bound equal
  have equal : c = .eq := by
    simp only [ok.injEq,Prod.mk.injEq] at equal
    exact equal.1
  subst equal
  have compared : l.in_off.val = in_off.val := by simpa [core.cmp.OrdU32,core.cmp.impls.OrdU32.cmp] using compared
  exact (UScalar.eq_equiv _ _).mpr compared

theorem low_bits (h2 : Std.U64) (len : Std.U32) :
    Gives (FragScan.identity h2 len) fun id => id.val % 2048 = min len.val 2047 := by
  unfold FragScan.identity
  simp only [order_long,lift,bind_ok]
  refine Gives.ret ?_
  have least : (core.convert.num.FromU64U32.from (core.cmp.impls.OrdU32.min len (core.convert.num.FromU32U16.from 2047#u16))).val =
      min len.val 2047 := by
    simp [core.cmp.impls.OrdU32.min]
    split
    · simp; omega
    · omega
  have none_ : (~~~core.convert.num.FromU64U16.from 2047#u16 : Std.U64).val % 2^11 = 0 := by decide +kernel
  rw [UScalar.val_or,UScalar.val_and,least,show 2048 = 2^11 from rfl,Nat.or_mod_two_pow,Nat.and_mod_two_pow,none_,Nat.and_zero,Nat.zero_or]
  exact Nat.mod_eq_of_lt (by omega)

theorem short_length (r : FragScan) : (UScalar.cast .U32 r.id &&& core.convert.num.FromU32U16.from 2047#u16 : Std.U32).val = r.id.val % 2048 := by
  rw [UScalar.val_and,UScalar.cast_val_eq]
  have : (core.convert.num.FromU32U16.from 2047#u16 : Std.U32).val = 2^11 - 1 := by decide +kernel
  rw [this,Nat.and_two_pow_sub_one_eq_mod]
  show r.id.val % 2^32 % 2^11 = _
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- The long fragments have the starts and lengths of the scan. -/
theorem mem_longs {st : List FragStage} : ∀ {k : Nat} {p : Nat × Nat}, p ∈ longs st k → ∃ j f, st[j]? = some f ∧ p = (startOf st j,f.len.val)
  | 0, _, m => nomatch m
  | k+1, p, m => by
    simp only [longs,List.mem_append] at m
    rcases m with m | m
    · exact mem_longs m
    · split at m
      · rename_i f at_
        split at m
        · exact ⟨k,f,at_,by simpa using m⟩
        · simp at m
      · simp at m

theorem start_unique {st : List FragStage} (filled : ∀ f ∈ st, 0 < f.len.val) {j k : Nat} {f g : FragStage} (aj : st[j]? = some f)
    (ak : st[k]? = some g) (same : startOf st j = startOf st k) : j = k := by
  have step {i : Nat} {e : FragStage} (at_ : st[i]? = some e) {l : Nat} (lt : i < l) : startOf st i < startOf st l := by
    have := start_mono st (Nat.succ_le_of_lt lt)
    rw [start_step at_] at this
    have := filled e (List.mem_of_getElem? at_)
    omega
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · have := step aj lt; omega
  · exact eq
  · have := step ak gt; omega

theorem length_exact {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) {k : Nat} {f : FragStage} (at_ : st[k]? = some f) {r : FragScan} {start : Std.U32}
    (made : FragScan.new f.h f.h2 start f.len = ok r) (begins : start.val = startOf st k) :
    Gives (FragScan.len r sec.long) fun l => l = f.len := by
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
  · rename_i eq
    intro l ran
    obtain ⟨x,mx,here,rfl⟩ := at_sound _ _ l ran
    have : (x.in_off.val,x.len.val) ∈ longs st st.length := by
      rw [← good.long]
      exact List.mem_map_of_mem mx
    obtain ⟨j,e,aj,eq⟩ := mem_longs this
    simp only [Prod.mk.injEq] at eq
    obtain rfl := start_unique filled aj at_ (by rw [← eq.1,here,begins])
    rw [at_] at aj
    cases aj
    exact (UScalar.eq_equiv _ _).mpr eq.2
  · rename_i no
    refine Gives.ret ((UScalar.eq_equiv _ _).mpr ?_)
    rw [short]
    have : ¬min f.len.val 2047 = 2047 := by
      intro h
      apply no
      apply (UScalar.eq_equiv _ _).mpr
      rw [short,h]
      rfl
    omega

#print axioms length_exact
end bald_layout_bin_merge_dedup
