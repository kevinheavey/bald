import ShardBases
import MergeShelf

/-! Every output name gets the regions of its own shards, behind the other contents of its
output section or before them. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range range_returns read_slice at_slice got_returns push_returns slice_mut small_size Returns)
open bald_layout_merge_types (OutputSectionId OutputSection)
open bald_layout_bin_merge_finish.bald_layout_bin_merge_names (MergeNameId)

/-- They are the ends and the largest alignments that `merge_shard` or `place_groups` leaves in each shard. -/
def OfShards {count : Std.Usize} (shards : List bald_layout_bin_merge_dedup.ShardDedup) (n : Nat) (regions : Array Region count) : Prop :=
  ∀ sh < count.val, ∃ s sz al, shards[sh]? = some s ∧ s.sizes.val[n]? = some sz ∧ s.aligns.val[n]? = some al ∧ regions.val[sh]? = some (sz,al)

theorem name_regions_ends (count : Std.Usize) (shards : Slice bald_layout_bin_merge_dedup.ShardDedup) (n : Std.Usize) (all : count.val ≤ shards.val.length)
    (names : ∀ s ∈ shards.val, n.val < s.sizes.val.length ∧ n.val < s.aligns.val.length) :
    Ends (bald_layout_bin_merge_dedup.name_regions count shards n) (OfShards shards.val n.val) := by
  unfold bald_layout_bin_merge_dedup.name_regions
  have spec := core.array.from_fn.spec count (bald_layout_bin_merge_dedup.name_regions.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairU64U64 count) (shards,n)
    (fun _ g => g = (shards,n)) (fun sh p => ∃ s, shards.val[sh]? = some s ∧ s.sizes.val[n.val]? = some p.1 ∧ s.aligns.val[n.val]? = some p.2) rfl
    fun sh g lt same => ?_
  · obtain ⟨r,run,each⟩ := Straight.result spec
    refine ⟨r,run,fun sh lt => ?_⟩
    have inside : sh < r.val.length := by rw [r.property]; exact lt
    obtain ⟨s,one,two,three⟩ := each sh inside
    exact ⟨s,_,_,one,two,three,List.getElem?_eq_getElem inside⟩
  · subst same
    obtain ⟨s,got_⟩ := read_slice (v := shards) (i := sh) (by omega)
    have here := at_slice s got_
    obtain ⟨one,two⟩ := names s (List.mem_of_getElem? here)
    obtain ⟨sz,run1⟩ := got_returns one
    obtain ⟨al,run2⟩ := got_returns two
    have at1 := got sz run1
    have at2 := got al run2
    simp only [bald_layout_bin_merge_dedup.name_regions.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairU64U64,bald_layout_bin_merge_dedup.name_regions.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairU64U64.call_mut,
      uncurry,got_,run1,run2,bind_ok]
    exact (WP.spec_ok _).mpr ⟨⟨s,here,at1,at2⟩,rfl⟩


theorem index_mut_returns {T : Type} {v : Slice T} {i : Std.Usize} (lt : i.val < v.val.length) : Returns (Slice.index_mut_usize v i) := by
  obtain ⟨x,run⟩ := read_slice lt
  exact ⟨(x,v.set i),by simp only [Slice.index_mut_usize,run,bind_ok,bind_tc_ok]⟩

/-- Name `id` has its shards in section `x`, which was `old` before. -/
def PlacedName {shards : Std.Usize} (all : List bald_layout_bin_merge_dedup.ShardDedup) (id : Nat) (old : OutputSection) (new : Option OutputSection)
    (bases : Option (Array Std.U64 shards)) : Prop :=
  ∃ (regions : Array Region shards) (first : Nat) (size : Std.U64) (b : Array Std.U64 shards), OfShards all id regions ∧ (first = old.size.val ∨ first = 0) ∧
    new = some {old with size} ∧ bases = some b ∧ size.val < 2^32 ∧ Laid regions.val first b.val shards.val size.val

/-- If no section is too large, this holds for each name. -/
theorem place_names_ends {shards : Std.Usize} (all : Slice bald_layout_bin_merge_dedup.ShardDedup) (names : Slice (Option MergeNameId))
    (sections : Slice OutputSection) (bases : Slice (Array Std.U64 shards)) (behind : alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64))
    (enough : shards.val ≤ all.val.length) (size : names.val.length ≤ sections.val.length) (few : behind.val.length + names.val.length < Std.Usize.max)
    (small : names.val.length < 2^32)
    (known : ∀ (x : Nat) (id : MergeNameId), names.val[x]? = some (some id) → id.val < bases.val.length ∧
      ∀ s ∈ all.val, id.val < s.sizes.val.length ∧ id.val < s.aligns.val.length)
    (apart : ∀ (x y : Nat) (a b : MergeNameId), names.val[x]? = some (some a) → names.val[y]? = some (some b) → a.val = b.val → x = y)
    (pow : ∀ s ∈ all.val, ∀ a ∈ s.aligns.val, ∃ k, max a.val 1 = 2^k)
    (room : ∀ (x : Nat) (id : MergeNameId) (sec : OutputSection) (regions : Array Region shards), names.val[x]? = some (some id) →
      sections.val[x]? = some sec → OfShards all.val id.val regions → sec.size.val + need regions.val 0 < 2^64) :
    Ends (place_names all names sections bases behind) fun r => r.1 = none → ∀ (x : Nat) (id : MergeNameId) (sec : OutputSection),
      names.val[x]? = some (some id) → sections.val[x]? = some sec → PlacedName all.val id.val sec (r.2.1.val[x]?) (r.2.2.1.val[id.val]?) := by
  unfold place_names place_names_loop
  have len : (Slice.len names).val = names.val.length := by simp
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Slice OutputSection × Slice (Array Std.U64 shards) ×
      alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64) => ∃ k, k ≤ names.val.length ∧ x.1.start.val = k ∧ x.1.end.val = names.val.length ∧
      x.2.1.val.length = sections.val.length ∧ x.2.2.1.val.length = bases.val.length ∧ x.2.2.2.val.length ≤ behind.val.length + k ∧
      (∀ y, k ≤ y → x.2.1.val[y]? = sections.val[y]?) ∧ ∀ y < k, ∀ (id : MergeNameId) (sec : OutputSection), names.val[y]? = some (some id) →
        sections.val[y]? = some sec → PlacedName all.val id.val sec (x.2.1.val[y]?) (x.2.2.1.val[id.val]?))
    (fun x => names.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,len,rfl,rfl,Nat.le_refl _,fun _ _ => rfl,fun y lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨range,secs,bs,beh⟩ ⟨k,within,at_,stop,len1,len2,len3,later,found⟩
  dsimp only at at_ stop len1 len2 len3 later found
  unfold place_names_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = names.val.length := by have := over rfl; omega
    exact Ends.ret fun _ y id sec at1 at2 => found y (List.getElem?_eq_some_iff.mp at1).1 id sec at1 at2
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine (read_slice (by omega)).step fun entry entry_ => ?_
    have entry_ := at_slice entry entry_
    rw [at_] at entry_
    cases entry with
    | none =>
      refine Ends.ret ⟨⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,len1,len2,by dsimp only; omega,
        fun y le => later y (by omega),fun y lt' id sec at1 at2 => found y ?_ id sec at1 at2⟩,by dsimp only; omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
      · exact lt'
      · rw [entry_] at at1; cases at1
    | some id =>
      obtain ⟨low,rows⟩ := known k id entry_
      have here : k < secs.val.length := by omega
      obtain ⟨sec,sec_⟩ : ∃ sec, secs.val[k]? = some sec := ⟨_,List.getElem?_eq_getElem here⟩
      have was : sections.val[k]? = some sec := by rw [← later k (Nat.le_refl _)]; exact sec_
      dsimp only
      refine (read_slice (by omega)).step fun os os_ => ?_
      have os_ := at_slice os os_
      rw [at_,sec_] at os_
      cases os_
      simp only [MergeNameId.index,bind_ok]
      have cast := small_size id
      refine (name_regions_ends shards all (UScalar.cast .Usize id) enough (fun s ms => by rw [cast]; exact rows s ms)).step fun regions made => ?_
      rw [cast] at made
      refine (place_name_ends sec.size regions (fun r mr => ?_) (room k id sec regions entry_ was made)).step fun p placed => ?_
      · obtain ⟨sh,h⟩ := List.mem_iff_getElem?.mp mr
        have lt := (List.getElem?_eq_some_iff.mp h).1
        rw [regions.property] at lt
        obtain ⟨s,sz,al,h1,h2,h3,h4⟩ := made sh lt
        rw [h] at h4
        cases h4
        exact pow s (List.mem_of_getElem? h1) al (List.mem_of_getElem? h3)
      cases p with
      | none => exact Ends.ret fun no => by cases no
      | some p =>
        obtain ⟨b,size_,others⟩ := p
        obtain ⟨below,laid⟩ := placed b size_ others rfl
        dsimp only
        refine (index_mut_returns (by rw [cast,len2]; exact low)).step fun r1 r1_ => ?_
        have put1 := (slice_mut r1 r1_).2
        refine (index_mut_returns (by omega)).step fun r2 r2_ => ?_
        obtain ⟨got2,put2⟩ := slice_mut r2 r2_
        obtain ⟨_,back1⟩ := r1
        obtain ⟨s2,back2⟩ := r2
        dsimp only at put1 got2 put2 ⊢
        rw [at_,sec_] at got2
        cases got2
        rw [cast] at put1
        have state (beh' : alloc.vec.Vec (OutputSectionId × Std.U64 × Std.U64)) (long : beh'.val.length ≤ behind.val.length + (k+1)) :
            (∃ j, j ≤ names.val.length ∧ range1.start.val = j ∧ range1.end.val = names.val.length ∧
              (back2 {sec with size := size_}).val.length = sections.val.length ∧ (back1 b).val.length = bases.val.length ∧
              beh'.val.length ≤ behind.val.length + j ∧ (∀ y, j ≤ y → (back2 {sec with size := size_}).val[y]? = sections.val[y]?) ∧
              ∀ y < j, ∀ (id : MergeNameId) (sec' : OutputSection), names.val[y]? = some (some id) → sections.val[y]? = some sec' →
                PlacedName all.val id.val sec' ((back2 {sec with size := size_}).val[y]?) ((back1 b).val[id.val]?)) := by
          refine ⟨k+1,by omega,by omega,by rw [same]; exact stop,by rw [put2,List.length_set]; exact len1,by rw [put1,List.length_set]; exact len2,long,
            fun y le => ?_,fun y lt' id' sec' at1 at2 => ?_⟩
          · rw [put2,at_,List.getElem?_set_ne (by omega)]
            exact later y (by omega)
          · rw [put1,put2,at_]
            rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with less | rfl
            · rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (fun eq => absurd (apart _ _ _ _ entry_ at1 eq) (by omega))]
              exact found y less id' sec' at1 at2
            · rw [entry_] at at1
              cases at1
              rw [was] at at2
              cases at2
              refine ⟨regions,if others then 0 else sec.size.val,size_,b,made,by cases others <;> simp,?_,?_,below,laid⟩
              · rw [List.getElem?_set_self (by omega)]
              · rw [List.getElem?_set_self (by omega)]
        split
        · have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by rw [small_size]; rfl
          have le : range.start ≤ UScalar.cast .Usize core.num.U32.MAX := by rw [UScalar.le_equiv,top]; omega
          simp only [OutputSectionId.from_usize_unchecked,lift,bind_ok,massert,le,ite_true]
          refine (read_slice (by rw [put2,List.length_set]; omega)).step fun os os_ => ?_
          refine (push_returns (by omega)).step fun beh' put => ?_
          have put := congrArg List.length (pushed beh' put)
          rw [List.length_append] at put
          simp only [List.length_cons,List.length_nil] at put
          exact Ends.ret ⟨state beh' (by omega),by dsimp only; omega⟩
        · exact Ends.ret ⟨state beh (by omega),by dsimp only; omega⟩

#print axioms name_regions_ends
#print axioms place_names_ends
end bald_layout_bin_merge_finish
