import DsoAcceptTable
import DsoLookup

set_option linter.unusedSimpArgs false

/-! `Lookup::distinct`, which tells whether a name has two definitions, returns for each library that the parser accepts. So a walk over
the names of a library never fails because of it, whichever answer it gives. -/
open Aeneas Aeneas.Std Result
open HashedNames (Table)
namespace bald_dynamic
namespace bald_dso_gnu_hash

/-- Two symbols are compared without an error. -/
theorem same_key_gives (l : Lookup) (a b : Std.Usize) : Gives (l.same_key a b) fun _ => True := by
  have versions (m n : Std.U16) : Gives (do
      let o ← l.version_name m
      if core.option.Option.is_some o then
        let o' ← l.version_name n
        core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) o o'
      else ok false) fun _ => True := by
    obtain ⟨o,run,_⟩ := HashedNames.name_exact l m
    obtain ⟨o',run',_⟩ := HashedNames.name_exact l n
    simp only [run,run',Std.bind_ok]
    cases o with
    | none => exact .value trivial
    | some x =>
      cases o' with
      | none => exact ⟨false,rfl,trivial⟩
      | some y => exact ⟨x.val.map UScalar.val == y.val.map UScalar.val,by
          simp [core.option.Option.is_some,core.option.PartialEqOption.eq,core.cmp.impls.PartialEqShared.eq,
            core.slice.cmp.PartialEqSlice.eq_u8],trivial⟩
  obtain ⟨o,first⟩ := visible_gives l a
  obtain ⟨o',second⟩ := visible_gives l b
  unfold Lookup.same_key
  simp only [first,second,Std.bind_ok,lift]
  cases o with
  | none => exact .value trivial
  | some p =>
    cases o' with
    | none => exact .value trivial
    | some q =>
      simp only [HashedNames.u8_ne,Std.bind_ok]
      repeat' first
        | exact .value trivial
        | exact versions _ _
        | refine .either (fun _ => ?_) (fun _ => ?_)

/-- Reading a chain from one of the table's symbols returns. -/
theorem read_chain_gives {g : GnuHash} (table : Table g) (start : Std.Usize) (from_ : g.symoffset.val ≤ start.val)
    (chain : alloc.vec.Vec (Std.U32 × Std.Usize)) (empty : chain.val = []) : Gives (g.read_chain start chain) fun _ => True := by
  obtain ⟨o,offset,isO⟩ : ∃ o, GnuHash.impl.symoffset g = ok o ∧ o.val = g.symoffset.val := ⟨_,rfl,by simp⟩
  unfold GnuHash.read_chain
  simp only [offset,Std.bind_ok]
  unfold GnuHash.read_chain_loop
  refine loop_gives (fun x => o.val ≤ x.1.val ∧ x.2.val.length ≤ x.1.val) (fun x => Std.Usize.max - x.1.val) (fun _ => True) ?_ (start,chain)
    ⟨by simp only; omega,by simp [empty]⟩
  rintro ⟨i,c⟩ ⟨above,few⟩
  simp only at above few
  obtain ⟨d,sub,sub',isD⟩ := Straight.minusSize i o above
  simp only [GnuHash.read_chain_loop.body,sub,sub',Std.bind_ok,HashedNames.get_index,lift]
  cases here : g.chains.val[d.val]? with
  | none => exact .value trivial
  | some v =>
    have inside := (List.getElem?_eq_some_iff.mp here).1
    have room : i.val + 1 ≤ Std.Usize.max := by have := table.chains; omega
    obtain ⟨c',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec c (v ||| 1#u32,i) (by omega))
    obtain ⟨n,add,add',isN⟩ := Straight.plusSize i 1#usize (by simpa using room)
    have isN : n.val = i.val + 1 := isN
    simp only [push,add,add',Std.bind_ok]
    refine .either (fun _ => .value trivial) fun _ => ?_
    exact .value ⟨⟨by simp only; omega,by simp only [is,List.length_append,List.length_singleton]; omega⟩,by simp only; omega⟩

/-- A round of a loop over a slice: there is a next item, or the loop ends. -/
private theorem step {T : Type} (s : Slice T) (i : Nat) : (∃ x, i < s.val.length ∧ core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩)) ∨
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  cases h : s.val.drop i with
  | nil => exact .inr (LoopRounds.noItem s i h)
  | cons x xs =>
    refine .inl ⟨x,?_,(LoopRounds.item s i x xs h).1⟩
    by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h

theorem repeats_gives (l : Lookup) (chain : Slice (Std.U32 × Std.Usize)) : Gives (l.repeats chain) fun _ => True := by
  have inner (value first) (s : Slice (Std.U32 × Std.Usize)) :
      Gives (Lookup.repeats_loop0_loop0 l ⟨s,0⟩ l.versym l.first_global l.sparc l.hash value first) fun _ => True := by
    unfold Lookup.repeats_loop0_loop0
    refine loop_gives (fun x => x.slice = s) (fun x => s.val.length - x.i) (fun _ => True) ?_ _ rfl
    rintro ⟨s',i⟩ is
    simp only at is
    subst is
    unfold Lookup.repeats_loop0_loop0.body
    rcases step s' i with ⟨⟨other,second⟩,lt,run⟩ | run
    · simp only [run,Std.bind_ok,uncurry]
      refine .either (fun _ => (same_key_gives l first second).next fun b _ _ => .either (fun _ => .value trivial) fun _ => .value ⟨rfl,?_⟩)
        fun _ => .value ⟨rfl,?_⟩ <;> (simp only; omega)
    · simp only [run,Std.bind_ok,uncurry]; exact .value trivial
  unfold Lookup.repeats Lookup.repeats_loop0
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,Std.bind_ok]
  refine loop_gives (fun x => x.iter.slice = chain ∧ x.count.val = x.iter.i) (fun x => chain.val.length - x.iter.i) (fun _ => True) ?_ _ ⟨rfl,rfl⟩
  rintro ⟨⟨chain',i⟩,n⟩ ⟨is,isN⟩
  simp only at is isN
  subst is
  unfold Lookup.repeats_loop0.body core.iter.adapters.enumerate.IteratorEnumerate.next
  rcases step chain' i with ⟨⟨value,first⟩,lt,run⟩ | run
  · obtain ⟨m,add,add',isM⟩ := Straight.plusSize n 1#usize (by have := chain'.property; scalar_tac)
    obtain ⟨s,cut⟩ := bald_dso_tables.from_ (d := chain') (a := m) (by have : m.val = n.val + 1 := isM; omega)
    simp only [run,add,add',lift,cut,Std.bind_ok,uncurry,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact (inner value first s).next fun b _ _ => .either (fun _ => .value trivial) fun _ => .value ⟨⟨rfl,isM.trans (by simp [isN])⟩,by simp only; omega⟩
  · simp only [run,Std.bind_ok,uncurry]; exact .value trivial

/-- A backwards check stays in the chain table, including when a bucket
starts late or is never visited. -/
theorem check_earlier_gives (l : Lookup) {g : GnuHash} (table : Table g)
    (pos : Std.Usize) (inside : pos.val < g.chains.val.length) (value : Std.U32) :
    Gives (l.check_earlier g pos value) fun _ => True := by
  obtain ⟨o,offset,isO⟩ : ∃ o, GnuHash.impl.symoffset g = ok o ∧ o.val = g.symoffset.val := ⟨_,rfl,by simp⟩
  have room := table.chains
  unfold Lookup.check_earlier Lookup.check_earlier_loop
  refine loop_gives (fun i => i.val ≤ pos.val) UScalar.val (fun _ => True) ?_ _ (le_refl _)
  intro i le
  unfold Lookup.check_earlier_loop.body
  refine .either (fun ne => ?_) (fun _ => .value trivial)
  rw [bne_iff_ne] at ne
  obtain ⟨j,sub,sub',isJ⟩ := Straight.minusSize i 1#usize (by scalar_tac)
  have isJ : j.val = i.val - 1 := isJ
  have positive : 0 < i.val := by scalar_tac
  have within : j.val < g.chains.val.length := by omega
  obtain ⟨w,read,_⟩ := Straight.result (Slice.index_usize_spec g.chains j within)
  obtain ⟨d,back,back',_⟩ := Straight.minusSize pos j (by omega)
  obtain ⟨a,add,add',_⟩ := Straight.plusSize o j (by omega)
  obtain ⟨b,last,last',_⟩ := Straight.plusSize o pos (by omega)
  simp only [sub,sub',read,back,back',offset,add,add',last,last',lift,Std.bind_ok]
  refine .either (fun _ => .value trivial) fun _ => ?_
  refine .either (fun _ => .value trivial) fun _ => ?_
  refine .either (fun _ => ?_) (fun _ => .value ⟨by omega,by omega⟩)
  exact (same_key_gives l a b).next fun _ _ _ =>
    .either (fun _ => .value trivial) fun _ => .value ⟨by omega,by omega⟩

/-- Each word contributes one of 64 possible bits. A repeated bit
can trigger a backwards check at an index in the slice. -/
theorem no_pairs_gives (l : Lookup) {g : GnuHash} (table : Table g) :
    Gives (l.no_pairs g) fun _ => True := by
  unfold Lookup.no_pairs Lookup.no_pairs_loop
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,Std.bind_ok]
  refine loop_gives (fun x => x.1.iter.slice = g.chains ∧ x.1.count.val = x.1.iter.i)
    (fun x => g.chains.val.length - x.1.iter.i) (fun _ => True) ?_ _ ⟨rfl,rfl⟩
  rintro ⟨⟨⟨s,i⟩,n⟩,seen⟩ ⟨is,isN⟩
  simp only at is isN
  subst s
  unfold Lookup.no_pairs_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
  rcases step g.chains i with ⟨word,lt,run⟩ | run
  · obtain ⟨m,add,add',isM⟩ := Straight.plusSize n 1#usize (by have := g.chains.property; scalar_tac)
    let top : Std.U32 := ⟨word.bv >>> 26⟩
    have right : word >>> 26#i32 = ok top := Straight.shr word 26#i32 (by decide)
    have wrap : Std.U32.wrapping_shr word (IScalar.hcast .U32 26#i32) = top :=
      Straight.shrU32 word 26#i32 (by decide)
    have low : top.val < 64 := by
      show (word.bv >>> 26).toNat < 64
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have := word.bv.isLt
      omega
    simp only [run,add,add',lift,right,wrap,Straight.shlBy 1#u64 top low,Straight.shlU64By 1#u64 top low,Std.bind_ok,uncurry]
    have within : n.val < g.chains.val.length := by omega
    repeat' first
      | exact .value trivial
      | exact .value ⟨⟨rfl,isM.trans (by simp [isN])⟩,by simp only; omega⟩
      | refine .either (fun _ => ?_) (fun _ => ?_)
      | refine (check_earlier_gives l table n within _).next fun _ _ _ => ?_
  · simp only [run,Std.bind_ok,uncurry]; exact .value trivial

/-- **Whether no name has two definitions is known for each table that Bald accepts.** -/
theorem distinct_gives (l : Lookup) (table : ∀ g, l.hash = some g → Table g) : ∃ b, l.distinct = ok b := by
  suffices gives : Gives l.distinct fun _ => True from gives.imp fun _ h => h.1
  unfold Lookup.distinct
  cases has : l.hash with
  | none => exact .value trivial
  | some g =>
    have table := table g has
    refine (no_pairs_gives l table).next fun _ _ _ => .either (fun _ => .value trivial) fun _ => ?_
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,Std.bind_ok]
    unfold Lookup.distinct_loop
    refine loop_gives (fun x => x.1.slice = g.buckets) (fun x => g.buckets.val.length - x.1.i) (fun _ => True) ?_ _ rfl
    rintro ⟨⟨buckets,i⟩,chain⟩ is
    simp only at is
    subst is
    unfold Lookup.distinct_loop.body
    rcases step g.buckets i with ⟨start,lt,run⟩ | run
    · obtain ⟨o,offset,isO⟩ : ∃ o, GnuHash.impl.symoffset g = ok o ∧ o.val = g.symoffset.val := ⟨_,rfl,by simp⟩
      simp only [run,Std.bind_ok,uncurry,lift]
      refine .either (fun _ => .value ⟨rfl,by simp only; omega⟩) fun _ => ?_
      refine Gives.next (P := fun v => v = o) ⟨o,offset,rfl⟩ fun _ _ e => ?_
      subst e
      refine .either (fun _ => .value ⟨rfl,by simp only; omega⟩) fun above => ?_
      refine Gives.next (P := fun v => v.val = []) ⟨_,rfl,rfl⟩ fun _ _ empty => ?_
      refine (read_chain_gives table _ (by rw [← isO]; exact Nat.le_of_not_lt above) _ empty).next fun c _ _ => ?_
      have back : { l with hash := some g } = l := by rw [← has]
      refine Gives.next (P := fun _ => True) ?_ fun b _ _ => .either (fun _ => .value trivial) fun _ => .value ⟨rfl,by simp only; omega⟩
      have := repeats_gives l (alloc.vec.Vec.deref c)
      rw [← back] at this
      exact this
    · simp only [run,Std.bind_ok,uncurry]; exact .value trivial

#print axioms check_earlier_gives
#print axioms no_pairs_gives
#print axioms repeats_gives
#print axioms distinct_gives
end bald_dso_gnu_hash

namespace bald_dso_definitions

/-- **A library that the parser returned knows whether a name has two definitions.** -/
theorem exact_gives {σ : Type} [Foreign σ] [Calls σ] {content} {d : bald_dso_definitions.Definitions (σ := σ)} {s : bald_dso_definitions.Source (σ := σ)}
    (parsed : bald_dso_definitions.Parsed content d s) : ∃ b, bald_dso_definitions.Source.impl.exact s = ok b := by
  obtain ⟨b,run⟩ := bald_dso_gnu_hash.distinct_gives s.lookup fun g is => (parsed.table g is).1
  unfold bald_dso_definitions.Source.impl.exact bald_par.Once.get_or_init
  split
  · exact ⟨_,rfl⟩
  · exact ⟨b,run⟩

#print axioms exact_gives
end bald_dso_definitions
end bald_dynamic
