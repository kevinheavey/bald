import MachoOfferSymbol
import MachoLinkMangled
import ParFold

/-! The names that programs leave out are ones that rustc made up. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open MachoOctets (octets octet)
open MachoOfferSymbol (nameOf)
open PartialLoop (bound)
open ParFold (same)
namespace MachoOfferName
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

private theorem slices (x y : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = ok (decide (x.val = y.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  rw [beq_iff_eq,decide_eq_true_iff]
  exact ⟨fun h => List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h,fun h => by rw [h]⟩

theorem starts (s p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p = ok (p.val.isPrefixOf s.val) := by
  unfold core.slice.Slice.starts_with
  have iff : p.val.isPrefixOf s.val = decide (p.val = s.val.take p.val.length) := by
    rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_iff,List.prefix_iff_eq_take]
  split
  · rw [slices,iff,Slice.from_val]
  · rename_i h
    rw [iff]
    have : ¬ p.val = s.val.take p.val.length := fun e => h (by have := congrArg List.length e; simp only [List.length_take] at this; simp only [Slice.length]; omega)
    simp [this]

private theorem from_is {l : Slice Std.U8} {a : Std.Usize} {r} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) l
    { start := a } = ok r) : a.val ≤ l.val.length ∧ r.val = l.val.drop a.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rename_i fits
    obtain rfl := same h
    exact ⟨by scalar_tac,by simp⟩
  · simp at h

private theorem from_ok {l : Slice Std.U8} {a : Std.Usize} (fits : a.val ≤ l.val.length) :
    ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) l { start := a } = ok r ∧ r.val = l.val.drop a.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [ite_eq_left (by scalar_tac)]
  exact ⟨_,rfl,by simp⟩

private theorem part_is {l : Slice Std.U8} {a b : Std.Usize} {r} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l
    { start := a, «end» := b } = ok r) : a.val ≤ b.val ∧ b.val ≤ l.val.length ∧ r.val = (l.val.drop a.val).take (b.val-a.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i fits
    obtain rfl := same h
    exact ⟨by scalar_tac,by scalar_tac,by simp [List.slice]⟩
  · simp at h

/-- What is left of a name after a first part. -/
theorem stripped {n : Std.Usize} (s : Slice Std.U8) (p : Array Std.U8 n) :
    ∃ r, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 s p = ok r ∧
      match r with
      | none => ¬p.val <+: s.val
      | some rest => s.val = p.val ++ rest.val := by
  refine ⟨_,core.slice.Slice.strip_prefix_u8 _ s p (Array.to_slice p) rfl,?_⟩
  have len : (Array.to_slice p).val = p.val := by simp [Array.to_slice]
  split
  · rename_i none_
    split at none_
    · cases none_
    · rename_i other
      intro pre
      exact other (by rw [show (Array.to_slice p).length = p.val.length from congrArg List.length len,len]; exact (List.prefix_iff_eq_take.mp pre).symm)
  · rename_i rest some_
    split at some_
    · rename_i same
      cases some_
      rw [len] at same
      rw [← same]
      simp [Slice.cutAt]
    · cases some_

private theorem numbers (l : List Std.Usize) : memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize.Yields l l := by
  induction l with
  | nil => exact .nil (t := []) rfl
  | cons a l ih => exact .cons rfl ih

private theorem octet_inj : Function.Injective octet := fun a b h => by
  cases a; cases b
  simpa [octet] using h

private theorem octets_prefix {p l : List Std.U8} : octets p <+: octets l ↔ p <+: l :=
  ⟨fun ⟨t,h⟩ => by
    obtain ⟨a,b,rfl,e,_⟩ := List.map_eq_append_iff.mp h.symm
    exact ⟨b,by rw [List.map_injective_iff.mpr octet_inj e]⟩,fun ⟨t,h⟩ => ⟨octets t,by rw [← h]; simp [octets]⟩⟩

/-- A digit, as rustc writes hashes. -/
def digit (c : Std.U8) : Bool := 48 ≤ c.val && c.val ≤ 57 || 97 ≤ c.val && c.val ≤ 102

/-- The last 20 bytes before `n`. -/
private theorem parts {l : List Std.U8} {n : Nat} (room : 20 ≤ n) (inside : n ≤ l.length) (first : [49#u8,55#u8,104#u8] <+: l.drop (n-20))
    (digits : ((l.drop (n-20+3)).take 16).all digit = true) (last : l[n-1]? = some 69#u8) : let h := (l.take n).drop (n-20)
      h.take 3 = [49#u8,55#u8,104#u8] ∧ h.length = 20 ∧ ((h.drop 3).take 16).all digit = true ∧ h.getLast? = some 69#u8 := by
  have cut : (l.take n).drop (n-20) = (l.drop (n-20)).take 20 := by
    rw [List.drop_take]; congr 1; omega
  have size : ((l.drop (n-20)).take 20).length = 20 := by simp; omega
  simp only [cut]
  refine ⟨?_,size,?_,?_⟩
  · rw [List.take_take]
    have := List.prefix_iff_eq_take.mp first
    simpa using this.symm
  · have : ((l.drop (n-20)).take 20 |>.drop 3).take 16 = (l.drop (n-20+3)).take 16 := by
      rw [List.drop_take,List.drop_drop,List.take_take]; rfl
    rw [this]; exact digits
  · rw [List.getLast?_eq_getElem?,size,List.getElem?_take,List.getElem?_drop]
    simpa [show n-20+19 = n-1 by omega] using last

/-- The place of the first `.llvm.`, or the end. -/
def Cut (l : List Std.U8) (n : Nat) : Prop :=
  n ≤ l.length ∧ (∀ j < n, ¬[46#u8,108#u8,108#u8,118#u8,109#u8,46#u8] <+: l.drop j) ∧ (n = l.length ∨ [46#u8,108#u8,108#u8,118#u8,109#u8,46#u8] <+: l.drop n)

private theorem hashed_is {s rest : List Std.U8} {n : Nat} (is : s = 95#u8 :: rest) (cut : Cut rest n) (room : 20 ≤ n)
    (first : [49#u8,55#u8,104#u8] <+: rest.drop (n-20)) (digits : ((rest.drop (n-20+3)).take 16).all digit = true) (last : rest[n-1]? = some 69#u8) :
    MachoLink.hashed (octets s) = true := by
  obtain ⟨whole,clear,ends⟩ := cut
  obtain ⟨a,b,c,d⟩ := parts room whole first digits last
  have sep : ([46,108,108,118,109,46] : List UInt8) = octets [46#u8,108#u8,108#u8,118#u8,109#u8,46#u8] := by rfl
  have path : MachoLink.View.ahead [46,108,108,118,109,46] (octets s) = octets (95#u8 :: rest.take n) := by
    have := MachoLink.ahead_take (sep := ([46,108,108,118,109,46] : List UInt8)) (l := octets s) (n := n+1) (by simp) (by
      intro j lt
      cases j with
      | zero =>
        rw [is,sep,List.drop_zero]
        intro h
        have := octets_prefix.mp h
        simp at this
      | succ j =>
        rw [is,sep]
        intro h
        refine clear j (by omega) (octets_prefix.mp ?_)
        simpa [octets,← List.map_drop] using h) (by
      rcases ends with e | e
      · exact .inl (by simp [is,octets,e])
      · refine .inr ?_
        rw [is,sep]
        have := octets_prefix.mpr e
        simpa [octets,← List.map_drop] using this)
    rw [this,is]
    simp [octets,← List.map_take]
  have hash : (octets (95#u8 :: rest.take n)).drop ((octets (95#u8 :: rest.take n)).length-20) = octets ((rest.take n).drop (n-20)) := by
    have : (octets (95#u8 :: rest.take n)).length-20 = (n-20)+1 := by simp [octets,whole]; omega
    rw [this]
    simp [octets,List.map_drop,List.map_take]
  unfold MachoLink.hashed
  simp only [path,hash,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨?_,by simpa [octets] using b⟩,?_⟩,?_⟩
  · rw [octets,← List.map_take,a]; rfl
  · rw [octets,← List.map_drop,← List.map_take,List.all_map]
    refine Eq.trans (List.all_congr rfl fun x => ?_) c
    rfl
  · rw [octets,List.getLast?_map,d]; rfl

/-- `memchr_iter` and `find` give the first `.llvm.`. -/
theorem cut_found (rest : Slice Std.U8) {dots r} (listed : memchr_1.memchr.memchr_iter 46#u8 rest = ok dots)
    (run : core.iter.traits.iterator.Iterator.find.default memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize
      is_rust_name.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool dots rest = ok r) :
    Cut rest.val (core.option.Option.unwrap_or r.1 (Slice.len rest)).val := by
  have small : rest.val.length ≤ Std.Usize.max := rest.property
  have number {i : Nat} (h : i < rest.val.length) : (⟨BitVec.ofNat _ i⟩ : Std.Usize).val = i := by
    change (BitVec.ofNat _ i).toNat = i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have : Std.Usize.max < 2^System.Platform.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
    change i < 2^System.Platform.numBits
    omega
  obtain rfl := same listed
  let sep := [46#u8,108#u8,108#u8,118#u8,109#u8,46#u8]
  -- The places with a dot, in order.
  generalize dots_is : ((List.range rest.val.length).filterMap fun i => if rest.val[i]? = some 46#u8 then some (⟨BitVec.ofNat _ i⟩ : Std.Usize) else none) = dots at run
  have places : dots.map UScalar.val = (List.range rest.val.length).filter fun i => rest.val[i]? = some 46#u8 := by
    rw [← dots_is,List.map_filterMap,← List.filterMap_eq_filter]
    refine List.filterMap_congr fun i mem => ?_
    by_cases dot : rest.val[i]? = some 46#u8
    · have := number (List.mem_range.mp mem)
      simp only [dot,ite_true,Option.map_some,this,Option.guard,decide_true]
    · simp [dot,Option.guard]
  have listed {i : Nat} (h : sep <+: rest.val.drop i) : ∃ x ∈ dots, x.val = i := by
    have dot : rest.val[i]? = some 46#u8 := by
      obtain ⟨t,ht⟩ := h
      have := congrArg (·[0]?) ht
      simpa [sep] using this.symm
    have : i ∈ dots.map UScalar.val := by
      rw [places]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp dot).1,by simpa using dot⟩
    exact List.mem_map.mp this
  have inside {x : Std.Usize} (h : x ∈ dots) : x.val < rest.val.length := by
    have := List.mem_map_of_mem (f := UScalar.val) h
    rw [places] at this
    exact List.mem_range.mp (List.mem_filter.mp this).1
  obtain ⟨j,find,_⟩ := (numbers dots).find is_rust_name.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool rest
    (fun i => sep.isPrefixOf (rest.val.drop i.val)) (by
      intro x mem
      change is_rust_name.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool.call_mut rest x = _
      unfold is_rust_name.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool.call_mut
      obtain ⟨r,index,is⟩ := from_ok (l := rest) (a := x) (inside mem).le
      simp only [index,bind_ok,lift,starts,is]
      simp [sep,Array.make,Array.to_slice])
  rw [find] at run
  obtain rfl := same run
  dsimp only
  cases first : dots.find? (fun i => sep.isPrefixOf (rest.val.drop i.val)) with
  | none =>
    have none_ := List.find?_eq_none.mp first
    refine ⟨Nat.le_of_eq (by simp),fun j lt h => ?_,.inl (by simp)⟩
    obtain ⟨x,mem,rfl⟩ := listed h
    exact none_ x mem (List.isPrefixOf_iff_prefix.mpr h)
  | some x =>
    obtain ⟨yes,before,after,split_,no⟩ := List.find?_eq_some_iff_append.mp first
    have mem : x ∈ dots := by rw [split_]; simp
    refine ⟨(inside mem).le,fun j lt h => ?_,.inr (List.isPrefixOf_iff_prefix.mp yes)⟩
    obtain ⟨z,there,rfl⟩ := listed h
    have order : (dots.map UScalar.val).Pairwise (· < ·) := by rw [places]; exact List.pairwise_lt_range.filter _
    rw [split_] at there order
    rcases List.mem_append.mp there with early | late
    · have := no z early
      rw [show sep.isPrefixOf (rest.val.drop z.val) = true from List.isPrefixOf_iff_prefix.mpr h] at this
      simp at this
    · simp only [List.map_append,List.map_cons,List.pairwise_append,List.pairwise_cons] at order
      rcases List.mem_cons.mp late with rfl | late
      · exact Nat.lt_irrefl _ lt
      · exact Nat.lt_asymm lt (order.2.1.1 _ (List.mem_map_of_mem late))

theorem rust_mangled {s : Slice Std.U8} (run : is_rust_name s = ok true) : MachoLink.View.mangled (nameOf s) = true := by
  unfold is_rust_name at run
  obtain ⟨r,strip,is⟩ := stripped s (Array.make 1#usize [95#u8])
  rw [strip,bind_ok] at run
  cases r with
  | none => simp at run
  | some rest =>
  obtain ⟨r,strip',is'⟩ := stripped rest (Array.make 2#usize [95#u8,82#u8])
  simp only [strip',bind_ok] at run
  cases r with
  | some path =>
    refine MachoLink.recent_mangled ?_
    simp only [Array.make] at is is'
    rw [is,is']
    simp [octets,octet]
  | none =>
    simp only [lift,bind_ok,starts] at run
    split at run
    swap
    · simp at run
    rename_i zn
    obtain ⟨dots,listed,run⟩ := bound run
    obtain ⟨⟨o,left⟩,search,run⟩ := bound run
    have cut := cut_found rest listed search
    obtain ⟨stop,is_stop⟩ : ∃ stop, stop = core.option.Option.unwrap_or o (Slice.len rest) := ⟨_,rfl⟩
    simp only [uncurry_apply_pair] at run cut
    rw [← is_stop] at run cut
    have less := Usize.checked_sub_bv_spec stop 20#usize
    cases sub : Usize.checked_sub stop 20#usize with
    | none => simp [sub] at run
    | some start =>
      rw [sub] at less
      simp only [sub] at run
      obtain ⟨_,start_is,_⟩ := less
      have twenty : (20#usize : Std.Usize).val = 20 := rfl
      -- Where the parts of the hash are. A build that doesn't check sums has the same.
      obtain ⟨last,sub1,sub1',last_is⟩ := Straight.minusSize stop 1#usize (by change 1 ≤ stop.val; omega)
      obtain ⟨third,add3,add3',third_is⟩ := Straight.plusSize start 3#usize (by change start.val+3 ≤ _; have := stop.hBounds; scalar_tac)
      change last.val = stop.val-1 at last_is
      change third.val = start.val+3 at third_is
      try simp only [sub1,add3,bind_ok] at run
      try simp only [sub1',add3',lift,bind_ok] at run
      obtain ⟨s1,tail,run⟩ := bound run
      obtain ⟨inside,s1_is⟩ := from_is tail
      split at run
      swap
      · simp at run
      rename_i seventeen
      obtain ⟨c,at_last,run⟩ := bound run
      split at run
      swap
      · simp at run
      rename_i e
      subst e
      obtain ⟨s3,middle,run⟩ := bound run
      obtain ⟨_,run⟩ : ∃ i, core.slice.iter.IteratorSliceIter.all is_rust_name.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
          ⟨s3,0⟩ () = ok (true,i) := by
        obtain ⟨i4,it,run⟩ := bound run
        obtain rfl := same it
        obtain ⟨⟨b2,i⟩,all_,run⟩ := bound run
        simp only [uncurry_apply_pair,ok.injEq] at run
        exact ⟨i,by rw [← run]; exact all_⟩
      obtain ⟨_,_,s3_is⟩ := part_is middle
      obtain ⟨whole,clear,ends⟩ := cut
      have digits : s3.val.all digit = true := by
        rw [core.slice.iter.IteratorSliceIter.all_eq _ () digit
          (by
            intro c
            change is_rust_name.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut () c = _
            unfold is_rust_name.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut
            have e (a b : Std.U8) : (a ≤ b) = (a.val ≤ b.val) := rfl
            have n1 : (48#u8 : Std.U8).val = 48 := rfl
            have n2 : (57#u8 : Std.U8).val = 57 := rfl
            have n3 : (97#u8 : Std.U8).val = 97 := rfl
            have n4 : (102#u8 : Std.U8).val = 102 := rfl
            simp only [e,n1,n2,n3,n4,digit]
            split_ifs <;> simp_all) s3 0] at run
        have := congrArg Prod.fst (same run)
        simpa using this
      have at_last : rest.val[stop.val-1]? = some 69#u8 := by
        rw [← last_is]
        simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at at_last
        split at at_last
        · simp at at_last
        · rename_i x found
          rw [found,same at_last]
      refine MachoLink.hashed_mangled ?_ (hashed_is (rest := rest.val) (n := stop.val) (by simpa [Array.make] using is) ⟨whole,clear,ends⟩ (by omega) ?_ ?_ at_last)
      · have : [95#u8,90#u8,78#u8] <+: rest.val := by simpa [Array.make,Array.to_slice] using zn
        have := octets_prefix.mpr this
        rw [show s.val = 95#u8 :: rest.val by simpa [Array.make] using is]
        simpa [octets,octet] using this
      · rw [show stop.val-20 = start.val by omega,← s1_is]
        simpa [Array.make,Array.to_slice] using seventeen
      · rw [show stop.val-20+3 = third.val by omega]
        rw [s3_is,last_is,third_is] at digits
        rw [third_is]
        simpa [show stop.val-1-(start.val+3) = 16 by omega] using digits
#print axioms rust_mangled
end MachoOfferName
