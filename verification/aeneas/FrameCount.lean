import FrameShare
import ParLaws

/-! What each step of the collector for large links returns: the counts of a section, its first CIEs, and where its records go. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather FrameShare
namespace FrameCount

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type}

theorem at_slice {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  simp [Slice.index_usize,h]

theorem at_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  have : v.slice.val[i.val]? = some x := h
  simp [alloc.vec.Vec.index,Slice.index_usize,this]

theorem push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

/-- A numbered slice iterator before one of its items, and at its end. -/
theorem item {α : Type} (s : Slice α) (n : Std.Usize) (x : α) (xs : List α) (h : s.val.drop n.val = x :: xs) :
    ∃ m : Std.Usize, m.val = n.val+1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α)
      ⟨⟨s,n.val⟩,n⟩ = ok (some (n,x),⟨⟨s,m.val⟩,m⟩) ∧ s.val.drop m.val = xs := by
  obtain ⟨step,rest,_⟩ := LoopRounds.item s n.val x xs h
  have inside : n.val < s.val.length := by
    by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  have := s.property
  obtain ⟨m,add,_,is⟩ := Straight.plusSize n 1#usize (by simp; omega)
  have is : m.val = n.val+1 := by simpa using is
  exact ⟨m,is,by simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,step,bind_ok,uncurry,add,is],by rw [is]; exact rest⟩

theorem noItem {α : Type} (s : Slice α) (n : Std.Usize) (h : s.val.drop n.val = []) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,n.val⟩,n⟩ =
      ok (none,⟨⟨s,n.val⟩,n⟩) := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem s n.val h,bind_ok,uncurry]

/-! ## The counts -/

def pair (x : Std.Usize × Std.U32) : Nat × Nat := (x.1.val,x.2.val)

/-- What `count` returns for the records `rs`. -/
structure Counted (c : parallel.Counts) (rs : List Rec) : Prop where
  fdes : c.fdes.val = fdeCount rs
  bytes : c.fde_bytes.val = fdeBytes rs
  cies : c.cies.val.map pair = rows 0 rs

theorem count_loop (s : InputSectionId) (keys : Std.Usize) : ∀ (rs : List Rec) (all : Slice Rec) (i : Nat) (n : Std.Usize) (b : Std.U64)
    (v : alloc.vec.Vec (Std.Usize × Std.U32)) (met ks : List K) (its : List (Item K)),
    all.val.drop i = rs → items s met rs ks = some its → v.val.length = met.length → (rows n.val rs).length = ks.length →
    met.length+ks.length = keys.val → n.val+rs.length ≤ Std.Usize.max → b.val+bytes rs < 2^64 →
    ∃ c, parallel.count_loop ⟨all,i⟩ keys n b v = ok (.Ok c) ∧ c.fdes.val = n.val+fdeCount rs ∧ c.fde_bytes.val = b.val+fdeBytes rs ∧
      c.cies.val.map pair = v.val.map pair ++ rows n.val rs := by
  intro rs
  induction rs with
  | nil =>
    intro all i n b v met ks its at_ is long same total _ _
    refine ⟨⟨n,b,v⟩,LoopRounds.last ?_,by simp [fdeCount],by simp [fdeBytes,bytes],by simp [rows]⟩
    have : alloc.vec.Vec.len v = keys := by
      apply UScalar.eq_of_val_eq
      have : ks.length = 0 := by simpa [rows] using same.symm
      simp; omega
    simp only [parallel.count_loop.body,LoopRounds.noItem all i at_,bind_ok,uncurry,this]
    simp
  | cons r rs ih =>
    intro all i n b v met ks its at_ is long same total few small
    obtain ⟨step,rest,_⟩ := LoopRounds.item all i r rs at_
    simp only [List.length_cons] at few
    have small' : b.val+(r.len.val+bytes rs) < 2^64 := by simpa [bytes] using small
    rcases items_cons is with ⟨f,k,later,named,is',rfl⟩ | ⟨f,k,ks',later,rfl,is',rfl⟩
    · simp only [rows,f,ite_true] at same
      obtain ⟨n',add,wrap,isn⟩ := Straight.plusSize n 1#usize (by simp; omega)
      obtain ⟨b',add',wrap',isb⟩ := Straight.plus64 b (core.convert.num.FromU64U32.from r.len)
        (by simp [Std.U64.max,Std.U64.numBits]; omega)
      have isn : n'.val = n.val+1 := by simpa using isn
      have isb : b'.val = b.val+r.len.val := by simpa using isb
      obtain ⟨c,run,x,y,z⟩ := ih all (i+1) n' b' v met ks later rest is' long (by rw [isn]; exact same) total (by omega) (by omega)
      have earlier : r.payload.val < v.val.length := by rw [long]; exact (List.getElem?_eq_some_iff.mp named).1
      refine ⟨c,(LoopRounds.more ?_).trans run,?_,?_,?_⟩
      · have small_ : UScalar.cast .Usize r.payload < alloc.vec.Vec.len v := by simp; exact earlier
        have pure_ {α : Type} (x : α) : lift x = ok x := rfl
        have both := And.intro (And.intro add wrap) (And.intro (And.intro add' wrap') @pure_)
        simp only [parallel.count_loop.body,step,bind_ok,uncurry,is_cie_exact,f,Bool.not_true,Bool.false_eq_true,ite_false,both,small_,ite_true]
      · rw [x,isn]; simp [fdeCount,f]; omega
      · rw [y,isb]; simp [fdeBytes,bytes,f]; omega
      · rw [z,isn]; simp [rows,f]
    · have off : rows n.val (r :: rs) = (n.val,r.len.val) :: rows n.val rs := by simp [rows,f]
      rw [off] at same ⊢
      simp only [List.length_cons] at same total
      obtain ⟨w,grow,more⟩ := push v (n,r.len) (by have := keys.hBounds; scalar_tac)
      obtain ⟨c,run,x,y,z⟩ := ih all (i+1) n b w (met ++ [k]) ks' later rest is' (by rw [more]; simp [long]) (by omega)
        (by simp; omega) (by omega) (by omega)
      refine ⟨c,(LoopRounds.more ?_).trans run,?_,?_,?_⟩
      · simp only [parallel.count_loop.body,step,bind_ok,uncurry,is_cie_exact,f,Bool.not_false,ite_true,grow]
      · rw [x]; simp [fdeCount,f]
      · rw [y]; simp [fdeBytes,f]
      · rw [z,more]; simp [pair]

theorem count (s : InputSectionId) (all : Slice Rec) (keys : Std.Usize) (ks : List K) (its : List (Item K)) (is : items s [] all.val ks = some its)
    (same : (rows 0 all.val).length = ks.length) (len : keys.val = ks.length) (small : bytes all.val < 2^64) :
    ∃ c, parallel.count all keys = ok (.Ok c) ∧ Counted c all.val := by
  obtain ⟨c,run,x,y,z⟩ := count_loop s keys all.val all 0 0#usize 0#u64 (alloc.vec.Vec.with_capacity _ keys) [] ks its rfl is
    (by simp [alloc.vec.Vec.with_capacity]) (by simpa using same) (by simpa using len.symm) (by simp) (by simpa using small)
  refine ⟨c,?_,by simpa using x,by simpa using y,by simpa [alloc.vec.Vec.with_capacity] using z⟩
  simp only [parallel.count,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact run

/-! ## The first CIEs of a section -/

def spot (p : Std.Usize × Std.Usize) : Nat × Nat := (p.1.val,p.2.val)

/-- What `own` returns for the keys `ks` of section `i`, if `F` has the first CIE for each key. -/
structure Owns (o : parallel.Owned) (F : K → Option (Nat × Nat)) (i : Nat) (ks : List K) (rs : List (Nat × Nat)) : Prop where
  owners : o.owners.val.map (fun p => some (spot p)) = ks.map F
  kept : o.kept.val.map (·.val) = first (fun j => (ks[j]?.bind F) = some (i,j)) 0 ks.length
  bytes : o.bytes.val = firstBytes (fun j => (ks[j]?.bind F) = some (i,j)) 0 rs

theorem firstBytes_le (mine : Nat → Bool) : ∀ (rs : List (Nat × Nat)) (m : Nat), firstBytes mine m rs ≤ (rs.map (·.2)).sum
  | [], _ => Nat.le_refl _
  | r :: rs, m => by
    have := firstBytes_le mine rs (m+1)
    simp only [firstBytes,List.map_cons,List.sum_cons]; split <;> omega

private theorem borrowed : Shared0T.Insts.CoreBorrowBorrow K = core.borrow.Borrow.Blanket K := rfl

theorem own_loop (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)) (F : K → Option (Nat × Nat)) (sec : Std.Usize)
    (cies : Slice (Std.Usize × Std.U32)) (all : Slice K) (fit : cies.val.length = all.val.length)
    (find : ∀ k ∈ all.val, ∃ p, std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok (some p) ∧ F k = some (spot p)) :
    ∀ (ks : List K) (n : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (w : alloc.vec.Vec Std.Usize) (b : Std.U64),
    all.val.drop n.val = ks → v.val.length = n.val → w.val.length ≤ n.val →
    b.val+(((cies.val.map pair).drop n.val).map (·.2)).sum < 2^64 →
    ∃ o, parallel.own_loop eq hash ⟨⟨all,n.val⟩,n⟩ m sec cies v w b = ok (.Ok o) ∧
      o.owners.val.map (fun p => some (spot p)) = v.val.map (fun p => some (spot p)) ++ ks.map F ∧
      o.kept.val.map (·.val) = w.val.map (·.val) ++ first (fun j => (all.val[j]?.bind F) = some (sec.val,j)) n.val ks.length ∧
      o.bytes.val = b.val+firstBytes (fun j => (all.val[j]?.bind F) = some (sec.val,j)) n.val ((cies.val.map pair).drop n.val) := by
  intro ks
  induction ks with
  | nil =>
    intro n v w b at_ _ _ _
    have past : all.val.length ≤ n.val := by simpa using at_
    refine ⟨⟨v,w,b⟩,LoopRounds.last ?_,by simp,by simp [first],?_⟩
    · simp only [parallel.own_loop.body,noItem all n at_,bind_ok,uncurry]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [firstBytes]
  | cons k ks ih =>
    intro n v w b at_ lv lw small
    obtain ⟨n',isn,step,rest⟩ := item all n k ks at_
    have inside : n.val < all.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    have here : all.val[n.val]? = some k := by
      have := congrArg List.head? at_; simpa [List.head?_drop] using this
    have room := all.property
    obtain ⟨p,get,is⟩ := find k (List.mem_of_getElem? here)
    obtain ⟨v',grow,more⟩ := push v p (by omega)
    obtain ⟨c,there⟩ : ∃ c, cies.val[n.val]? = some c := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have cut : (cies.val.map pair).drop n.val = pair c :: (cies.val.map pair).drop n'.val := by
      rw [isn]; apply (List.drop_eq_getElem_cons (by simp; omega)).trans
      have := (List.getElem?_eq_some_iff.mp there).2
      simp [this]
    rw [cut] at small ⊢
    simp only [List.map_cons,List.sum_cons] at small
    have mine : decide ((all.val[n.val]?.bind F) = some (sec.val,n.val)) = decide (p = (sec,n)) := by
      rw [here]; simp only [Option.bind_some,is,spot,Option.some.injEq,Prod.mk.injEq]
      apply decide_eq_decide.mpr
      obtain ⟨a,b⟩ := p
      simp [Prod.ext_iff,UScalar.eq_equiv]
    have test : core.tuple.PartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize p (sec,n) = ok (decide (p = (sec,n))) := by
      obtain ⟨a,b⟩ := p
      simp only [core.tuple.PartialEqPair.eq]
      by_cases x : a = sec <;> by_cases y : b = n <;> simp [x,y]
    rw [List.length_cons,first_succ,firstBytes]
    simp only [mine,isn.symm]
    by_cases own : p = (sec,n)
    · subst own
      obtain ⟨w',growk,morek⟩ := push w n (by omega)
      obtain ⟨b',add,wrap,isb⟩ := Straight.plus64 b (core.convert.num.FromU64U32.from c.2)
        (by simp only [pair] at small; simp [Std.U64.max,Std.U64.numBits]; omega)
      have isb : b'.val = b.val+c.2.val := by simpa using isb
      obtain ⟨o,run,x,y,z⟩ := ih n' v' w' b' rest (by rw [more]; simp; omega) (by rw [morek]; simp; omega)
        (by simp only [pair] at small; omega)
      refine ⟨o,(LoopRounds.more ?_).trans run,?_,?_,?_⟩
      · have pure_ {α : Type} (x : α) : lift x = ok x := rfl
        have both := And.intro (And.intro add wrap) @pure_
        simp only [parallel.own_loop.body,step,bind_ok,uncurry,std.collections.hash.map.HashMap.get,borrowed,get,core.option.Option.ok_or_else,
          core.result.Result.Insts.CoreOpsTry.branch,grow,test,decide_true,ite_true,growk,at_slice there,both]
      · rw [x,more]; simp [is]
      · rw [y,morek]; simp
      · rw [z,isb]; simp [pair]; omega
    · obtain ⟨o,run,x,y,z⟩ := ih n' v' w b rest (by rw [more]; simp; omega) (by omega) (by omega)
      refine ⟨o,(LoopRounds.more ?_).trans run,?_,?_,?_⟩
      · simp only [parallel.own_loop.body,step,bind_ok,uncurry,std.collections.hash.map.HashMap.get,borrowed,get,core.option.Option.ok_or_else,
          core.result.Result.Insts.CoreOpsTry.branch,grow,test,own,decide_false,Bool.false_eq_true,ite_false]
      · rw [x,more]; simp [is]
      · rw [y]; simp [own]
      · rw [z]; simp [own]

theorem own (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)) (F : K → Option (Nat × Nat)) (sec : Std.Usize)
    (cies : Slice (Std.Usize × Std.U32)) (all : Slice K) (fit : cies.val.length = all.val.length)
    (tight : ((cies.val.map pair).map (·.2)).sum < 2^64)
    (find : ∀ k ∈ all.val, ∃ p, std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok (some p) ∧ F k = some (spot p)) :
    ∃ o, parallel.own eq hash m sec all cies = ok (.Ok o) ∧ Owns o F sec.val all.val (cies.val.map pair) := by
  obtain ⟨o,run,x,y,z⟩ := own_loop eq hash m F sec cies all fit find all.val 0#usize (alloc.vec.Vec.with_capacity _ (Slice.len all))
    (alloc.vec.Vec.new _) 0#u64 rfl
    (by simp [alloc.vec.Vec.with_capacity]) (by simp) (by simpa using tight)
  refine ⟨o,?_,by simpa [alloc.vec.Vec.with_capacity] using x,by simpa using y,by simpa using z⟩
  simp only [parallel.own,core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact run

end FrameCount
