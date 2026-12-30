import GcEdgeWord
import Straight
import LoopRounds
import MarkHot
import PartialLoop

/-! GC gives each symbol that some edge refers to a slot in a table without gaps. The slot
is the number of such symbols before it, which a table of prefix counts yields. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_pre
open GcEdgeWord
namespace DenseRank
set_option linter.unusedSimpArgs false

/-- Whether an edge refers to this symbol. -/
def bit (words : List Std.U64) (n : Nat) : Bool := (words[n / 64]?).any fun w => w.bv.getLsbD (n % 64)

/-- The number of such symbols before this one. -/
def before (words : List Std.U64) (n : Nat) : Nat := ((List.range n).filter (bit words)).length

theorem before_le (words : List Std.U64) (n : Nat) : before words n ≤ n := by
  simpa [before] using List.length_filter_le (bit words) (List.range n)

private theorem before_add (words : List Std.U64) (a b : Nat) :
    before words (a + b) = before words a + ((List.range b).filter fun j => bit words (a + j)).length := by
  simp only [before,List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  rfl

/-- Two symbols with a slot have different ones, in the order of the symbols. -/
theorem ordered (words : List Std.U64) (a b : Nat) (h : a < b) (used : bit words a = true) : before words a < before words b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show a + d + 1 = a + 1 + d by omega,before_add words (a+1),before_add words a 1]
  simp [used]
  omega

theorem inside (words : List Std.U64) (w k : Nat) (word : Std.U64) (h : words[w]? = some word) (hk : k ≤ 64) :
    before words (64 * w + k) = before words (64 * w) + ((List.range k).filter word.bv.getLsbD).length := by
  rw [before_add]
  congr 2
  apply List.filter_congr
  intro j hj
  have hj := List.mem_range.mp hj
  simp [bit,show (64 * w + j) / 64 = w by omega,show (64 * w + j) % 64 = j by omega,h]

private theorem below (b : BitVec 64) (k : Nat) (hk : k < 64) :
    (((b <<< (63 - k)) <<< 1).cpop).toNat = ((List.range k).filter b.getLsbD).length := by
  have whole : List.range 64 = List.range (64 - k) ++ (List.range k).map (64 - k + ·) := by
    rw [← List.range_add,Nat.sub_add_cancel hk.le]
  rw [Wasm.Marks.ones,Wasm.Marks.hot,whole,List.filter_append,List.length_append,
    List.filter_map,List.length_map]
  have low : (List.range (64 - k)).filter ((b <<< (63 - k)) <<< 1).getLsbD = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    have hj := List.mem_range.mp hj
    simp; omega
  rw [low,List.length_nil,Nat.zero_add]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj := List.mem_range.mp hj
  simp only [Function.comp_apply,BitVec.getLsbD_shiftLeft]
  rw [show 64 - k + j - 1 - (63 - k) = j by omega]
  have h1 : 64 - k + j < 64 := by omega
  have h2 : ¬ 64 - k + j < 1 := by omega
  have h3 : 64 - k + j - 1 < 64 := by omega
  have h4 : ¬ 64 - k + j - 1 < 63 - k := by omega
  simp only [h1,h2,h3,h4,decide_true,decide_false,Bool.not_false,Bool.true_and]

/-- The table of prefix counts: one row for each word, and the total. -/
def Ranked (words : List Std.U64) (rank : List Std.U32) : Prop :=
  rank.length = words.length + 1 ∧ ∀ w n, rank[w]? = some n → n.val = before words (64 * w)

theorem index_exact (words : Slice Std.U64) (rank : Slice Std.U32) (ranked : Ranked words.val rank.val) (sym : Std.Usize)
    (known : sym.val < 64 * words.val.length) (small : sym.val < 2^32) :
    ∃ i, dense_idx words rank sym = ok i ∧ DenseRanks.index ⟨words,rank⟩ sym = ok i ∧ i.val = before words.val sym.val := by
  obtain ⟨length,rows⟩ := ranked
  have row : sym.val / 64 < words.val.length := by omega
  obtain ⟨w,div,w_is⟩ := Straight.result (Usize.div_spec sym (y := 64#usize) (by decide))
  obtain ⟨k,rem,k_is⟩ := Straight.result (Usize.rem_spec sym (y := 64#usize) (by decide))
  have w_is : w.val = sym.val / 64 := w_is
  have k_is : k.val = sym.val % 64 := by simpa using k_is
  have here := Straight.result (Slice.index_usize_spec rank w (by rw [w_is]; change _ < rank.val.length; omega))
  obtain ⟨base,at_rank,base_is⟩ := here
  obtain ⟨bits,at_words,bits_is⟩ := Straight.result (Slice.index_usize_spec words w (by rw [w_is]; exact row))
  have base_is : base.val = before words.val (64 * (sym.val / 64)) := by
    refine rows _ base ?_
    rw [← w_is,base_is]; exact List.getElem?_eq_getElem _
  have word : words.val[sym.val / 64]? = some bits := by
    rw [← w_is,bits_is]; exact List.getElem?_eq_getElem _
  obtain ⟨a,sub,sub_wraps,a_is⟩ := Straight.minusSize 63#usize k (by rw [k_is]; change _ ≤ 63; omega)
  have a_is : a.val = 63 - sym.val % 64 := by rw [a_is,k_is]; rfl
  have up : bits <<< a = ok ⟨bits.bv <<< (63 - sym.val % 64)⟩ := by
    change UScalar.shiftLeft bits a.val = _
    simp only [UScalar.shiftLeft,a_is,show 63 - sym.val % 64 < UScalarTy.U64.numBits by change _ < 64; omega,ite_true]
    rfl
  have narrow : (UScalar.cast .U32 a : Std.U32).val = a.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [a_is]; change _ < 2^32; omega)
  have up_wraps : Std.U64.wrapping_shl bits (UScalar.cast .U32 a) = ⟨bits.bv <<< (63 - sym.val % 64)⟩ := by
    rw [Straight.shlU64By _ _ (by rw [narrow,a_is]; omega),narrow,a_is]
  have one (x : Std.U64) : (x <<< 1#i32 : Result Std.U64) = ok ⟨x.bv <<< 1⟩ := Straight.shl _ _ (by decide)
  have one_wraps (x : Std.U64) : Std.U64.wrapping_shl x (IScalar.hcast .U32 1#i32) = ⟨x.bv <<< 1⟩ := Straight.shlU64 _ _ (by decide)
  have count : (core.num.U64.count_ones ⟨(bits.bv <<< (63 - sym.val % 64)) <<< 1⟩).val =
      ((List.range (sym.val % 64)).filter bits.bv.getLsbD).length := by
    rw [← below bits.bv (sym.val % 64) (Nat.mod_lt _ (by decide))]
    change (((bits.bv <<< (63 - sym.val % 64)) <<< 1).cpop.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le _) (by decide))
  have total : before words.val sym.val = before words.val (64 * (sym.val / 64)) + ((List.range (sym.val % 64)).filter bits.bv.getLsbD).length := by
    rw [← inside words.val _ _ bits word (by omega),Nat.div_add_mod]
  obtain ⟨i,sum,sum_wraps,i_is⟩ := Straight.plus32 base (core.num.U64.count_ones ⟨(bits.bv <<< (63 - sym.val % 64)) <<< 1⟩) (by
    rw [base_is,count,← total]; have := before_le words.val sym.val; scalar_tac)
  obtain ⟨n,next,-,n_is⟩ := Straight.plusSize (Slice.len words) 1#usize (by have := rank.property; simp; omega)
  have shape : Slice.len rank = n := UScalar.eq_of_val_eq (by rw [n_is]; simpa using length)
  suffices run : DenseRanks.index ⟨words,rank⟩ sym = ok i by
    refine ⟨i,?_,run,by rw [i_is,base_is,count,total]⟩
    simp only [dense_idx,DenseRanks.new,next,shape,massert,ite_true,bind_ok,run]
  unfold DenseRanks.index DenseRanks.word
  simp only [div,bind_ok,at_rank,at_words,uncurry,rem,sub,sub_wraps,lift,up,up_wraps,one,one_wraps,sum,sum_wraps]

/-! ## Building the table -/

private theorem ranks (words : Slice Std.U64) (small : 64 * words.val.length < 2^32) :
    ∀ (rest : List Std.U64) (i : Std.Usize) (rank : Slice Std.U32) (acc : Std.U32), words.val.drop i.val = rest →
      i.val ≤ words.val.length → rank.val.length = words.val.length + 1 → acc.val = before words.val (64 * i.val) →
      (∀ w n, w < i.val → rank.val[w]? = some n → n.val = before words.val (64 * w)) →
      ∃ rank' acc', rank_and_renumber_inner_loop0 ⟨⟨words,i.val⟩,i⟩ rank acc = ok (rank',acc') ∧
        rank'.val.length = words.val.length + 1 ∧ acc'.val = before words.val (64 * words.val.length) ∧
        ∀ w n, w < words.val.length → rank'.val[w]? = some n → n.val = before words.val (64 * w) := by
  intro rest
  induction rest with
  | nil =>
    intro i rank acc start le length count rows
    have last : i.val = words.val.length := by have := List.drop_eq_nil_iff.mp start; omega
    refine ⟨rank,acc,LoopRounds.last ?_,length,by rw [count,last],by rw [← last]; exact rows⟩
    have none_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64)
        ⟨⟨words,i.val⟩,i⟩ = ok (none,⟨⟨words,i.val⟩,i⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      exact (Straight.pass (LoopRounds.noItem words i.val start) _).trans rfl
    simp [rank_and_renumber_inner_loop0.body,none_]
  | cons word rest ih =>
    intro i rank acc start le length count rows
    obtain ⟨item,start',-⟩ := LoopRounds.item words i.val word rest start
    have here : i.val < words.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at start
      cases start
    have at_ : words.val[i.val]? = some word := by
      have := List.getElem?_drop (xs := words.val) (i := i.val) (j := 0)
      rw [start] at this
      simpa using this.symm
    obtain ⟨n,sum,-,is⟩ := Straight.plusSize i 1#usize (by have := words.property; simp; omega)
    have is : n.val = i.val + 1 := by rw [is]; rfl
    have next_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64)
        ⟨⟨words,i.val⟩,i⟩ = ok (some (i,word),⟨⟨words,n.val⟩,n⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass item _).trans ?_
      simp only [sum,bind_ok,is]
      rfl
    obtain ⟨rank1,store,rank1_is⟩ := Straight.result (Slice.update_spec rank i acc (by change _ < rank.val.length; omega))
    have ones : (core.num.U64.count_ones word).val = ((List.range 64).filter word.bv.getLsbD).length := by
      change (word.bv.cpop.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,← Wasm.Marks.hot,← Wasm.Marks.ones]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le _) (by decide))
    have grown : before words.val (64 * (i.val + 1)) = acc.val + (core.num.U64.count_ones word).val := by
      rw [show 64 * (i.val + 1) = 64 * i.val + 64 by omega,inside words.val i.val 64 word at_ (by omega),count,ones]
    obtain ⟨acc1,add,add_wraps,acc1_is⟩ := Straight.plus32 acc (core.num.U64.count_ones word) (by
      rw [← grown]; have := before_le words.val (64 * (i.val + 1)); scalar_tac)
    obtain ⟨rank',acc',run,all⟩ := ih n rank1 acc1 (by rw [is]; exact start') (by omega) (by rw [rank1_is]; simpa using length)
      (by rw [acc1_is,is,grown]) (by
        intro w m hw hm
        rw [rank1_is] at hm
        have hm : (rank.val.set i.val acc)[w]? = some m := by simpa using hm
        by_cases same : i.val = w
        · subst same
          rw [List.getElem?_set_self (by omega)] at hm
          cases hm
          exact count
        · rw [List.getElem?_set_ne same] at hm
          exact rows w m (by omega) hm)
    refine ⟨rank',acc',?_,all⟩
    unfold rank_and_renumber_inner_loop0 at run ⊢
    refine (LoopRounds.more ?_).trans run
    unfold rank_and_renumber_inner_loop0.body
    refine (Straight.pass next_ _).trans ?_
    simp only [uncurry,store,bind_ok,lift,add,add_wraps]

/-- What renumbering makes of an edge. A symbol becomes its slot, and a section stays. -/
def Renumbered (words : List Std.U64) (old new : bald_gc_edges.GcEdge) : Prop :=
  if 2^31 ≤ Edge.raw old then Edge.raw new = 2^31 + before words (Edge.raw old - 2^31) else new = old

/-- The table fits the symbols of the file, and each edge to a symbol names one of them. -/
structure Fits (words : List Std.U64) (edges : List bald_gc_edges.GcEdge) : Prop where
  small : 64 * words.length < 2^32
  known : ∀ e ∈ edges, Edge.raw e < 2^31 + 64 * words.length

private theorem over {T : Type} (s : Slice T) (i : Nat) (h : s.val.length ≤ i) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have past : ¬ i < s.val.length := by omega
  simp [core.slice.iter.IteratorIterMut.next,past]

private theorem item {T : Type} (s : Slice T) (i : Nat) (h : i < s.val.length) : ∃ back,
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩,back) ∧
      (∀ it x, back it (some x) = ⟨it.slice.setAtNat i x,it.i⟩) := by
  refine ⟨fun it x => match x with | none => it | some x => ⟨it.slice.setAtNat i x,it.i⟩,?_,fun _ _ => rfl⟩
  simp [core.slice.iter.IteratorIterMut.next,h]
  exact ⟨rfl,rfl⟩

private theorem one_edge (words : Slice Std.U64) (rank : Slice Std.U32) (ranked : Ranked words.val rank.val)
    (edges : Slice bald_gc_edges.GcEdge) (i : Nat) (h : i < edges.val.length)
    (known : Edge.raw edges.val[i] < 2^31 + 64 * words.val.length)
    (back : core.slice.iter.IterMut bald_gc_edges.GcEdge → core.slice.iter.IterMut bald_gc_edges.GcEdge) :
    ∃ e back', Renumbered words.val edges.val[i] e ∧
      rank_and_renumber_inner_loop1.body words rank ⟨edges,i⟩ back = ok (.cont (⟨edges,i+1⟩,back')) ∧
      ∀ it, back' it = back ⟨it.slice.setAtNat i e,it.i⟩ := by
  obtain ⟨put,next,puts⟩ := item edges i h
  obtain ⟨n,tag,is⟩ := Edge.global_exact edges.val[i]
  unfold rank_and_renumber_inner_loop1.body
  rw [next]
  simp only [bind_ok,uncurry,tag]
  unfold Edge.global at is
  cases n with
  | none =>
    refine ⟨edges.val[i],_,?_,rfl,fun it => congrArg back (puts it _)⟩
    unfold Renumbered
    split
    · rename_i high
      rw [ite_eq_left high] at is
      cases is
    · rfl
  | some n =>
    have high : 2^31 ≤ Edge.raw edges.val[i] := by
      by_contra low
      rw [ite_eq_right low] at is
      cases is
    rw [ite_eq_left high,Option.map_some,Option.some.injEq] at is
    have bound := Edge.raw_lt edges.val[i]
    obtain ⟨slot,-,run,slot_is⟩ := index_exact words rank ranked n (by omega) (by omega)
    have low : slot.val < 2^31 := by have := before_le words.val n.val; omega
    obtain ⟨e,made,e_is⟩ := Edge.global_made slot low
    refine ⟨e,_,?_,?_,fun it => congrArg back (puts it _)⟩
    · unfold Renumbered
      rw [ite_eq_left high,← is,← slot_is]
      exact e_is
    · simp only [run,made,bind_ok]

private theorem edges_exact (words : Slice Std.U64) (rank : Slice Std.U32) (ranked : Ranked words.val rank.val)
    (edges : Slice bald_gc_edges.GcEdge) (fits : Fits words.val edges.val) :
    ∀ (rest : List bald_gc_edges.GcEdge) (i : Nat) (back : core.slice.iter.IterMut bald_gc_edges.GcEdge → core.slice.iter.IterMut bald_gc_edges.GcEdge),
      edges.val.drop i = rest → i ≤ edges.val.length →
      ∃ it back' last new, rank_and_renumber_inner_loop1 ⟨edges,i⟩ back words rank = ok (it,back') ∧ back' it = back last ∧
        last.slice.val = edges.val.take i ++ new ∧ List.Forall₂ (Renumbered words.val) rest new := by
  intro rest
  induction rest with
  | nil =>
    intro i back start le
    have past := List.drop_eq_nil_iff.mp start
    refine ⟨⟨edges,i⟩,back,⟨edges,i⟩,[],LoopRounds.last ?_,rfl,by simp [List.take_of_length_le past],.nil⟩
    unfold rank_and_renumber_inner_loop1.body
    exact (Straight.pass (over edges i past) _).trans rfl
  | cons e rest ih =>
    intro i back start le
    have here : i < edges.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at start
      cases start
    rw [List.drop_eq_getElem_cons here,List.cons.injEq] at start
    obtain ⟨rfl,start⟩ := start
    obtain ⟨e1,back1,same,one,puts⟩ := one_edge words rank ranked edges i here
      (fits.known _ (List.getElem_mem here)) back
    obtain ⟨it,back',last,new,run,ends,val,all⟩ := ih (i+1) back1 start (by omega)
    refine ⟨it,back',⟨last.slice.setAtNat i e1,last.i⟩,e1 :: new,?_,by rw [ends,puts],?_,.cons same all⟩
    · unfold rank_and_renumber_inner_loop1 at run ⊢
      exact (LoopRounds.more one).trans run
    · have put : (last.slice.setAtNat i e1).val = last.slice.val.set i e1 := by simp [Slice.setAtNat]
      rw [put,val,List.take_add_one,List.getElem?_eq_getElem here,Option.toList_some,List.append_assoc,
        List.set_append_right _ _ (by simp)]
      simp [Nat.min_eq_left here.le]

/-- The first loop and the store after it. -/
private theorem counted (words : Slice Std.U64) (rank : Slice Std.U32) (length : rank.val.length = words.val.length + 1) (small : 64 * words.val.length < 2^32) :
    ∃ rank1 acc rank2, rank_and_renumber_inner_loop0 ⟨⟨words,0⟩,0#usize⟩ rank 0#u32 = ok (rank1,acc) ∧
      Slice.update rank1 (Slice.len words) acc = ok rank2 ∧ Ranked words.val rank2.val := by
  obtain ⟨rank1,acc,run,length1,total,rows⟩ := ranks words small words.val 0#usize rank 0#u32 (by simp) (by simp) length
    (by simp [before]) (by simp)
  obtain ⟨rank2,store,rank2_is⟩ := Straight.result (Slice.update_spec rank1 (Slice.len words) acc (by
    change words.val.length < rank1.val.length; omega))
  have val2 : rank2.val = rank1.val.set words.val.length acc := by rw [rank2_is]; simp
  have ranked : Ranked words.val rank2.val := by
    refine ⟨by rw [val2,List.length_set,length1],fun w n hn => ?_⟩
    rw [val2] at hn
    by_cases last : words.val.length = w
    · subst last
      rw [List.getElem?_set_self (by omega)] at hn
      cases hn
      exact total
    · rw [List.getElem?_set_ne last] at hn
      have : w < rank1.val.length := (List.getElem?_eq_some_iff.mp hn).1
      exact rows w n (by omega) hn
  exact ⟨rank1,acc,rank2,run,store,ranked⟩

/-- The new ranks, whatever the edges are. -/
theorem rank_exact {words : Slice Std.U64} {rank rank' : Slice Std.U32} {edges edges' : Slice bald_gc_edges.GcEdge}
    (length : rank.val.length = words.val.length + 1) (small : 64 * words.val.length < 2^32)
    (run : rank_and_renumber_inner words rank edges = ok (rank',edges')) : Ranked words.val rank'.val := by
  obtain ⟨rank1,acc,rank2,counts,store,ranked⟩ := counted words rank length small
  unfold rank_and_renumber_inner at run
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  obtain ⟨_,same,run⟩ := PartialLoop.bound run
  cases ok_injective (counts.symm.trans same)
  obtain ⟨_,same,run⟩ := PartialLoop.bound run
  cases ok_injective (store.symm.trans same)
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  cases ok_injective run
  exact ranked

theorem renumber_exact (words : Slice Std.U64) (rank : Slice Std.U32) (edges : Slice bald_gc_edges.GcEdge)
    (length : rank.val.length = words.val.length + 1) (fits : Fits words.val edges.val) :
    ∃ rank' edges', rank_and_renumber_inner words rank edges = ok (rank',edges') ∧ Ranked words.val rank'.val ∧
      List.Forall₂ (Renumbered words.val) edges.val edges'.val := by
  obtain ⟨rank1,acc,rank2,run,store,ranked⟩ := counted words rank length fits.small
  obtain ⟨it,back,last,new,walk,ends,val,all⟩ := edges_exact words rank2 ranked edges fits edges.val 0 (fun it => it) (by simp) (by simp)
  obtain ⟨n,next,-,n_is⟩ := Straight.plusSize (Slice.len words) 1#usize (by have := rank.property; simp; omega)
  have shape : Slice.len rank2 = n := UScalar.eq_of_val_eq (by rw [n_is]; simpa using ranked.1)
  refine ⟨rank2,last.slice,?_,ranked,by simpa using val ▸ all⟩
  unfold rank_and_renumber_inner
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine (Straight.pass run _).trans ?_
  simp only [uncurry,store,bind_ok,DenseRanks.new,next,shape,massert,ite_true,
    MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,core.slice.Slice.iter_mut]
  refine (Straight.pass walk _).trans ?_
  simp only [uncurry,ends]

#print axioms index_exact
#print axioms ordered
#print axioms renumber_exact
end DenseRank
