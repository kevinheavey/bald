import DenseRank
import LiveMark
import MarkPeel

/-! The sweep of one file drops exactly the sections of a bitmap that have no mark. It walks
the set bits of each word, lowest first. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_state
open bald_input_types (InputSectionId FileId)
open LiveMark (place Valid Views)
open DenseRank (bit)
namespace SweepFile
set_option linter.unusedSimpArgs false

/-- Whether a file's table drops a section. Without a table it drops none. -/
def drops (table : Option (alloc.vec.Vec Bool)) (n : Nat) : Bool := (table.bind (·.val[n]?)).getD false

def at_ (file : FileId) (n : Nat) : InputSectionId := ⟨file,⟨BitVec.ofNat 32 n⟩⟩

/-- A table has an entry for each section. -/
def Sized (sections : Nat) (table : Option (alloc.vec.Vec Bool)) : Prop := ∀ t, table = some t → t.val.length = sections

private theorem section_number (n : Std.Usize) (h : n.val < 2^32) :
    bald_input_types.SectionId.from_usize_unchecked n = ok ⟨BitVec.ofNat 32 n.val⟩ := by
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
  have low : n ≤ UScalar.cast .Usize core.num.U32.MAX := by
    change n.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val
    rw [top]; omega
  have cut : UScalar.cast .U32 n = (⟨BitVec.ofNat 32 n.val⟩ : Std.U32) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  simp only [bald_input_types.SectionId.from_usize_unchecked,lift,bind_ok,massert,low,ite_true,cut]

/-- One section without a mark leaves the table. -/
private theorem dropped (sections n : Std.Usize) (h : n.val < sections.val) (table : Option (alloc.vec.Vec Bool)) (sized : Sized sections.val table) :
    ∃ t back slot put, core.option.Option.get_or_insert_with bald_gc_state.sweep_file.closure.Insts.CoreOpsFunctionFnOnceTupleVecBool table sections =
        ok (t,back) ∧ alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) t n = ok (slot,put) ∧
      Sized sections.val (back (put true)) ∧ ∀ k, drops (back (put true)) k = (drops table k || decide (k = n.val)) := by
  have start : ∃ t, core.option.Option.get_or_insert_with bald_gc_state.sweep_file.closure.Insts.CoreOpsFunctionFnOnceTupleVecBool table sections =
      ok (t,some) ∧ t.val.length = sections.val ∧ ∀ k, (t.val[k]?).getD false = drops table k := by
    cases table with
    | some t => exact ⟨t,rfl,sized t rfl,fun k => rfl⟩
    | none =>
      obtain ⟨t,fill,is,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false sections (by simp))
      refine ⟨t,?_,by rw [is]; simp,fun k => ?_⟩
      · simp only [core.option.Option.get_or_insert_with,bald_gc_state.sweep_file.closure.Insts.CoreOpsFunctionFnOnceTupleVecBool,
          bald_gc_state.sweep_file.closure.Insts.CoreOpsFunctionFnOnceTupleVecBool.call_once,fill,bind_ok]
      · rw [is,List.getElem?_replicate]; split <;> simp [drops]
  obtain ⟨t,run,length,same⟩ := start
  obtain ⟨⟨slot,put⟩,take,-,puts⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec t n (by change n.val < t.val.length; omega))
  refine ⟨t,some,slot,put,run,by rw [alloc.vec.Vec.index_mut_slice_index]; exact take,?_,fun k => ?_⟩
  · intro u e
    cases e
    rw [puts]; simpa using length
  · rw [← same k]
    have val : (put true).val = t.val.set n.val true := by rw [puts]; simp
    simp only [drops,Option.bind_some,val]
    by_cases here : k = n.val
    · subst here
      rw [List.getElem?_set_self (by omega)]; simp
    · rw [List.getElem?_set_ne (Ne.symm here)]; simp [here]

open Classical in
private theorem word_exact (live : Live) (file : FileId) (sections w : Std.Usize) (seen now : Set Nat) (v : Views live seen now)
    (small : 64 * w.val + 64 ≤ 2^32) :
    ∀ (xs : List Nat) (bits : Std.U64) (table : Option (alloc.vec.Vec Bool)) (swept : Std.Usize), Wasm.Marks.hot bits.bv = xs →
      Sized sections.val table → swept.val + xs.length ≤ Std.Usize.max →
      (∀ x ∈ xs, 64 * w.val + x < sections.val ∧ Valid live (at_ file (64 * w.val + x))) →
      ∃ table' swept', bald_gc_state.sweep_file_loop0_loop0 live file sections table swept w bits = ok (table',swept') ∧
        Sized sections.val table' ∧ swept'.val ≤ swept.val + xs.length ∧
        ∀ n, drops table' n = (drops table n || decide (∃ x ∈ xs, n = 64 * w.val + x ∧ place live (at_ file n) ∉ seen)) := by
  intro xs
  induction xs with
  | nil =>
    intro bits table swept bare sized room _
    have zero : bits = 0#u64 := by
      by_contra nz
      have nz : bits.bv ≠ 0 := fun e => nz ((UScalar.eq_equiv_bv_eq _ _).mpr e)
      rw [Wasm.Marks.peel nz] at bare
      cases bare
    refine ⟨table,swept,LoopRounds.last ?_,sized,by simp,by simp⟩
    simp [bald_gc_state.sweep_file_loop0_loop0.body,zero]
  | cons x xs ih =>
    intro bits table swept bare sized room known
    have nz : bits.bv ≠ 0 := fun e => by
      have : Wasm.Marks.hot bits.bv = [] := by rw [e]; exact Wasm.Marks.cold
      rw [this] at bare
      cases bare
    have test : (bits != 0#u64) = true := by
      simpa using fun e : bits = 0#u64 => nz ((UScalar.eq_equiv_bv_eq _ _).mp e)
    rw [Wasm.Marks.peel nz,List.cons.injEq] at bare
    obtain ⟨is,bare⟩ := bare
    have low : x < 64 := by rw [← is]; exact ((Wasm.Marks.mem _ _).mp (Wasm.Marks.picked nz)).1
    have trail := Wasm.Marks.scalarFirst bits nz
    rw [is] at trail
    have cap : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    obtain ⟨here,valid⟩ := known x (by simp)
    obtain ⟨p,mul,mul_wraps,p_is⟩ := Straight.timesSize w 64#usize (by change w.val * 64 ≤ _; omega)
    have p_is : p.val = w.val * 64 := p_is
    obtain ⟨n,sum,sum_wraps,n_is⟩ := Straight.plusSize p (UScalar.cast .Usize (core.num.U64.trailing_zeros bits)) (by rw [trail,p_is]; omega)
    have n_is : n.val = 64 * w.val + x := by rw [n_is,trail,p_is]; omega
    have one : 1 ≤ bits.val := by
      have : bits.val ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq e)
      omega
    obtain ⟨b1,sub,sub_wraps,b1_is⟩ := Straight.minus64 bits 1#u64 one
    have b1_is : b1.val = bits.val - 1 := b1_is
    have cleared : (bits &&& b1).bv = Wasm.Marks.clear bits.bv := by
      have : b1.bv = bits.bv - 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact one)]
        exact b1_is
      rw [Straight.bvAnd,this]; rfl
    have number : bald_input_types.SectionId.from_usize_unchecked n = ok ⟨BitVec.ofNat 32 n.val⟩ := section_number n (by omega)
    have back : (UScalar.cast .Usize (⟨BitVec.ofNat 32 n.val⟩ : Std.U32) : Std.Usize) = n := by
      apply UScalar.eq_of_val_eq
      have : (⟨BitVec.ofNat 32 n.val⟩ : Std.U32).val = n.val := by
        change (BitVec.ofNat 32 n.val).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      exact (U32.cast_Usize_val_eq _).trans this
    have bare2 : Wasm.Marks.hot (U64.bv (bits &&& b1)) = xs := (congrArg Wasm.Marks.hot cleared).trans bare
    obtain ⟨alive,get,sees⟩ := LiveMark.get_sees live (at_ file n.val) (n_is ▸ valid) seen now v
    have later : ∀ y ∈ xs, 64 * w.val + y < sections.val ∧ Valid live (at_ file (64 * w.val + y)) := fun y hy => known y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons] at room
    cases alive with
    | true =>
      obtain ⟨table',swept',run,sized',count,all⟩ := ih (bits &&& b1) table swept bare2 sized (by omega) later
      refine ⟨table',swept',?_,sized',by simp only [List.length_cons]; omega,fun k => ?_⟩
      · unfold bald_gc_state.sweep_file_loop0_loop0 at run ⊢
        refine (LoopRounds.more ?_).trans run
        simp only [bald_gc_state.sweep_file_loop0_loop0.body,test,ite_true,mul,mul_wraps,lift,bind_ok,sum,sum_wraps,number,sub,sub_wraps,
          bald_input_types.InputSectionId.new,show Live.get live ⟨file,⟨BitVec.ofNat 32 n.val⟩⟩ = ok true from get]
      · rw [all k]
        congr 1
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨y,hy,rest⟩; exact ⟨y,List.mem_cons_of_mem _ hy,rest⟩
        · rintro ⟨y,hy,e,dead⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · rw [e,← n_is] at dead
            exact absurd (sees.mp rfl) dead
          · exact ⟨y,hy,e,dead⟩
    | false =>
      have dead : place live (at_ file n.val) ∉ seen := fun h => by simpa using sees.mpr h
      obtain ⟨t,put_table,slot,put,taken,indexed,sized1,first⟩ := dropped sections n (by omega) table sized
      obtain ⟨swept1,add,add_wraps,swept1_is⟩ := Straight.plusSize swept 1#usize (by simp; omega)
      have swept1_is : swept1.val = swept.val + 1 := swept1_is
      obtain ⟨table',swept',run,sized',count,all⟩ := ih (bits &&& b1) (put_table (put true)) swept1 bare2 sized1 (by omega) later
      refine ⟨table',swept',?_,sized',by simp only [List.length_cons]; omega,fun k => ?_⟩
      · unfold bald_gc_state.sweep_file_loop0_loop0 at run ⊢
        refine (LoopRounds.more ?_).trans run
        simp only [bald_gc_state.sweep_file_loop0_loop0.body,test,ite_true,mul,mul_wraps,lift,bind_ok,sum,sum_wraps,number,sub,sub_wraps,
          bald_input_types.InputSectionId.new,show Live.get live ⟨file,⟨BitVec.ofNat 32 n.val⟩⟩ = ok false from get,Bool.false_eq_true,ite_false,
          add,add_wraps,taken,uncurry,bald_input_types.SectionId.index,back,indexed]
      · rw [all k,first k,Bool.or_assoc]
        congr 1
        rw [← Bool.decide_or]
        apply decide_eq_decide.mpr
        constructor
        · rintro (e | ⟨y,hy,rest⟩)
          · exact ⟨x,by simp,by omega,e ▸ dead⟩
          · exact ⟨y,List.mem_cons_of_mem _ hy,rest⟩
        · rintro ⟨y,hy,e,dead⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact .inl (by omega)
          · exact .inr ⟨y,hy,e,dead⟩

open Classical in
theorem sweep_exact (live : Live) (file : FileId) (sections : Std.Usize) (candidates : Slice Std.U64) (table : Option (alloc.vec.Vec Bool))
    (seen now : Set Nat) (v : Views live seen now) (sized : Sized sections.val table) (small : 64 * candidates.val.length < 2^32)
    (known : ∀ n, bit candidates.val n = true → n < sections.val ∧ Valid live (at_ file n)) :
    ∃ counts table', sweep_file live file sections candidates table = ok (counts,table') ∧ Sized sections.val table' ∧
      ∀ n, drops table' n = (drops table n || (bit candidates.val n && decide (place live (at_ file n) ∉ seen))) := by
  suffices goal : ∀ (rest : List Std.U64) (i : Std.Usize) (table : Option (alloc.vec.Vec Bool)) (total swept : Std.Usize),
      candidates.val.drop i.val = rest → Sized sections.val table → i.val + rest.length = candidates.val.length →
      total.val ≤ 64 * i.val → swept.val ≤ 64 * i.val →
      ∃ table' total' swept', bald_gc_state.sweep_file_loop0 ⟨⟨candidates,i.val⟩,i⟩ live file sections table total swept = ok (table',total',swept') ∧
        Sized sections.val table' ∧ ∀ n, drops table' n =
          (drops table n || decide (64 * i.val ≤ n ∧ bit candidates.val n = true ∧ place live (at_ file n) ∉ seen)) by
    obtain ⟨table',total,swept,run,sized',all⟩ := goal candidates.val 0#usize table 0#usize 0#usize (by simp) sized (by simp) (by simp) (by simp)
    refine ⟨(total,swept),table',?_,sized',fun n => ?_⟩
    · simp only [bald_gc_state.sweep_file,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
      exact (Straight.pass run _).trans rfl
    · rw [all n]; simp
  intro rest
  induction rest with
  | nil =>
    intro i table total swept start sized count _ _
    have past := List.drop_eq_nil_iff.mp start
    refine ⟨table,total,swept,LoopRounds.last ?_,sized,fun n => ?_⟩
    · have none_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64)
          ⟨⟨candidates,i.val⟩,i⟩ = ok (none,⟨⟨candidates,i.val⟩,i⟩) := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        exact (Straight.pass (LoopRounds.noItem candidates i.val start) _).trans rfl
      simp [bald_gc_state.sweep_file_loop0.body,none_]
    · have : ¬ (64 * i.val ≤ n ∧ bit candidates.val n = true ∧ place live (at_ file n) ∉ seen) := by
        rintro ⟨far,on,-⟩
        have : candidates.val[n / 64]? = none := List.getElem?_eq_none (by omega)
        simp [bit,this] at on
      simp [this]
  | cons word rest ih =>
    intro i table total swept start sized count few few'
    obtain ⟨item,start',-⟩ := LoopRounds.item candidates i.val word rest start
    simp only [List.length_cons] at count
    have here : candidates.val[i.val]? = some word := by
      have := List.getElem?_drop (xs := candidates.val) (i := i.val) (j := 0)
      rw [start] at this
      simpa using this.symm
    have cap : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    obtain ⟨n,sum,-,is⟩ := Straight.plusSize i 1#usize (by simp; omega)
    have is : n.val = i.val + 1 := by rw [is]; rfl
    have next_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64)
        ⟨⟨candidates,i.val⟩,i⟩ = ok (some (i,word),⟨⟨candidates,n.val⟩,n⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass item _).trans ?_
      simp only [sum,bind_ok,is]
      rfl
    have on (x : Nat) (hx : x < 64) : bit candidates.val (64 * i.val + x) = word.bv.getLsbD x := by
      simp [bit,show (64 * i.val + x) / 64 = i.val by omega,show (64 * i.val + x) % 64 = x by omega,here]
    have ones := Wasm.Marks.scalarOnes word
    have few64 := Wasm.Marks.capacity word.bv
    obtain ⟨total1,add,add_wraps,total1_is⟩ := Straight.plusSize total (UScalar.cast .Usize (core.num.U64.count_ones word)) (by rw [ones]; omega)
    obtain ⟨table1,swept1,inner,sized1,count1,first⟩ := word_exact live file sections i seen now v (by omega) _ word table swept rfl sized (by omega)
      (fun x hx => by
        obtain ⟨hx,set⟩ := (Wasm.Marks.mem _ _).mp hx
        exact known _ ((on x hx).trans set))
    obtain ⟨table',total',swept',run,sized',all⟩ := ih n table1 total1 swept1 (by rw [is]; exact start') sized1 (by omega)
      (by rw [total1_is,ones]; omega) (by omega)
    refine ⟨table',total',swept',?_,sized',fun k => ?_⟩
    · unfold bald_gc_state.sweep_file_loop0 at run ⊢
      refine (LoopRounds.more ?_).trans run
      unfold bald_gc_state.sweep_file_loop0.body
      refine (Straight.pass next_ _).trans ?_
      simp only [uncurry,lift,bind_ok,add,add_wraps]
      exact (Straight.pass inner _).trans rfl
    · rw [all k,first k,Bool.or_assoc]
      congr 1
      rw [← Bool.decide_or]
      apply decide_eq_decide.mpr
      constructor
      · rintro (⟨x,hx,e,dead⟩ | ⟨far,rest⟩)
        · obtain ⟨hx,set⟩ := (Wasm.Marks.mem _ _).mp hx
          exact ⟨by omega,by rw [e,on x hx]; exact set,dead⟩
        · exact ⟨by omega,rest⟩
      · rintro ⟨far,set,dead⟩
        by_cases near : k < 64 * n.val
        · refine .inl ⟨k - 64 * i.val,(Wasm.Marks.mem _ _).mpr ⟨by omega,?_⟩,by omega,dead⟩
          rw [← on _ (by omega),show 64 * i.val + (k - 64 * i.val) = k by omega]
          exact set
        · exact .inr ⟨by omega,set,dead⟩

/-- What marks a global as swept: its section is a candidate without a mark, so `sweep_file` drops it. -/
theorem sweeps_exact (live : Live) (candidates : Slice Std.U64) (s : InputSectionId) (seen now : Set Nat) (v : Views live seen now)
    (known : bit candidates.val s.«section».val = true → Valid live s) :
    ∃ b, sweeps live candidates s = ok b ∧ (b = true ↔ bit candidates.val s.«section».val = true ∧ place live s ∉ seen) := by
  have wide : (UScalar.cast .Usize s.«section» : Std.Usize).val = s.«section».val := by simp
  obtain ⟨w,div,w_is⟩ := Straight.result (Usize.div_spec (UScalar.cast .Usize s.«section») (y := 64#usize) (by decide))
  obtain ⟨k,rem,k_is⟩ := Straight.result (Usize.rem_spec (UScalar.cast .Usize s.«section») (y := 64#usize) (by decide))
  have w_is : w.val = s.«section».val / 64 := by rw [w_is,wide]; rfl
  have k_is : k.val = s.«section».val % 64 := by rw [k_is,wide]; rfl
  have low : k.val < 64 := by rw [k_is]; exact Nat.mod_lt _ (by decide)
  have up : (1#u64 <<< k : Result Std.U64) = ok ⟨1#64 <<< k.val⟩ := by
    change UScalar.shiftLeft 1#u64 _ = _
    simp only [UScalar.shiftLeft,UScalarTy.numBits,low,ite_true]
    rfl
  have up_wraps : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 k) = ⟨1#64 <<< k.val⟩ := by
    have same : (UScalar.cast .U32 k : Std.U32).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (low.trans (by decide))
    rw [Straight.shlU64By _ _ (by rw [same]; exact low),same]
    rfl
  unfold sweeps
  simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok,lift,div,rem]
  by_cases inside : w.val < candidates.val.length
  · have at_ : candidates.val[s.«section».val / 64]? = some candidates.val[w.val] := by rw [← w_is]; exact List.getElem?_eq_getElem inside
    obtain ⟨_,word,rfl⟩ := Straight.result (Slice.index_usize_spec candidates w inside)
    have less : w < Slice.len candidates := by scalar_tac
    have on : bit candidates.val s.«section».val = candidates.val[w.val].bv.getLsbD k.val := by simp only [bit,at_,Option.any_some,k_is]; rfl
    simp only [less,ite_true,word,bind_ok,up,up_wraps]
    by_cases set : bit candidates.val s.«section».val = true
    · obtain ⟨alive,get,sees⟩ := LiveMark.get_sees live s (known set) seen now v
      have some_ : (candidates.val[w.val] &&& ⟨1#64 <<< k.val⟩ != 0#u64) = true := by
        rw [bne_iff_ne,ne_eq,LiveMark.bit_zero _ _ low,← on,set]; decide
      refine ⟨!alive,?_,?_⟩
      · split
        · simp only [get,bind_ok]; cases alive <;> rfl
        · rename_i no; exact absurd some_ no
      · simp only [set,true_and]
        cases alive <;> simp_all
    · have none_ : (candidates.val[w.val] &&& ⟨1#64 <<< k.val⟩ != 0#u64) = false := by
        rw [bne_eq_false_iff_eq,LiveMark.bit_zero _ _ low,← on]; simpa using set
      refine ⟨false,?_,by simp [set]⟩
      split
      · rename_i yes; exact absurd (none_.symm.trans yes) (by decide)
      · rfl
  · have less : ¬ w < Slice.len candidates := by scalar_tac
    have out : bit candidates.val s.«section».val = false := by
      simp only [bit,← w_is,List.getElem?_eq_none (Nat.le_of_not_lt inside),Option.any_none]
    simp only [less,ite_false]
    exact ⟨_,rfl,by simp [out]⟩

#print axioms sweep_exact
#print axioms sweeps_exact
end SweepFile
