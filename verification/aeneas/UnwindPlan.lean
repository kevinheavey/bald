import UnwindRegular

/-! Whatever the planner's probe table and counts do, the pages that it
makes hold all entries, and each page names its entries' encodings. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind_table UnwindBytes UnwindTable
open MachoLink.Tables.Unwinding (Stored Group first)
namespace UnwindPlan

set_option linter.unusedSimpArgs false

abbrev Slots := Array Std.U16 512#usize

theorem encodings_value : plan.ENCODINGS.val = 256 := by simp [plan.ENCODINGS]

theorem slots_value : plan.SLOTS = ok 512#usize := by
  obtain ⟨a,mul,_,is⟩ := Straight.timesSize 2#usize plan.ENCODINGS (by rw [encodings_value]; scalar_tac)
  have is : a.val = (512#usize : Std.Usize).val := by rw [is,encodings_value]; rfl
  unfold plan.SLOTS
  exact mul.trans (congrArg ok (UScalar.eq_of_val_eq is))

theorem words_value : plan.PAGE_WORDS = ok 1021#usize := by
  obtain ⟨a,div,isa⟩ := UScalar.div_spec 4096#usize (y := 4#usize) (by decide)
  have isa : a.val = 1024 := isa
  obtain ⟨b,sub,_,isb⟩ := Straight.minusSize a 3#usize (by rw [isa]; decide)
  have isb : b.val = 1021 := by rw [isb,isa]; rfl
  unfold plan.PAGE_WORDS
  exact (Straight.pass div _).trans (sub.trans (congrArg ok (UScalar.eq_of_val_eq isb)))

/-- An index that the search finds has the encoding, and a slot that it
gives is one of the table's. The slots can hold anything. -/
theorem find (slots : Slots) (known : Slice Std.U32) (encoding : Std.U32) :
    ∃ r, plan.find slots known encoding = ok r ∧ ((∃ i, r = .Ok i ∧ known.val[i.val]? = some encoding) ∨
      ∃ at_, r = .Err at_ ∧ at_.val < 512) := by
  obtain ⟨r,run,is⟩ := Straight.result (loop.spec_decr_nat
    (body := fun p : core.ops.range.Range Std.Usize × Std.Usize => plan.find_loop.body 512#usize slots known encoding p.1 p.2)
    (measure := fun p => p.1.«end».val - p.1.start.val)
    (inv := fun p => p.2.val < 512)
    (post := fun r => (∃ i, r = .Ok i ∧ known.val[i.val]? = some encoding) ∨ ∃ at_, r = .Err at_ ∧ at_.val < 512)
    (x := (⟨0#usize,512#usize⟩,UScalar.cast .Usize (⟨(core.num.U32.wrapping_mul encoding 2654435761#u32).bv >>> 23⟩ : Std.U32)))
    (fun ⟨it,at_⟩ small => by
      obtain ⟨⟨o,it'⟩,next,both⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_spec it)
      have both : (if it.start.val < it.«end».val then o = some it.start ∧ it'.start.val = it.start.val + 1
        else o = none ∧ it'.start = it.start) ∧ it'.«end» = it.«end» := both
      obtain ⟨cases,last⟩ := both
      split at cases
      · rename_i more
        obtain ⟨rfl,start⟩ := cases
        obtain ⟨slot,read,_⟩ := Straight.result (Array.index_usize_spec slots at_ (by simpa using small))
        obtain ⟨a,add,wadd,isa⟩ := Straight.plusSize at_ 1#usize (by change at_.val + 1 ≤ _; scalar_tac)
        obtain ⟨b,rem,isb⟩ := Straight.result (UScalar.rem_spec a (y := 512#usize) (by decide))
        have isb : b.val = a.val % 512 := isb
        have on : it'.«end».val - it'.start.val < it.«end».val - it.start.val := by rw [last,start]; omega
        rw [show plan.find_loop.body 512#usize slots known encoding it at_ = _ from
          (Straight.pass next _).trans (Straight.pass read _)]
        generalize core.convert.num.FromUsizeU16.from slot = n
        by_cases empty : n = 0#usize
        · simp only [uncurry,lift,step_eq,bind_ok,empty,ite_true,WP.spec_ok]
          exact .inr ⟨_,rfl,small⟩
        have pos : 0 < n.val := Nat.pos_of_ne_zero fun h => empty (UScalar.eq_of_val_eq h)
        obtain ⟨m,sub,wsub,ism⟩ := Straight.minusSize n 1#usize pos
        have ism : m.val = n.val - 1 := ism
        by_cases inside : n ≤ Slice.len known
        · have inside' : n.val ≤ known.val.length := by
            have : n.val ≤ (Slice.len known).val := inside
            simpa using this
          obtain ⟨x,at',isx⟩ := Straight.result (Slice.index_usize_spec known m (by change m.val < known.val.length; omega))
          by_cases same : x = encoding
          · simp only [uncurry,lift,step_eq,bind_ok,empty,inside,ite_true,ite_false,sub,wsub,at',same,WP.spec_ok]
            refine .inl ⟨_,rfl,?_⟩
            rw [List.getElem?_eq_getElem (by omega),← same,isx]
          · simp only [uncurry,lift,step_eq,bind_ok,empty,inside,ite_true,ite_false,sub,wsub,at',same,add,wadd,rem,WP.spec_ok]
            exact ⟨by rw [isb]; omega,on⟩
        · simp only [uncurry,lift,step_eq,bind_ok,empty,inside,ite_false,add,wadd,rem,WP.spec_ok]
          exact ⟨by rw [isb]; omega,on⟩
      · obtain ⟨rfl,_⟩ := cases
        rw [show plan.find_loop.body 512#usize slots known encoding it at_ = _ from Straight.pass next _]
        simp only [uncurry,WP.spec_ok]
        exact .inr ⟨_,rfl,small⟩)
    (by
      have value : (⟨(core.num.U32.wrapping_mul encoding 2654435761#u32).bv >>> 23⟩ : Std.U32).val =
          (core.num.U32.wrapping_mul encoding 2654435761#u32).val >>> 23 := BitVec.toNat_ushiftRight _ _
      have small : (core.num.U32.wrapping_mul encoding 2654435761#u32).val < 2^32 :=
        (core.num.U32.wrapping_mul encoding 2654435761#u32).hBounds
      have cast : (UScalar.cast .Usize (⟨(core.num.U32.wrapping_mul encoding 2654435761#u32).bv >>> 23⟩ : Std.U32)).val =
          (⟨(core.num.U32.wrapping_mul encoding 2654435761#u32).bv >>> 23⟩ : Std.U32).val := by simp
      dsimp only
      rw [cast,value,Nat.shiftRight_eq_div_pow]
      omega))
  have shift := Straight.shr (core.num.U32.wrapping_mul encoding 2654435761#u32) 23#i32 (by decide)
  have shift' := Straight.shrU32 (core.num.U32.wrapping_mul encoding 2654435761#u32) 23#i32 (by decide)
  refine ⟨r,?_,is⟩
  simp only [plan.find,lift,step_eq,bind_ok,shift,shift',slots_value]
  exact run

theorem mask_value : plan.OFFSET_MASK.val = 2^24 - 1 := by simp [plan.OFFSET_MASK]

/-- Each entry's index names its encoding, near the first function. -/
def Named (known : List Std.U32) (start : Nat) (es : List Item) (indexes : List Std.U8) : Prop :=
  ∀ x ∈ es.zip indexes, known[x.2.val]? = some x.1.encoding ∧ start ≤ x.1.func_off.val ∧ x.1.func_off.val - start < 2^24

/-- What a page takes from the entries, and the encodings that it adds. -/
def Filled (known : List Std.U32) (start : Nat) (es : List Item) (r : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32) : Prop :=
  0 < r.1.val.length ∧ r.1.val.length ≤ es.length ∧ r.1.val.length ≤ 1021 ∧
    ∃ own, r.2.val = known ++ own ∧ r.2.val.length ≤ 256 ∧ Named r.2.val start (es.take r.1.val.length) r.1.val

theorem Named.grow {known more : List Std.U32} {start : Nat} {es : List Item} {indexes : List Std.U8}
    (h : Named known start es indexes) : Named (known ++ more) start es indexes := fun x mem => by
  obtain ⟨called,near⟩ := h x mem
  exact ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp called).1]; exact called,near⟩

theorem Named.add {known : List Std.U32} {start : Nat} {es : List Item} {indexes : List Std.U8} {e : Item} {i : Std.U8}
    (h : Named known start es indexes) (len : es.length = indexes.length) (called : known[i.val]? = some e.encoding)
    (low : start ≤ e.func_off.val) (near : e.func_off.val - start < 2^24) :
    Named known start (es ++ [e]) (indexes ++ [i]) := by
  intro x mem
  rw [List.zip_append len] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact h x mem
  · simp only [List.zip_cons_cons,List.zip_nil_right,List.mem_singleton] at mem
    subst mem
    exact ⟨called,low,near⟩

theorem fill (es : Slice Item) (known : alloc.vec.Vec Std.U32) (slots : Slots) (few : known.val.length ≤ 127)
    (some : es.val ≠ []) (sorted : es.val.Pairwise fun a b => a.func_off.val < b.func_off.val) :
    ∃ r, plan.fill es known slots = ok r ∧
      Filled known.val (first (es.val.map entry)) es.val r := by
  obtain ⟨e0,rest,here⟩ := List.exists_cons_of_ne_nil some
  have start : first (es.val.map entry) = e0.func_off.val := by simp [here,first,entry]
  have zero : Slice.index_usize es 0#usize = ok e0 := by simp [Slice.index_usize,here]
  have low : ∀ e ∈ es.val, e0.func_off.val ≤ e.func_off.val := by
    intro e mem
    rw [here] at mem sorted
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 e mem)
  rw [start]
  have enc := encodings_value
  have mask := mask_value
  have wideU : (1021 : Nat) ≤ Std.Usize.max := by scalar_tac
  let I (xs : List Item) (s : alloc.vec.Vec Std.U32 × Slots × alloc.vec.Vec Std.U8 × Std.Usize) : Prop :=
    ∃ taken own, es.val = taken ++ xs ∧ taken.length = s.2.2.1.val.length ∧ s.1.val = known.val ++ own ∧
      s.1.val.length ≤ 256 ∧ s.2.2.2.val + taken.length ≤ 1021 ∧ (taken = [] → own = [] ∧ s.2.2.2.val = 1021) ∧
      Named s.1.val e0.func_off.val taken s.2.2.1.val
  have finish : ∀ xs s, I xs s → s.2.2.1.val.length ≠ 0 → Filled known.val e0.func_off.val es.val (s.2.2.1,s.1) := by
    rintro xs s ⟨taken,own,all,len,grown,most,words,_,named⟩ ne
    refine ⟨by dsimp only; omega,by rw [all,List.length_append]; dsimp only; omega,by dsimp only; omega,own,grown,most,?_⟩
    dsimp only
    rw [all,← len,List.take_left]
    exact named
  obtain ⟨r,run,is⟩ := each (body := fun p => plan.fill_loop.body e0.func_off p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    I (Filled known.val e0.func_off.val es.val)
    (fun it s run h => by
      refine ⟨(s.2.2.1,s.1),Straight.pass run _,finish [] s h ?_⟩
      obtain ⟨taken,own,all,len,_⟩ := h
      rw [← len,← List.append_nil taken,← all,here]; simp)
    (fun it t e xs s run h => by
      have done : s.2.2.1.val.length ≠ 0 → Filled known.val e0.func_off.val es.val (s.2.2.1,s.1) := finish _ s h
      obtain ⟨knew,sl,indexes,words⟩ := s
      obtain ⟨taken,own,all,len,grown,most,spare,fresh,named⟩ := h
      dsimp only at all len grown most spare fresh named done
      have begin : indexes.val.length = 0 → e = e0 ∧ knew.val.length ≤ 127 ∧ words.val = 1021 := by
        intro none
        have : taken = [] := List.length_eq_zero_iff.mp (by omega)
        obtain ⟨o,w⟩ := fresh this
        rw [here,this] at all
        rw [o,List.append_nil] at grown
        exact ⟨(List.cons.inj all).1.symm,by rw [grown]; exact few,w⟩
      have low := low e (by rw [all]; simp)
      obtain ⟨d,sub,wsub,isd⟩ := Straight.minus32 e.func_off e0.func_off low
      change (∃ r, plan.fill_loop.body e0.func_off it knew sl indexes words = _ ∧ _) ∨
        ∃ s', plan.fill_loop.body e0.func_off it knew sl indexes words = _ ∧ _
      by_cases far : d >= plan.OFFSET_MASK
      · have far' : plan.OFFSET_MASK.val ≤ d.val := far
        refine .inl ⟨(indexes,knew),(Straight.pass run _).trans ?_,done fun none => ?_⟩
        · simp only [uncurry,lift,step_eq,bind_ok,sub,wsub,far,ite_true]
        · rw [(begin none).1] at isd; omega
      have near : d.val < 2^24 := by
        have : ¬ plan.OFFSET_MASK.val ≤ d.val := far
        omega
      obtain ⟨r,found,is⟩ := find sl (alloc.vec.Vec.deref knew) e.encoding
      rw [deref_val] at is
      rcases is with ⟨i,rfl,called⟩ | ⟨at_,rfl,slot⟩
      · have inside : i.val < knew.val.length := (List.getElem?_eq_some_iff.mp called).1
        by_cases full : words < 1#usize
        · have full' : words.val < 1 := full
          refine .inl ⟨(indexes,knew),(Straight.pass run _).trans ?_,done fun none => ?_⟩
          · simp only [uncurry,lift,step_eq,bind_ok,sub,wsub,far,ite_false,found,full,ite_true]
          · have := (begin none).2.2; omega
        · have full' : ¬ words.val < 1 := full
          obtain ⟨w,less,wless,isw⟩ := Straight.minusSize words 1#usize (by change 1 ≤ _; omega)
          have isw : w.val = words.val - 1 := isw
          obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec indexes (UScalar.cast .U8 i) (by omega))
          have small : (UScalar.cast .U8 i).val = i.val := by simp; omega
          refine .inr ⟨(knew,sl,v,w),(Straight.pass run _).trans ?_,taken ++ [e],own,by simp [all],
            by simp [isv,len],grown,most,by simp; omega,by simp,?_⟩
          · simp only [uncurry,lift,step_eq,bind_ok,sub,wsub,far,ite_false,found,full,less,wless,push]
          · dsimp only
            rw [isv]
            exact named.add len (by rw [small]; exact called) low (by omega)
      · by_cases full : words < 2#usize
        · have full' : words.val < 2 := full
          refine .inl ⟨(indexes,knew),(Straight.pass run _).trans ?_,done fun none => ?_⟩
          · simp only [uncurry,lift,step_eq,bind_ok,sub,wsub,far,ite_false,found,full,ite_true]
          · have := (begin none).2.2; omega
        have full' : ¬ words.val < 2 := full
        have count : (alloc.vec.Vec.len knew).val = knew.val.length := by simp
        by_cases many : alloc.vec.Vec.len knew >= plan.ENCODINGS
        · have many' : plan.ENCODINGS.val ≤ (alloc.vec.Vec.len knew).val := many
          refine .inl ⟨(indexes,knew),(Straight.pass run _).trans ?_,done fun none => ?_⟩
          · simp only [uncurry,lift,step_eq,bind_ok,sub,wsub,far,ite_false,found,full,many,ite_true]
          · have := (begin none).2.1; omega
        have many' : ¬ plan.ENCODINGS.val ≤ (alloc.vec.Vec.len knew).val := many
        obtain ⟨w,less,wless,isw⟩ := Straight.minusSize words 2#usize (by change 2 ≤ _; omega)
        have isw : w.val = words.val - 2 := isw
        obtain ⟨v,push,isv⟩ := Straight.result
          (alloc.vec.Vec.push_spec indexes (UScalar.cast .U8 (alloc.vec.Vec.len knew)) (by omega))
        obtain ⟨k,push',isk⟩ := Straight.result (alloc.vec.Vec.push_spec knew e.encoding (by omega))
        obtain ⟨a,noted,_⟩ := Straight.result (Array.update_spec sl at_ (UScalar.cast .U16 (alloc.vec.Vec.len k))
          (by simpa using slot))
        have small : (UScalar.cast .U8 (alloc.vec.Vec.len knew)).val = knew.val.length := by simp; omega
        refine .inr ⟨(k,a,v,w),(Straight.pass run _).trans ?_,taken ++ [e],own ++ [e.encoding],by simp [all],
          by simp [isv,len],by simp [isk,grown],by simp [isk]; omega,by simp; omega,by simp,?_⟩
        · simp only [uncurry,lift,step_eq,bind_ok,sub,wsub,far,ite_false,found,full,many,less,wless,push,push',noted]
        · dsimp only
          rw [isv,isk]
          exact named.grow.add len (by rw [small]; simp) low (by omega))
    es.val ⟨es,0⟩ (known,slots,alloc.vec.Vec.with_capacity Std.U8 (core.cmp.impls.OrdUsize.min 1021#usize (Slice.len es)),1021#usize) rfl
    ⟨[],[],by simp,by simp [alloc.vec.Vec.with_capacity],by simp,by dsimp only; omega,Nat.le_refl 1021,fun _ => ⟨rfl,rfl⟩,by intro x mem; simp at mem⟩
  refine ⟨r,?_,is⟩
  refine (Straight.pass zero _).trans ((Straight.pass words_value _).trans ?_)
  exact (Straight.pass (x := (core.cmp.impls.OrdUsize.min 1021#usize (Slice.len es))) rfl _).trans
    ((Straight.pass (x := (⟨es,0⟩ : Iter _)) rfl _).trans run)

/-- The common encodings start the known ones, whatever the probe table does. -/
theorem seed (common : Slice Std.U32) (few : common.val.length ≤ 127) (known : alloc.vec.Vec Std.U32) (slots : Slots)
    (empty : known.val = []) :
    ∃ r, plan.pages_loop0 ⟨common,0⟩ known slots = ok r ∧ r.1.val = common.val := by
  have wide : (127 : Nat) < Std.Usize.max := by scalar_tac
  exact each (body := fun p => plan.pages_loop0.body p.1 p.2.1 p.2.2)
    (fun xs s => common.val = s.1.val ++ xs) (fun r => r.1.val = common.val)
    (fun it s run h => ⟨s,Straight.pass run _,by rw [h,List.append_nil]⟩)
    (fun it t x xs s run h => by
      obtain ⟨known,slots⟩ := s
      have h : common.val = known.val ++ x :: xs := h
      have short : known.val.length < 127 := by
        have := congrArg List.length h
        simp only [List.length_append,List.length_cons] at this; omega
      obtain ⟨r,found,is⟩ := find slots (alloc.vec.Vec.deref known) x
      obtain ⟨k,push,isk⟩ := Straight.result (alloc.vec.Vec.push_spec known x (by omega))
      rcases is with ⟨i,rfl,_⟩ | ⟨at_,rfl,slot⟩
      · refine .inr ⟨(k,slots),(Straight.pass run _).trans ?_,by simp [h,isk]⟩
        simp only [uncurry,lift,step_eq,bind_ok,found,push]
      · have small : (UScalar.cast .U16 (alloc.vec.Vec.len known)).val = known.val.length := by simp; omega
        obtain ⟨n,add,wadd,_⟩ := plus16 (UScalar.cast .U16 (alloc.vec.Vec.len known)) 1#u16 (by
          rw [small]; change _ + 1 < _; omega)
        obtain ⟨a,noted,_⟩ := Straight.result (Array.update_spec slots at_ n (by simpa using slot))
        refine .inr ⟨(k,a),(Straight.pass run _).trans ?_,by simp [h,isk]⟩
        simp only [uncurry,lift,step_eq,bind_ok,found,add,wadd,noted,push])
    common.val ⟨common,0⟩ (known,slots) rfl (by simp [empty])

/-- A filled page has its entries' groups. -/
theorem filled_fits {common : List Std.U32} {es : List Item} {r : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32}
    (few : common.length ≤ 127) (h : Filled common (first (es.map entry)) es r) {own : alloc.vec.Vec Std.U32}
    (is : own.val = r.2.val.drop common.length) :
    (group es (.Compressed own r.1)).Fits (common.map (·.val)) := by
  obtain ⟨some,le,small,more,grown,most,named⟩ := h
  rw [grown,List.drop_left] at is
  have len : (es.take r.1.val.length).length = r.1.val.length := by simp [le]
  have owns : own.val.length ≤ 256 := by
    rw [grown,List.length_append] at most; rw [is]; omega
  refine ⟨by simp [count,le],by simp [count,le]; omega,by simp; omega,?_,?_⟩
  · intro c mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact v.hBounds
  intro x mem
  have start : first ((es.take r.1.val.length).map entry) = first (es.map entry) := by
    cases es with
    | nil => simp
    | cons e es =>
      obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt some)
      rw [eq]; simp [first]
  change x ∈ ((es.take r.1.val.length).map entry).zip (r.1.val.map (·.val)) at mem
  rw [List.zip_map] at mem
  obtain ⟨⟨e,i⟩,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨called,low,near⟩ := named _ inside
  dsimp only [Prod.map]
  refine ⟨i.hBounds,?_,?_,?_⟩
  · rw [← List.map_append,is,← grown,List.getElem?_map,called]; rfl
  · change first ((es.take r.1.val.length).map entry) ≤ _; rw [start]; exact low
  · change _ - first ((es.take r.1.val.length).map entry) < _; rw [start]; exact near

/-- What the loop does with the page that it chose. -/
def close (common : Slice Std.U32) (grown : alloc.vec.Vec Std.U32) (done_ : alloc.vec.Vec write.Page) (rest : Slice Item)
    (page : write.Page) : Result (ControlFlow (alloc.vec.Vec Std.U32 × alloc.vec.Vec write.Page × Slice Item)
      (alloc.vec.Vec write.Page)) := do
  let known3 ← alloc.vec.Vec.truncate grown (Slice.len common)
  let i3 ← write.Page.count page
  let rest1 ← core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice UnwindEntry) rest { start := i3 }
  let pages1 ← alloc.vec.Vec.push done_ page
  ok (cont (known3,pages1,rest1))

theorem pages_divide (es : Slice Item) (common : Slice Std.U32) (few : common.val.length ≤ 127)
    (sorted : es.val.Pairwise fun a b => a.func_off.val < b.func_off.val) :
    ∃ ps, plan.pages es common = ok ps ∧ Divides (common.val.map (·.val)) es.val ps.val := by
  obtain ⟨⟨known,slots⟩,seeded,isk⟩ := seed common few (alloc.vec.Vec.with_capacity Std.U32 plan.ENCODINGS)
    (Std.Array.repeat 512#usize 0#u16) (by simp [alloc.vec.Vec.with_capacity])
  have isk : known.val = common.val := isk
  have top : es.val.length ≤ Std.Usize.max := es.property
  obtain ⟨ps,run,is⟩ := Straight.result (loop.spec_decr_nat
    (body := fun p : alloc.vec.Vec Std.U32 × alloc.vec.Vec write.Page × Slice Item =>
      plan.pages_loop1.body common slots p.1 p.2.1 p.2.2)
    (measure := fun p => p.2.2.val.length)
    (inv := fun p => p.1.val = common.val ∧ (p.2.2.val.Pairwise fun a b => a.func_off.val < b.func_off.val) ∧
      p.2.1.val.length + p.2.2.val.length ≤ es.val.length ∧
      ∀ ps, Divides (common.val.map (·.val)) p.2.2.val ps → Divides (common.val.map (·.val)) es.val (p.2.1.val ++ ps))
    (post := fun ps => Divides (common.val.map (·.val)) es.val ps.val)
    (x := (known,alloc.vec.Vec.new write.Page,es)) (fun ⟨known,done_,rest⟩ h => by
      obtain ⟨isk,sorted,room,all⟩ := h
      dsimp only at isk sorted room all ⊢
      by_cases none : rest.val = []
      · have : core.slice.Slice.is_empty rest = ok true := by simp [core.slice.Slice.is_empty,none]
        rw [show plan.pages_loop1.body common slots known done_ rest = _ from Straight.pass this _]
        simp only [ite_true,WP.spec_ok]
        have := all [] none
        rwa [List.append_nil] at this
      have more : core.slice.Slice.is_empty rest = ok false := by simp [core.slice.Slice.is_empty,none]
      have pos : 0 < rest.val.length := List.length_pos_iff.mpr none
      obtain ⟨⟨indexes,grown⟩,filled,good⟩ := fill rest known slots (by rw [isk]; exact few) none sorted
      rw [isk] at good
      have good' := good
      obtain ⟨some,le,_,more',isg,most,_⟩ := good'
      dsimp only at some le isg most
      -- Whichever page is chosen, it divides.
      have next (page : write.Page) (lo : 0 < count page) (hi : count page ≤ rest.val.length)
          (fits : (group rest.val page).Fits (common.val.map (·.val))) :
          close common grown done_ rest page ⦃ r =>
            match r with
            | done y => Divides (common.val.map (·.val)) es.val y.val
            | cont p => (p.1.val = common.val ∧ (p.2.2.val.Pairwise fun a b => a.func_off.val < b.func_off.val) ∧
                p.2.1.val.length + p.2.2.val.length ≤ es.val.length ∧
                ∀ ps, Divides (common.val.map (·.val)) p.2.2.val ps →
                  Divides (common.val.map (·.val)) es.val (p.2.1.val ++ ps)) ∧
              p.2.2.val.length < rest.val.length ⦄ := by
        obtain ⟨k,cutk,isk⟩ := Straight.result (alloc.vec.Vec.truncate_spec grown (Slice.len common))
        obtain ⟨n,counted,isn⟩ : ∃ n, write.Page.count page = ok n ∧ n.val = count page := by
          cases page with
          | Regular n => exact ⟨n,rfl,rfl⟩
          | Compressed _ l => exact ⟨_,rfl,by simp [count]⟩
        obtain ⟨t,cutr,ist⟩ : ∃ t, core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice UnwindEntry) rest { start := n } = ok t ∧
            t.val = rest.val.drop (count page) := by
          refine ⟨rest.drop n,?_,by simp [isn]⟩
          simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,isn,hi]
        obtain ⟨q,push,isq⟩ := Straight.result (alloc.vec.Vec.push_spec done_ page (by omega))
        simp only [close,step_eq,bind_ok,cutk,counted,cutr,push,WP.spec_ok]
        refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
        · rw [isk,isg]; simp
        · rw [ist]; exact sorted.drop
        · rw [isq,ist,List.length_append,List.length_drop]; simp only [List.length_singleton]; omega
        · intro ps rest'
          rw [isq,List.append_assoc]
          exact all _ ⟨lo,hi,fits,by rw [← ist]; exact rest'⟩
        · rw [ist,List.length_drop]; omega
      have lenc : (Slice.len common).val = common.val.length := by simp
      have leng : (alloc.vec.Vec.len grown).val = grown.val.length := by simp
      obtain ⟨extra,sub,wsub,_⟩ := Straight.minusSize (alloc.vec.Vec.len grown) (Slice.len common) (by
        rw [lenc,leng,isg,List.length_append]; omega)
      obtain ⟨tail,cutt,ist⟩ : ∃ t, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) grown
          { start := Slice.len common } = ok t ∧ t.val = grown.val.drop common.val.length := by
        refine ⟨grown.slice.drop (Slice.len common),?_,by simp; rfl⟩
        have : common.val.length ≤ grown.slice.val.length := by
          change _ ≤ grown.val.length; rw [isg,List.length_append]; omega
        simp [alloc.vec.Vec.index,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,this]
      obtain ⟨own,copied,iso⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU32
        (alloc.vec.Vec.with_capacity Std.U32 extra) tail (by intro x _; rfl) (by
          have := grown.property
          rw [ist]; simp [alloc.vec.Vec.with_capacity]; scalar_tac))
      have iso : own.val = grown.val.drop common.val.length := by
        rw [iso,ist]; simp [alloc.vec.Vec.with_capacity]
      have packed := filled_fits (r := (indexes,grown)) few good iso
      suffices h : ∃ page, plan.pages_loop1.body common slots known done_ rest = close common grown done_ rest page ∧
          0 < count page ∧ count page ≤ rest.val.length ∧ (group rest.val page).Fits (common.val.map (·.val)) by
        obtain ⟨page,eq,lo,hi,fits⟩ := h
        rw [eq]
        refine WP.spec_mono (next page lo hi fits) ?_
        rintro (_ | _) h <;> exact h
      by_cases short : alloc.vec.Vec.len indexes < Slice.len rest
      · by_cases sparse : alloc.vec.Vec.len indexes < 511#usize
        · have least : (core.cmp.impls.OrdUsize.min 511#usize (Slice.len rest)).val = min 511 rest.val.length := by
            simp only [core.cmp.impls.OrdUsize.min]; split <;> rename_i h <;> simp at h ⊢ <;> omega
          refine ⟨.Regular (core.cmp.impls.OrdUsize.min 511#usize (Slice.len rest)),?_,
            by simp only [count,least]; omega,by simp only [count,least]; omega,by
              change ((rest.val.take _).map entry).length < 2^16
              rw [List.length_map,List.length_take]; simp only [count,least]; omega⟩
          simp only [plan.pages_loop1.body,close,more,filled,uncurry,lift,step_eq,bind_ok,short,sparse,ite_true,
            UnwindRegular.entries_value,Bool.false_eq_true,ite_false]
        · refine ⟨.Compressed own indexes,?_,some,le,packed⟩
          simp only [plan.pages_loop1.body,close,more,filled,uncurry,lift,step_eq,bind_ok,short,sparse,ite_true,
            UnwindRegular.entries_value,Bool.false_eq_true,ite_false,sub,wsub,cutt,copied]
      · refine ⟨.Compressed own indexes,?_,some,le,packed⟩
        simp only [plan.pages_loop1.body,close,more,filled,uncurry,lift,step_eq,bind_ok,short,Bool.false_eq_true,ite_false,
          sub,wsub,cutt,copied])
    ⟨isk,sorted,by simp [alloc.vec.Vec.new],fun ps h => by simpa [alloc.vec.Vec.new] using h⟩)
  refine ⟨ps,?_,is⟩
  refine (Straight.pass (x := (⟨common,0⟩ : Iter _)) rfl _).trans ?_
  exact (Straight.pass seeded _).trans run

#print axioms pages_divide

end UnwindPlan
