import Straight
import ArmExidx

/-! Which entries become the rows of ARM's exception index, for any number of entries and reserved slots. -/
open Aeneas Aeneas.Std Result bald_arm_exidx bald_arm_exidx.bald_arm_exidx_walk
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ExidxRows

/-- The function's address, its unwind word, the exception table it refers to, and a mark. -/
abbrev Entry := Std.U64 × Std.U32 × Option Std.U64 × Bool
abbrev Row := Std.U64 × Std.U32 × Option Std.U64

def row (e : Entry) : Row := (e.1,e.2.1,e.2.2.1)
def marked (e : Entry) (m : Bool) : Entry := (e.1,e.2.1,e.2.2.1,m)

deriving instance DecidableEq for Description

/-- What a row says: a reference to a table, no unwinding, or a description in place. -/
def kind (r : Row) : Description :=
  if r.2.2.isSome then .Table else if r.2.1.val = 1 then .CantUnwind else if 2 ^ 31 ≤ r.2.1.val then .Inline r.2.1 else .Table

/-- GNU ld drops a CANTUNWIND after another one and, if it merges, a description equal to the last. Tables are never compared. -/
def keeps (merge : Bool) (last : Option Description) (k : Description) : Bool :=
  match k with
  | .CantUnwind => last != some .CantUnwind
  | .Inline _ => !(merge && last == some k)
  | .Table => true

/-- Mark what the walk keeps. It starts at the first described function and looks at each address once. -/
def walk (merge : Bool) : Bool → Option Description → Option Std.U64 → List Entry → List Entry
  | _,_,_,[] => []
  | seen,last,previous,e :: es =>
    let seen := seen || e.2.2.2
    let looks := seen && previous != some e.1
    marked e (looks && keeps merge last (kind (row e))) :: walk merge seen (if looks then some (kind (row e)) else last) (some e.1) es

/-- The marked rows, and the first `spare` others among them. -/
def taken : Nat → List Entry → List Row
  | _,[] => []
  | spare,e :: es =>
    if e.2.2.2 then row e :: taken spare es
    else match spare with
      | 0 => taken 0 es
      | spare + 1 => row e :: taken spare es

private theorem same (a b : Description) : Description.Insts.CoreCmpPartialEqDescription.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Description.Insts.CoreCmpPartialEqDescription.eq,Discriminant.read_discriminant,Description.read_discriminant,lift,
      core.cmp.impls.PartialEqU32.eq]

private theorem same_option (a b : Option Description) :
    core.option.PartialEqOption.eq Description.Insts.CoreCmpPartialEqDescription a b = ok (a == b) := by
  cases a <;> cases b <;> simp [core.option.PartialEqOption.eq,same]
  exact (beq_eq_decide ..).symm

private theorem kind_exact (word : Std.U32) (extab : Option Std.U64) :
    unwind_kind word (core.option.Option.is_some extab) = ok (kind (0#u64,word,extab)) := by
  unfold unwind_kind kind
  cases extab with
  | some x => simp
  | none =>
    simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false,lift,bind_ok]
    split
    · rfl
    · rename_i other
      have other : word.val ≠ 1 := fun h => other (UScalar.eq_of_val_eq h)
      have top : (word &&& 2147483648#u32 = 0#u32) ↔ word.val < 2 ^ 31 := by
        rw [UScalar.eq_equiv,UScalar.val_and]
        change word.val &&& 2 ^ 31 = 0 ↔ _
        have small : word.val < 2 ^ 32 := word.bv.isLt
        rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
        by_cases h : word.val / 2 ^ 31 % 2 = 1 <;> simp [h] <;> omega
      by_cases low : word.val < 2 ^ 31
      · simp [top.mpr low,other]
        omega
      · simp [top.not.mpr low,other]
        omega

private theorem keeps_exact (merge : Bool) (last : Option Description) (k : Description) :
    Walk.keeps ⟨last,merge⟩ k = ok (keeps merge last k,⟨some k,merge⟩) := by
  unfold Walk.keeps keeps
  cases k <;> cases merge <;>
    simp only [bind_ok,lift,ite_true,ite_false,Bool.false_eq_true,Bool.false_and,Bool.true_and,Bool.not_false,same_option] <;>
    simp [bne]

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]
  simp only [bind_ok]

/-- How many entries are marked. -/
def count (es : List Entry) : Nat := es.countP (·.2.2.2)

/-- The position of the first described function. -/
def start (es : List Entry) : Option Nat := es.findIdx? (·.2.2.2)

private theorem reads (s : Slice Entry) (i : Std.Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,List.getElem?_eq_getElem h]

private theorem borrows (s : Slice Entry) (i : Std.Usize) (h : i.val < s.val.length) :
    ∃ back, Slice.index_mut_usize s i = ok (s.val[i.val],back) ∧ ∀ e, (back e).val = s.val.set i.val e := by
  obtain ⟨⟨x,back⟩,run,is,put⟩ := Straight.result (Slice.index_mut_usize_spec s i h)
  subst is put
  exact ⟨_,run,fun e => by simp⟩

private theorem mark_walk (merge : Bool) (hi : Std.Usize) : ∀ (rest pre : List Entry) (i : Std.Usize) (es : Slice Entry) (last : Option Description)
    (first : Option Std.Usize) (kept : Std.Usize) (previous : Option Std.U64),
    es.val = pre ++ rest → i.val = pre.length → hi.val = es.val.length → kept.val ≤ pre.length →
    ∃ (es' : Slice Entry) (first' : Option Std.Usize) (kept' : Std.Usize),
      rows.mark_loop ⟨i,hi⟩ es ⟨last,merge⟩ first kept previous = ok (es',first',kept') ∧
      es'.val = pre ++ walk merge first.isSome last previous rest ∧
      first'.map (·.val) = (first.map (·.val)).or ((start rest).map (· + pre.length)) ∧
      kept'.val = kept.val + count (walk merge first.isSome last previous rest) := by
  intro rest
  induction rest with
  | nil =>
    intro pre i es last first kept previous whole at_ size few
    refine ⟨es,first,kept,?_,by simp [whole,walk],by simp [start],by simp [walk,count]⟩
    rw [rows.mark_loop,loop.eq_def]
    simp [rows.mark_loop.body,stop i hi (by rw [size,whole,at_]; simp)]
  | cons e rest ih =>
    intro pre i es last first kept previous whole at_ size few
    have lt : i.val < es.val.length := by rw [whole,at_]; simp
    have here : es.val[i.val] = e := by simp [whole,at_]
    obtain ⟨j,isj,next⟩ := advance i hi (by omega)
    obtain ⟨back,borrow,put⟩ := borrows es i lt
    have get := reads es i lt
    rw [here] at get borrow
    obtain ⟨function,unwind,extab,described⟩ := e
    have fresh : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqU64) previous (some function) =
        ok (previous != some function) := by
      cases previous with
      | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
      | some p =>
        simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,core.cmp.impls.PartialEqU64.eq,bne]
        exact (beq_eq_decide ..).symm
    obtain ⟨fresh_,isf⟩ : ∃ b, b = (previous != some function) := ⟨_,rfl⟩
    obtain ⟨seen,iss⟩ : ∃ b, b = (first.isSome || described) := ⟨_,rfl⟩
    obtain ⟨looks,isl⟩ : ∃ b, b = (seen && fresh_) := ⟨_,rfl⟩
    obtain ⟨required,isr⟩ : ∃ b, b = (looks && keeps merge last (kind (function,unwind,extab))) := ⟨_,rfl⟩
    rw [← isf] at fresh
    obtain ⟨more,add,wadd,ismore⟩ := Straight.plusSize kept (core.convert.num.FromUsizeBool.from required) (by
      have : (core.convert.num.FromUsizeBool.from required).val ≤ 1 := by cases required <;> simp [core.convert.num.FromUsizeBool.from]
      have := es.property
      omega)
    have body : rows.mark_loop.body ⟨i,hi⟩ es ⟨last,merge⟩ first kept previous =
        ok (.cont (⟨j,hi⟩,back (function,unwind,extab,required),⟨if looks then some (kind (function,unwind,extab)) else last,merge⟩,
          if described && first.isNone then some i else first,more,some function)) := by
      have kinds : kind (0#u64,unwind,extab) = kind (function,unwind,extab) := rfl
      unfold rows.mark_loop.body
      simp only [next,get,bind_ok,uncurry,fresh,kind_exact,kinds,keeps_exact,lift,borrow]
      clear ih isf put isj at_ size few whole get lt ismore here
      cases described <;> cases first <;> cases fresh_ <;>
        simp_all [core.option.Option.is_none,core.option.Option.is_some]
    have moved : (back (function,unwind,extab,required)).val = (pre ++ [(function,unwind,extab,required)]) ++ rest := by
      rw [put,whole,at_]; simp
    obtain ⟨es',first',kept',run,list,position,total⟩ := ih (pre ++ [(function,unwind,extab,required)]) j _
      (if looks then some (kind (function,unwind,extab)) else last) (if described && first.isNone then some i else first) more (some function)
      moved (by simp [isj,at_]) (by rw [size,moved,whole]; simp) (by
        have : (core.convert.num.FromUsizeBool.from required).val ≤ 1 := by cases required <;> simp [core.convert.num.FromUsizeBool.from]
        rw [List.length_append,List.length_singleton]; omega)
    have seen_ : (if (described && first.isNone) = true then some i else first).isSome = seen := by
      rw [iss]; cases described <;> cases first <;> rfl
    rw [seen_] at list total
    refine ⟨es',first',kept',?_,?_,?_,?_⟩
    · rw [rows.mark_loop,again body]
      exact run
    · rw [list,List.append_assoc]
      simp only [walk,marked,row,← iss,← isf,← isl,← isr,List.singleton_append]
    · rw [position]
      cases described <;> cases first <;> simp [start,List.findIdx?_cons,at_]
      cases List.findIdx? (·.2.2.2) rest <;> simp
      omega
    · rw [total,ismore]
      have : (core.convert.num.FromUsizeBool.from required).val = if required then 1 else 0 := by cases required <;> rfl
      simp only [this,walk,marked,row,← iss,← isf,← isl,← isr,count,List.countP_cons]
      omega

private theorem pushes (v : alloc.vec.Vec Row) (r : Row) (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v r = ok w ∧ w.val = v.val ++ [r] :=
  Straight.result (alloc.vec.Vec.push_spec v r room)

private theorem select_rest (es : Slice Entry) (leading hi : Std.Usize) (size : hi.val = es.val.length) :
    ∀ (rest : List Entry) (i : Std.Usize) (out : alloc.vec.Vec Row) (spare lead : Std.Usize),
    es.val.drop i.val = rest → leading.val ≤ i.val → i.val ≤ es.val.length → out.val.length + rest.length ≤ Std.Usize.max →
    ∃ out', rows.select_loop ⟨i,hi⟩ es out spare leading lead = ok out' ∧ out'.val = out.val ++ taken spare.val rest := by
  intro rest
  induction rest with
  | nil =>
    intro i out spare lead cut _ inside _
    have : es.val.length ≤ i.val := List.drop_eq_nil_iff.mp cut
    refine ⟨out,?_,by simp [taken]⟩
    rw [rows.select_loop,loop.eq_def]
    simp [rows.select_loop.body,stop i hi (by omega)]
  | cons e rest ih =>
    intro i out spare lead cut after inside room
    have lt : i.val < es.val.length := by
      have := congrArg List.length cut
      simp at this
      omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at cut
    obtain ⟨j,isj,next⟩ := advance i hi (by omega)
    have get := reads es i lt
    rw [cut.1] at get
    have tail : es.val.drop j.val = rest := by rw [isj]; exact cut.2
    simp only [List.length_cons] at room
    obtain ⟨more,push,ism⟩ := pushes out (row e) (by omega)
    have longer : more.val.length = out.val.length + 1 := by rw [ism]; simp
    obtain ⟨function,unwind,extab,required⟩ := e
    simp only [row] at push
    have ge : i ≥ leading := after
    by_cases req : required = true
    · subst req
      obtain ⟨out',run,is⟩ := ih j more spare lead tail (by omega) (by omega) (by omega)
      refine ⟨out',?_,by rw [is,ism]; simp [taken,row]⟩
      rw [rows.select_loop,again (by simp only [rows.select_loop.body,next,get,bind_ok,uncurry,ite_true,push]; rfl)]
      exact run
    · have req : required = false := by simpa using req
      subst req
      by_cases none_ : spare.val = 0
      · obtain ⟨out',run,is⟩ := ih j out spare lead tail (by omega) (by omega) (by omega)
        have no : ¬ spare > 0#usize := by change ¬ (0#usize : Std.Usize).val < spare.val; omega
        refine ⟨out',?_,by rw [is,none_]; simp [taken]⟩
        rw [rows.select_loop,again (by simp only [rows.select_loop.body,next,get,bind_ok,uncurry,Bool.false_eq_true,ite_false,ge,ite_true,no]; rfl)]
        exact run
      · obtain ⟨less,sub,wsub,isl⟩ := Straight.minusSize spare 1#usize (by change 1 ≤ spare.val; omega)
        have isl : less.val = spare.val - 1 := isl
        obtain ⟨out',run,is⟩ := ih j more less lead tail (by omega) (by omega) (by omega)
        have yes : spare > 0#usize := by change (0#usize : Std.Usize).val < spare.val; simp; omega
        refine ⟨out',?_,?_⟩
        · rw [rows.select_loop,again (by
            simp only [rows.select_loop.body,next,get,bind_ok,uncurry,Bool.false_eq_true,ite_false,ge,ite_true,yes,lift,sub,wsub,push]; rfl)]
          exact run
        · rw [is,ism,show spare.val = less.val + 1 by omega]
          simp [taken,row]

private theorem select_lead (es : Slice Entry) (leading hi : Std.Usize) (size : hi.val = es.val.length) (inside : leading.val < es.val.length)
    (unmarked : ∀ (i : Nat) (h : i < es.val.length), i < leading.val → es.val[i].2.2.2 = false) :
    ∀ (n : Nat) (i : Std.Usize) (out : alloc.vec.Vec Row) (spare lead : Std.Usize),
    i.val + n = leading.val → lead.val ≤ spare.val → lead.val ≤ n → out.val.length + (es.val.length - i.val) ≤ Std.Usize.max →
    ∃ out', rows.select_loop ⟨i,hi⟩ es out spare leading lead = ok out' ∧
      out'.val = out.val ++ List.replicate lead.val (row es.val[leading.val]) ++ taken (spare.val - lead.val) (es.val.drop leading.val) := by
  intro n
  induction n with
  | zero =>
    intro i out spare lead at_ _ few room
    obtain ⟨out',run,is⟩ := select_rest es leading hi size _ i out spare lead rfl (by omega) (by omega) (by rw [List.length_drop]; exact room)
    exact ⟨out',run,by rw [is,show lead.val = 0 by omega,show i.val = leading.val by omega]; simp⟩
  | succ n ih =>
    intro i out spare lead at_ few few' room
    have lt : i.val < es.val.length := by omega
    obtain ⟨j,isj,next⟩ := advance i hi (by omega)
    have get := reads es i lt
    have plain := unmarked i.val lt (by omega)
    have first := reads es leading inside
    have before : ¬ i ≥ leading := by change ¬ leading.val ≤ i.val; omega
    generalize es.val[i.val] = e at get plain
    obtain ⟨function,unwind,extab,required⟩ := e
    obtain rfl : required = false := plain
    by_cases none_ : lead.val = 0
    · obtain ⟨out',run,is⟩ := ih j out spare lead (by omega) (by omega) (by omega) (by omega)
      have no : ¬ lead > 0#usize := by change ¬ (0#usize : Std.Usize).val < lead.val; omega
      refine ⟨out',?_,is⟩
      rw [rows.select_loop,again (by simp only [rows.select_loop.body,next,get,bind_ok,uncurry,Bool.false_eq_true,ite_false,before,no]; rfl)]
      exact run
    · obtain ⟨less,sub,wsub,isl⟩ := Straight.minusSize spare 1#usize (by change 1 ≤ spare.val; omega)
      have isl : less.val = spare.val - 1 := isl
      obtain ⟨fewer,sub',wsub',isf⟩ := Straight.minusSize lead 1#usize (by change 1 ≤ lead.val; omega)
      have isf : fewer.val = lead.val - 1 := isf
      obtain ⟨more,push,ism⟩ := pushes out (row es.val[leading.val]) (by omega)
      have longer : more.val.length = out.val.length + 1 := by rw [ism]; simp
      obtain ⟨out',run,is⟩ := ih j more less fewer (by omega) (by omega) (by omega) (by omega)
      have yes : lead > 0#usize := by change (0#usize : Std.Usize).val < lead.val; simp; omega
      refine ⟨out',?_,?_⟩
      · simp only [row] at push
        rw [rows.select_loop,again (by
          simp only [rows.select_loop.body,next,get,bind_ok,uncurry,Bool.false_eq_true,ite_false,before,yes,ite_true,lift,sub,wsub,sub',wsub',first,push]; rfl)]
        exact run
      · rw [is,ism,show lead.val = fewer.val + 1 by omega,show spare.val - (fewer.val + 1) = less.val - fewer.val by omega,List.replicate_succ]
        simp

private theorem walk_length (merge : Bool) : ∀ (es : List Entry) (seen : Bool) (last : Option Description) (previous : Option Std.U64),
    (walk merge seen last previous es).length = es.length
  | [],_,_,_ => rfl
  | e :: es,seen,last,previous => by simp only [walk,List.length_cons]; rw [walk_length merge es]

private theorem walk_rows (merge : Bool) : ∀ (es : List Entry) (seen : Bool) (last : Option Description) (previous : Option Std.U64),
    (walk merge seen last previous es).map row = es.map row
  | [],_,_,_ => rfl
  | e :: es,seen,last,previous => by simp only [walk,List.map_cons]; rw [walk_rows merge es]; rfl

/-- Nothing before the first described function is marked. -/
private theorem walk_before (merge : Bool) : ∀ (es : List Entry) (last : Option Description) (previous : Option Std.U64) (i : Nat)
    (h : i < (walk merge false last previous es).length), i < (start es).getD 0 → ((walk merge false last previous es)[i]).2.2.2 = false
  | [],_,_,_,h,_ => by simp [walk] at h
  | e :: es,last,previous,i,h,before => by
    by_cases d : e.2.2.2 = true
    · simp [start,List.findIdx?_cons,d] at before
    · have d : e.2.2.2 = false := by simpa using d
      cases i with
      | zero => simp [walk,marked,d]
      | succ i =>
        simp only [walk,d,Bool.or_false,Bool.false_and,Bool.false_eq_true,ite_false,List.getElem_cons_succ]
        refine walk_before merge es last (some e.1) i _ ?_
        simp only [start,List.findIdx?_cons,d,Bool.false_eq_true,ite_false] at before ⊢
        cases f : List.findIdx? (fun x : Entry => x.2.2.2) es with
        | none => rw [f] at before; simp at before
        | some k => rw [f] at before; simp at before ⊢; omega

/-- LLD's last CANTUNWIND keeps the slot that layout reserved for it. -/
def reserve (slots : Nat) (sentinel : Option Std.U64) (es : List Entry) : List Entry :=
  match es.getLast? with
  | some e => if count es < slots ∧ sentinel = some e.1 ∧ kind (row e) = .CantUnwind then es.dropLast ++ [marked e true] else es
  | none => es

/-- The first described function's row, or the first entry's if there is none. -/
def leader (es : List Entry) : Nat := (start es).getD 0

/-- The rows: first copies of the leader if the entries after it cannot fill the slots, then the marked entries and as many others as fit. -/
def chosen (es : List Entry) (slots : Nat) (merge : Bool) (sentinel : Option Std.U64) : core.result.Result (List Row) rows.Misfit :=
  let marks := walk merge false none none es
  let final := reserve slots sentinel marks
  let copies := slots - (es.length - leader es)
  if slots < count marks then .Err .Outgrown
  else if es.length < slots then .Err .Unfilled
  else .Ok ((es[leader es]?.toList.flatMap fun e => List.replicate copies (row e)) ++
    taken (slots - count final - copies) (final.drop (leader es)))

private theorem reserve_length (slots : Nat) (sentinel : Option Std.U64) (es : List Entry) : (reserve slots sentinel es).length = es.length := by
  unfold reserve
  split
  · rename_i e last
    have : es ≠ [] := by rintro rfl; simp at last
    have := List.length_pos_iff.mpr this
    split
    · simp; omega
    · rfl
  · rfl

private theorem reserve_rows (slots : Nat) (sentinel : Option Std.U64) (es : List Entry) : (reserve slots sentinel es).map row = es.map row := by
  unfold reserve
  split
  · rename_i e last
    split
    · conv => rhs; rw [← List.dropLast_append_getLast? e last]
      simp [marked,row]
    · rfl
  · rfl

private theorem cant (word : Std.U32) (extab : Option Std.U64) (f : Std.U64) :
    kind (f,word,extab) = .CantUnwind ↔ word.val = 1 ∧ extab = none := by
  unfold kind
  cases extab <;> simp
  by_cases h : word.val = 1 <;> simp [h]
  split <;> simp

private theorem count_after (l : Nat) (es : List Entry) (unmarked : ∀ (i : Nat) (h : i < es.length), i < l → es[i].2.2.2 = false) :
    count es ≤ es.length - l := by
  have parts : count es = count (es.take l) + count (es.drop l) := by
    rw [count,count,count,← List.countP_append,List.take_append_drop]
  have none_ : count (es.take l) = 0 := by
    rw [count,List.countP_eq_zero]
    intro e h
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take] at lt
    rw [List.getElem_take,unmarked i (by omega) (by omega)]
    simp
  have rest : count (es.drop l) ≤ (es.drop l).length := List.countP_le_length
  rw [List.length_drop] at rest
  omega

private theorem select_exact (es : Slice Entry) (first : Option Std.Usize) (slots kept : Std.Usize) (leading : Nat)
    (is : (first.map (·.val)).getD 0 = leading) (inside : leading < es.val.length ∨ leading = 0)
    (unmarked : ∀ (i : Nat) (h : i < es.val.length), i < leading → es.val[i].2.2.2 = false)
    (total : kept.val = count es.val) (few : kept.val ≤ slots.val) (many : slots.val ≤ es.val.length) :
    ∃ out, rows.select es first slots kept = ok out ∧
      out.val = (es.val[leading]?.toList.flatMap fun e => List.replicate (slots.val - (es.val.length - leading)) (row e)) ++
        taken (slots.val - kept.val - (slots.val - (es.val.length - leading))) (es.val.drop leading) := by
  have after := count_after leading es.val unmarked
  have len : (Slice.len es).val = es.val.length := by simp
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  obtain ⟨lead,isl,vall⟩ : ∃ lead, core.option.Option.unwrap_or first 0#usize = lead ∧ lead.val = leading := by
    refine ⟨_,rfl,?_⟩
    cases first <;> simp_all [core.option.Option.unwrap_or]
  obtain ⟨spare,sub,wsub,iss⟩ := Straight.minusSize slots kept few
  obtain ⟨rest,sub',wsub',isr⟩ := Straight.minusSize (Slice.len es) lead (by omega)
  obtain ⟨free,sub2,wsub2,isf⟩ := Straight.minusSize rest kept (by omega)
  have over : (core.num.Usize.saturating_sub spare free).val = slots.val - (es.val.length - leading) := by
    have : (core.num.Usize.saturating_sub spare free).val = spare.val - free.val := by
      have small : spare.val < 2 ^ UScalarTy.Usize.numBits := spare.bv.isLt
      change (BitVec.ofNat _ (max 0 (spare.val - free.val))).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt] <;> omega
    omega
  unfold rows.select
  simp only [sub,wsub,lift,isl,bind_ok,sub',wsub',sub2,wsub2]
  have empty : (alloc.vec.Vec.with_capacity Row slots).val = [] := by simp [alloc.vec.Vec.with_capacity]
  rcases inside with lt | none_
  · obtain ⟨out,run,is⟩ := select_lead es lead (Slice.len es) len (by omega) (fun i h b => unmarked i h (by omega)) leading 0#usize
      (alloc.vec.Vec.with_capacity Row slots) spare (core.num.Usize.saturating_sub spare free) (by omega) (by omega) (by omega)
      (by rw [empty]; simp)
    refine ⟨out,run,?_⟩
    rw [is,empty,over,iss]
    simp [vall,List.getElem?_eq_getElem lt]
  · obtain ⟨out,run,is⟩ := select_rest es lead (Slice.len es) len _ 0#usize (alloc.vec.Vec.with_capacity Row slots) spare
      (core.num.Usize.saturating_sub spare free) rfl (by omega) (by omega) (by rw [empty]; simp)
    refine ⟨out,run,?_⟩
    rw [is,empty,iss,none_,show slots.val - (es.val.length - 0) = 0 by omega]
    simp

private theorem set_last {α : Type} (l : List α) (x e : α) (n : Nat) (split_ : l = l.dropLast ++ [x]) (h : n = l.length - 1) :
    l.set n e = l.dropLast ++ [e] := by
  generalize l.dropLast = d at split_ ⊢
  subst split_
  subst h
  simp

/-- The Rust chooses these rows for any entries, with any reservation. -/
theorem choose_exact (es : Slice Entry) (slots : Std.Usize) (merge : Bool) (sentinel : Option Std.U64) :
    ∃ r es', rows.choose es slots merge sentinel = ok (r,es') ∧
      (match r with | .Ok out => .Ok out.val | .Err e => .Err e) = chosen es.val slots.val merge sentinel := by
  have top := es.property
  obtain ⟨ms,first,kept,run,list,position,total⟩ := mark_walk merge (Slice.len es) es.val [] 0#usize es none none 0#usize none
    rfl (by simp) (by simp) (by simp)
  simp only [List.nil_append,Option.isSome_none,Option.map_none,Option.none_or,List.length_nil,Nat.add_zero] at list position total
  have total : kept.val = count (walk merge false none none es.val) := by simpa using total
  have position : first.map (·.val) = start es.val := by rw [position]; cases start es.val <;> rfl
  have len : (Slice.len es).val = es.val.length := by simp
  have mlen : ms.val.length = es.val.length := by rw [list,walk_length]
  have mlen' : (Slice.len ms).val = es.val.length := by simp [mlen]
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  unfold rows.choose rows.mark
  simp only [run,bind_ok,uncurry]
  unfold chosen
  simp only [← list] at total ⊢
  by_cases out : slots.val < kept.val
  · refine ⟨.Err .Outgrown,ms,by rw [ite_eq_left (show kept > slots from out)],?_⟩
    rw [ite_eq_left (by omega)]
  rw [ite_eq_right (show ¬ kept > slots from out),ite_eq_right (show ¬ slots.val < count ms.val by omega)]
  by_cases short : es.val.length < slots.val
  · refine ⟨.Err .Unfilled,ms,by rw [ite_eq_left (show Slice.len ms < slots by change (Slice.len ms).val < _; omega)],?_⟩
    rw [ite_eq_left short]
  rw [ite_eq_right (show ¬ Slice.len ms < slots by change ¬ (Slice.len ms).val < _; omega),ite_eq_right short]
  have place : leader es.val < es.val.length ∨ leader es.val = 0 := by
    unfold leader start
    cases f : List.findIdx? (fun x : Entry => x.2.2.2) es.val with
    | none => exact .inr rfl
    | some k =>
      obtain ⟨lt,-⟩ := List.findIdx?_eq_some_iff_getElem.mp f
      exact .inl lt
  -- The rows of the entries whose marks are final.
  have finish (final : Slice Entry) (k : Std.Usize) (made : final.val = reserve slots.val sentinel ms.val) (counted : k.val = count final.val)
      (fits : k.val ≤ slots.val) (plain : ∀ (i : Nat) (h : i < final.val.length), i < leader es.val → final.val[i].2.2.2 = false) :
      ∃ v, rows.select final first slots k = ok v ∧
        v.val = (es.val[leader es.val]?.toList.flatMap fun e => List.replicate (slots.val - (es.val.length - leader es.val)) (row e)) ++
          taken (slots.val - count (reserve slots.val sentinel ms.val) - (slots.val - (es.val.length - leader es.val)))
            ((reserve slots.val sentinel ms.val).drop (leader es.val)) := by
    have flen : final.val.length = es.val.length := by rw [made,reserve_length,mlen]
    obtain ⟨v,run,is⟩ := select_exact final first slots k (leader es.val) (by rw [position]; rfl) (by rw [flen]; exact place) plain counted fits
      (by rw [flen]; omega)
    refine ⟨v,run,?_⟩
    have here (l : List Entry) : (l[leader es.val]?.toList.flatMap fun e => List.replicate (slots.val - (es.val.length - leader es.val)) (row e)) =
        ((l.map row)[leader es.val]?.toList.flatMap fun r => List.replicate (slots.val - (es.val.length - leader es.val)) r) := by
      rw [List.getElem?_map]
      cases l[leader es.val]? <;> simp
    rw [is,flen,← made,counted,here,here,made,reserve_rows,list,walk_rows]
  have before : ∀ (i : Nat) (h : i < ms.val.length), i < leader es.val → ms.val[i].2.2.2 = false := by
    intro i h b
    have := walk_before merge es.val none none i (by rw [← list]; exact h) b
    simpa only [← list] using this
  by_cases room : kept.val < slots.val
  swap
  · have same : reserve slots.val sentinel ms.val = ms.val := by
      unfold reserve
      split
      · exact ite_eq_right (fun h => by omega)
      · rfl
    obtain ⟨v,run,is⟩ := finish ms kept same.symm (by omega) (by omega) before
    exact ⟨.Ok v,ms,by simp only [show ¬ kept < slots from room,ite_false,bind_ok,uncurry,run],congrArg core.result.Result.Ok is⟩
  obtain ⟨last,sub,wsub,isl⟩ := Straight.minusSize (Slice.len ms) 1#usize (by change 1 ≤ _; omega)
  have isl : last.val = es.val.length - 1 := by rw [isl,mlen']; rfl
  have lt : last.val < ms.val.length := by omega
  have get := reads ms last lt
  obtain ⟨back,borrow,put⟩ := borrows ms last lt
  have ending : ms.val.getLast? = some ms.val[last.val] := by
    rw [List.getLast?_eq_getElem?,mlen,← isl,List.getElem?_eq_getElem lt]
  have split_ : ms.val = ms.val.dropLast ++ [ms.val[last.val]] := by
    conv => lhs; rw [← List.dropLast_append_getLast? _ ending]
  have placed : ∀ e, ms.val.set last.val e = ms.val.dropLast ++ [e] := by
    intro e
    exact set_last ms.val _ e last.val split_ (by omega)
  have counted : count ms.val = count ms.val.dropLast + if (ms.val[last.val]).2.2.2 then 1 else 0 := by
    conv => lhs; rw [split_]
    simp [count,List.countP_append,List.countP_cons]
  generalize ms.val[last.val] = e at *
  obtain ⟨function,unwind,extab,required⟩ := e
  have equal : core.option.PartialEqOption.eq core.cmp.PartialEqU64 sentinel (some function) = ok (decide (sentinel = some function)) := by
    cases sentinel <;> simp [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqU64.eq]
  have one : bald_elf_arm.EXIDX_CANTUNWIND = 1#u32 := by simp [bald_elf_arm.EXIDX_CANTUNWIND]
  have word : unwind = 1#u32 ↔ unwind.val = 1 := UScalar.eq_equiv _ _
  have small : kept < slots := room
  by_cases yes : sentinel = some function ∧ unwind.val = 1 ∧ extab = none ∧ required = false
  · obtain ⟨here,cw,plain,free⟩ := yes
    subst plain free here
    have made : reserve slots.val (some function) ms.val = ms.val.dropLast ++ [(function,unwind,none,true)] := by
      simp only [reserve,ending]
      exact ite_eq_left ⟨by omega,trivial,(cant ..).mpr ⟨cw,rfl⟩⟩
    obtain ⟨more,add,wadd,ism⟩ := Straight.plusSize kept 1#usize (by change _ + 1 ≤ _; omega)
    have ism : more.val = kept.val + 1 := ism
    have moved : (back (function,unwind,none,true)).val = reserve slots.val (some function) ms.val := by rw [put,placed,made]
    obtain ⟨v,run,is⟩ := finish (back (function,unwind,none,true)) more moved
      (by rw [moved,made,ism,total,counted]; simp [count,List.countP_append]) (by omega) (by
        intro i h b
        have len_ : (back (function,unwind,none,true)).val.length = ms.val.length := by rw [put,List.length_set]
        have : i ≠ last.val := by rcases place with p | p <;> omega
        simp only [put,List.getElem_set,Ne.symm this,ite_false]
        exact before i (by omega) b)
    refine ⟨.Ok v,back (function,unwind,none,true),?_,congrArg core.result.Result.Ok is⟩
    simp only [small,ite_true,lift,sub,wsub,get,bind_ok,uncurry,equal,decide_true,word,cw,one,core.option.Option.is_none,Option.isNone_none,
      Bool.false_eq_true,ite_false,borrow,add,wadd,run]
  · have same : reserve slots.val sentinel ms.val = ms.val := by
      simp only [reserve,ending]
      split
      · rename_i h
        obtain ⟨cw,plain⟩ := (cant ..).mp h.2.2
        have : required = true := by
          cases required
          · exact absurd ⟨h.2.1,cw,plain,rfl⟩ yes
          · rfl
        subst this
        exact split_.symm
      · rfl
    obtain ⟨v,run,is⟩ := finish ms kept same.symm (by omega) (by omega) before
    refine ⟨.Ok v,ms,?_,congrArg core.result.Result.Ok is⟩
    simp only [small,ite_true,lift,sub,wsub,get,bind_ok,uncurry,equal,one,word]
    by_cases a : sentinel = some function
    · by_cases b : unwind.val = 1
      · cases extab with
        | some x => simp [a,b,core.option.Option.is_none,run]
        | none =>
          have : required = true := by
            cases required
            · exact absurd ⟨a,b,rfl,rfl⟩ yes
            · rfl
          simp [a,b,core.option.Option.is_none,this,run]
      · simp [a,b,run]
    · simp [a,run]

/-- What the unwinder's search finds: the last row at or before an address. -/
def find (x : Nat) : Option Row → List Row → Option Row
  | found,[] => found
  | found,r :: rs => find x (if r.1.val ≤ x then some r else found) rs

/-- What it does there: nothing without a row or at a CANTUNWIND, and otherwise the row's description or exception table. -/
def program (found : Option Row) : Option (Nat × Option Std.U64) :=
  found.bind fun r => if r.2.1.val = 1 ∧ r.2.2 = none then none else some (r.2.1.val,r.2.2)

/-- The entries are sorted, all entries for one address are the same, and code that nothing describes cannot be unwound. -/
structure Coverage (es : List Entry) : Prop where
  sorted : es.Pairwise fun a b => a.1.val ≤ b.1.val
  ties : ∀ a ∈ es, ∀ b ∈ es, a.1 = b.1 → a = b
  gaps : ∀ e ∈ es, e.2.2.2 = false → e.2.1.val = 1 ∧ e.2.2.1 = none

private theorem find_append (x : Nat) : ∀ (rs ts : List Row) (found : Option Row), find x found (rs ++ ts) = find x (find x found rs) ts
  | [],_,_ => rfl
  | r :: rs,ts,found => by simp only [List.cons_append,find]; exact find_append x rs ts _

private theorem find_later (x : Nat) : ∀ (rs : List Row) (found : Option Row), (∀ r ∈ rs, x < r.1.val) → find x found rs = found
  | [],_,_ => rfl
  | r :: rs,found,h => by
    have := h r (by simp)
    rw [find,ite_eq_right (by omega)]
    exact find_later x rs found (fun q m => h q (by simp [m]))

private theorem find_same (x : Nat) (r : Row) : ∀ (n : Nat), r.1.val ≤ x → find x (some r) (List.replicate n r) = some r
  | 0,_ => rfl
  | n + 1,h => by rw [List.replicate_succ,find,ite_eq_left h]; exact find_same x r n h

/-- An entry without a mark repeats what the entry before it says. -/
def Repeats : Row → List Entry → Prop
  | _,[] => True
  | p,e :: es => (e.2.2.2 = false → p.1.val ≤ e.1.val ∧ p.2 = (row e).2) ∧ Repeats (row e) es

private theorem find_taken (x : Nat) : ∀ (es : List Entry) (spare : Nat) (p : Row) (a b : Option Row), Repeats p es →
    a.map (·.2) = b.map (·.2) → (p.1.val ≤ x → b.map (·.2) = some p.2) →
    (find x a (taken spare es)).map (·.2) = (find x b (es.map row)).map (·.2)
  | [],_,_,_,_,_,same,_ => by simpa [taken,find] using same
  | e :: es,spare,p,a,b,rep,same,here => by
    have both : ∀ spare', (find x (if (row e).1.val ≤ x then some (row e) else a) (taken spare' es)).map (·.2) =
        (find x (if (row e).1.val ≤ x then some (row e) else b) (es.map row)).map (·.2) := fun spare' =>
      find_taken x es spare' (row e) _ _ rep.2 (by split <;> simp [same]) (fun h => by rw [ite_eq_left h]; rfl)
    simp only [List.map_cons,find,taken]
    by_cases m : e.2.2.2 = true
    · rw [ite_eq_left m]; exact both spare
    · rw [ite_eq_right m]
      cases spare with
      | succ spare => exact both spare
      | zero =>
        have old := rep.1 (by simpa using m)
        refine find_taken x es 0 (row e) _ _ rep.2 ?_ (fun h => by rw [ite_eq_left h]; rfl)
        split
        · rename_i h
          rw [same,here (Nat.le_trans old.1 h),old.2]; rfl
        · exact same

private theorem kind_same {merge : Bool} (a b : Row) (k : keeps merge (some (kind a)) (kind b) = false) : a.2 = b.2 := by
  have equal : kind a = kind b ∧ kind b ≠ .Table := by
    unfold keeps at k
    split at k <;> simp_all
  obtain ⟨equal,table⟩ := equal
  obtain ⟨f,u,x⟩ := a
  obtain ⟨g,v,y⟩ := b
  unfold kind at equal table
  cases x with
  | some x => exact absurd equal.symm (by simpa using table)
  | none =>
  cases y with
  | some y => simp at table
  | none =>
    simp at equal table ⊢
    apply UScalar.eq_of_val_eq
    split_ifs at equal table <;> simp_all

private theorem walk_repeats (merge : Bool) : ∀ (es : List Entry) (p : Entry),
    (p :: es).Pairwise (fun a b => a.1.val ≤ b.1.val) → (∀ a ∈ p :: es, ∀ b ∈ p :: es, a.1 = b.1 → a = b) →
    Repeats (row p) (walk merge true (some (kind (row p))) (some p.1) es)
  | [],_,_,_ => trivial
  | e :: es,p,sorted,ties => by
    have next : (if true && some p.1 != some e.1 then some (kind (row e)) else some (kind (row p))) = some (kind (row e)) := by
      by_cases h : p.1 = e.1
      · rw [ties p (by simp) e (by simp) h]; simp
      · simp [h]
    simp only [walk,Bool.true_or]
    rw [next]
    refine ⟨fun free => ⟨?_,?_⟩,walk_repeats merge es e (List.Pairwise.of_cons sorted) (fun a ha b hb => ties a (by simp [ha]) b (by simp [hb]))⟩
    · exact (List.rel_of_pairwise_cons sorted (List.mem_cons_self) : p.1.val ≤ e.1.val)
    · by_cases h : p.1 = e.1
      · rw [ties p (by simp) e (by simp) h]; rfl
      · have fresh : (some p.1 != some e.1) = true := by simp [h]
        simp only [marked,fresh,Bool.true_and] at free
        exact kind_same (merge := merge) _ _ free

private theorem taken_sublist : ∀ (es : List Entry) (spare : Nat), (taken spare es).Sublist (es.map row)
  | [],_ => .slnil
  | e :: es,spare => by
    simp only [taken,List.map_cons]
    split
    · exact (taken_sublist es spare).cons_cons _
    · cases spare with
      | zero => exact (taken_sublist es 0).cons _
      | succ spare => exact (taken_sublist es spare).cons_cons _

private theorem taken_cons (e : Entry) (es : List Entry) (spare : Nat) : taken spare (e :: es) =
    if e.2.2.2 then row e :: taken spare es else match spare with | 0 => taken 0 es | spare + 1 => row e :: taken spare es := by
  rw [taken.eq_def]

private theorem taken_length : ∀ (es : List Entry) (spare : Nat), (taken spare es).length = count es + min spare (es.length - count es)
  | [],_ => by simp [taken,count]
  | e :: es,spare => by
    have ih := taken_length es
    have few : count es ≤ es.length := List.countP_le_length
    by_cases m : e.2.2.2 = true
    · have more : count (e :: es) = count es + 1 := by simp [count,List.countP_cons,m]
      rw [taken_cons,ite_eq_left m,more]
      simp only [List.length_cons,ih]; omega
    · have more : count (e :: es) = count es := by simp [count,List.countP_cons,m]
      rw [taken_cons,ite_eq_right m,more]
      cases spare with
      | zero => simp only [ih,List.length_cons]; omega
      | succ spare => simp only [List.length_cons,ih]; omega

private theorem taken_last : ∀ (es : List Entry) (e : Entry) (spare : Nat), e.2.2.2 = true → (taken spare (es ++ [e])).getLast? = some (row e)
  | [],e,spare,m => by simp [taken,m]
  | f :: es,e,spare,m => by
    have ih := fun spare => taken_last es e spare m
    have some_ : ∀ (r : Row) (rs : List Row), rs.getLast? = some (row e) → (r :: rs).getLast? = some (row e) := by
      intro r rs h
      cases rs with
      | nil => simp at h
      | cons a more_ => rw [List.getLast?_cons_cons]; exact h
    rw [List.cons_append,taken_cons]
    split
    · exact some_ _ _ (ih spare)
    · cases spare with
      | zero => exact ih 0
      | succ spare => exact some_ _ _ (ih spare)

/-- The first described function and what follows it, with the entries before it. -/
private theorem leading (es : List Entry) (n : Nat) (h : start es = some n) :
    ∃ pre e post, es = pre ++ e :: post ∧ pre.length = n ∧ e.2.2.2 = true ∧ ∀ q ∈ pre, q.2.2.2 = false := by
  obtain ⟨lt,yes,no⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨es.take n,es[n],es.drop (n + 1),?_,by rw [List.length_take]; omega,yes,?_⟩
  · rw [List.getElem_cons_drop,List.take_append_drop]
  · intro q m
    obtain ⟨i,li,rfl⟩ := List.mem_iff_getElem.mp m
    rw [List.length_take] at li
    rw [List.getElem_take]
    simpa using no i (by omega)

private theorem walk_append (merge : Bool) : ∀ (pre post : List Entry) (last : Option Description) (previous : Option Std.U64),
    (∀ q ∈ pre, q.2.2.2 = false) →
    walk merge false last previous (pre ++ post) = pre ++ walk merge false last ((pre.getLast?.map (·.1)).or previous) post
  | [],_,_,_,_ => by simp
  | q :: pre,post,last,previous,h => by
    have free := h q (by simp)
    have same : marked q false = q := by rw [← free]; rfl
    simp only [List.cons_append,walk,free,Bool.or_false,Bool.false_and,Bool.false_eq_true,ite_false,same]
    rw [walk_append merge pre post last (some q.1) (fun r m => h r (by simp [m]))]
    congr 3
    cases pre with
    | nil => simp
    | cons a more_ => rw [List.getLast?_cons_cons]; cases h : List.getLast? (a :: more_) <;> simp_all

private theorem repeats_mark : ∀ (es : List Entry) (l : Entry) (p : Row), Repeats p (es ++ [l]) → Repeats p (es ++ [marked l true])
  | [],l,p,_ => ⟨by simp [marked],trivial⟩
  | e :: es,l,p,h => ⟨h.1,repeats_mark es l (row e) h.2⟩

private theorem reserve_count (slots : Nat) (sentinel : Option Std.U64) (es : List Entry) (few : count es ≤ slots) :
    count (reserve slots sentinel es) ≤ slots := by
  unfold reserve
  split
  · rename_i e last
    split
    · rename_i h
      have split_ := List.dropLast_append_getLast? e last
      have : count es.dropLast ≤ count es := by
        conv => rhs; rw [← split_]
        simp [count,List.countP_append]
      have : count (es.dropLast ++ [marked e true]) = count es.dropLast + 1 := by simp [count,marked,List.countP_append]
      omega
    · exact few
  · exact few

/-- With a described function, the marks before it are untouched and it is marked itself. Every later entry without a mark repeats
the one before. -/
private theorem final_shape (es : List Entry) (merge : Bool) (slots n : Nat) (sentinel : Option Std.U64) (cov : Coverage es) (h : start es = some n) :
    ∃ pre e post marks, es = pre ++ e :: post ∧ pre.length = n ∧ e.2.2.2 = true ∧ (∀ q ∈ pre, q.2.2.2 = false) ∧
      marks.map row = post.map row ∧ Repeats (row e) marks ∧
      reserve slots sentinel (walk merge false none none es) = pre ++ e :: marks := by
  obtain ⟨pre,e,post,whole,len,yes,no⟩ := leading es n h
  have here : e ∈ es := by rw [whole]; simp
  have first : walk merge false none none es = pre ++ e :: walk merge true (some (kind (row e))) (some e.1) post := by
    rw [whole,walk_append merge pre _ none none no]
    have fresh : ((pre.getLast?.map (·.1)).or none != some e.1) = true := by
      cases last : pre.getLast? with
      | none => simp
      | some q =>
        have inside : q ∈ pre := List.mem_of_getLast? last
        have : q.1 ≠ e.1 := by
          intro same
          have equal := cov.ties q (by rw [whole]; simp [inside]) e here same
          have := no q inside
          rw [equal,yes] at this
          simp at this
        simpa using this
    have kept : keeps merge none (kind (row e)) = true := by unfold keeps; split <;> simp
    have mark : marked e true = e := by rw [← yes]; rfl
    simp only [walk,yes,Bool.or_true,fresh,Bool.and_true,kept,ite_true,mark]
  have rep : Repeats (row e) (walk merge true (some (kind (row e))) (some e.1) post) := by
    refine walk_repeats merge post e ?_ ?_
    · have := cov.sorted
      rw [whole,List.pairwise_append] at this
      exact this.2.1
    · intro a ha b hb
      exact cov.ties a (by rw [whole]; simp at ha ⊢; tauto) b (by rw [whole]; simp at hb ⊢; tauto)
  have self : (walk merge true (some (kind (row e))) (some e.1) post).map row = post.map row := walk_rows merge post _ _ _
  rw [first]
  generalize walk merge true (some (kind (row e))) (some e.1) post = marks at rep self
  unfold reserve
  split
  · rename_i l last
    split
    · rcases List.eq_nil_or_concat marks with none_ | ⟨init,l',is⟩
      · subst none_
        obtain rfl : e = l := by simpa using last
        exact ⟨pre,e,post,[],whole,len,yes,no,self,trivial,by rw [show marked e true = e by rw [← yes]; rfl]; simp⟩
      · rw [List.concat_eq_append] at is
        subst is
        obtain rfl : l' = l := by
          have : (pre ++ e :: (init ++ [l'])).getLast? = some l' := by
            rw [show pre ++ e :: (init ++ [l']) = (pre ++ e :: init) ++ [l'] by simp,List.getLast?_concat]
          rw [this] at last; simpa using last
        refine ⟨pre,e,post,init ++ [marked l' true],whole,len,yes,no,?_,repeats_mark init l' _ rep,?_⟩
        · rw [← self]; simp [marked,row]
        · rw [show pre ++ e :: (init ++ [l']) = (pre ++ e :: init) ++ [l'] by simp,List.dropLast_concat]; simp
    · exact ⟨pre,e,post,marks,whole,len,yes,no,self,rep,rfl⟩
  · exact ⟨pre,e,post,marks,whole,len,yes,no,self,rep,rfl⟩

/-- The rows when some function is described: copies of its row, itself, and then the entries after it that are marked or fit. -/
private theorem described_rows (es : List Entry) (slots n : Nat) (merge : Bool) (sentinel : Option Std.U64) (out : List Row) (cov : Coverage es)
    (h : chosen es slots merge sentinel = .Ok out) (first : start es = some n) :
    ∃ pre e post marks, es = pre ++ e :: post ∧ (∀ q ∈ pre, q.2.2.2 = false) ∧ e.2.2.2 = true ∧ marks.map row = post.map row ∧ Repeats (row e) marks ∧
      reserve slots sentinel (walk merge false none none es) = pre ++ e :: marks ∧ count marks + 1 ≤ slots ∧ slots ≤ es.length ∧
      out = List.replicate (slots - (post.length + 1)) (row e) ++ row e :: taken (slots - (count marks + 1) - (slots - (post.length + 1))) marks := by
  obtain ⟨pre,e,post,marks,whole,len,yes,no,self,rep,final⟩ := final_shape es merge slots n sentinel cov first
  have lead : leader es = pre.length := by rw [leader,first,len]; rfl
  have at_ : es[leader es]? = some e := by rw [lead,whole]; simp
  have total : count (pre ++ e :: marks) = count marks + 1 := by
    have : List.countP (fun x : Entry => x.2.2.2) pre = 0 := List.countP_eq_zero.mpr (fun q m => by simp [no q m])
    simp [count,List.countP_append,List.countP_cons,this,yes]
  have size : es.length - leader es = post.length + 1 := by rw [lead,whole]; simp
  unfold chosen at h
  simp only [final,total,size,at_] at h
  split at h
  · simp at h
  rename_i few
  split at h
  · simp at h
  rename_i many
  have counted := reserve_count slots sentinel (walk merge false none none es) (by omega)
  rw [final,total] at counted
  refine ⟨pre,e,post,marks,whole,no,yes,self,rep,final,counted,by omega,?_⟩
  simp only [core.result.Result.Ok.injEq] at h
  rw [← h,lead,List.drop_left]
  simp [taken_cons,yes]

/-- The rows when nothing is described: the entries that fit, all of them for code without an unwind program. -/
private theorem undescribed_rows (es : List Entry) (slots : Nat) (merge : Bool) (sentinel : Option Std.U64) (out : List Row)
    (h : chosen es slots merge sentinel = .Ok out) (first : start es = none) :
    ∃ final, final.map row = es.map row ∧ count final ≤ slots ∧ slots ≤ es.length ∧ out = taken (slots - count final) final := by
  have lead : leader es = 0 := by rw [leader,first]; rfl
  unfold chosen at h
  simp only [lead] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i few many
  refine ⟨reserve slots sentinel (walk merge false none none es),(reserve_rows slots sentinel _).trans (walk_rows merge es _ _ _),
    reserve_count _ _ _ (by omega),by omega,?_⟩
  simp only [core.result.Result.Ok.injEq] at h
  rw [← h,show slots - (es.length - 0) = 0 by omega]
  simp

/-- Every slot that layout reserved gets a row. -/
theorem every_slot (es : List Entry) (slots : Nat) (merge : Bool) (sentinel : Option Std.U64) (out : List Row) (cov : Coverage es)
    (h : chosen es slots merge sentinel = .Ok out) : out.length = slots := by
  cases first : start es with
  | none =>
    obtain ⟨final,self,few,many,rfl⟩ := undescribed_rows es slots merge sentinel out h first
    have len : final.length = es.length := by simpa using congrArg List.length self
    rw [taken_length]; omega
  | some n =>
    obtain ⟨pre,e,post,marks,-,-,-,self,-,-,few,many,rfl⟩ := described_rows es slots n merge sentinel out cov h first
    have len : marks.length = post.length := by simpa using congrArg List.length self
    have : count marks ≤ marks.length := List.countP_le_length
    simp only [List.length_append,List.length_replicate,List.length_cons,taken_length]; omega

/-- The rows are sorted, as the unwinder's binary search needs. -/
theorem in_order (es : List Entry) (slots : Nat) (merge : Bool) (sentinel : Option Std.U64) (out : List Row) (cov : Coverage es)
    (h : chosen es slots merge sentinel = .Ok out) : out.Pairwise fun a b => a.1.val ≤ b.1.val := by
  have rows_ : ∀ l : List Entry, l.Pairwise (fun a b => a.1.val ≤ b.1.val) → (l.map row).Pairwise (fun a b => a.1.val ≤ b.1.val) := by
    intro l p
    rw [List.pairwise_map]
    exact p
  cases first : start es with
  | none =>
    obtain ⟨final,self,few,many,rfl⟩ := undescribed_rows es slots merge sentinel out h first
    refine List.Pairwise.sublist (taken_sublist _ _) ?_
    rw [self]
    exact rows_ es cov.sorted
  | some n =>
    obtain ⟨pre,e,post,marks,whole,-,-,self,-,-,few,many,rfl⟩ := described_rows es slots n merge sentinel out cov h first
    have after : ((e :: post).map row).Pairwise (fun a b => a.1.val ≤ b.1.val) := by
      have := cov.sorted
      rw [whole,List.pairwise_append] at this
      exact rows_ _ this.2.1
    rw [List.map_cons,← self,List.pairwise_cons] at after
    have rest := List.Pairwise.sublist (taken_sublist marks (slots - (count marks + 1) - (slots - (post.length + 1)))) after.2
    have above : ∀ r ∈ taken (slots - (count marks + 1) - (slots - (post.length + 1))) marks, (row e).1.val ≤ r.1.val :=
      fun r m => after.1 r ((taken_sublist _ _).subset m)
    rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)),List.pairwise_cons.mpr ⟨above,rest⟩,?_⟩
    intro a ha b hb
    rw [List.eq_of_mem_replicate ha]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_refl _
    · exact above b hb

/-- At every address the unwinder finds the program that the entries give it, whichever rows were merged or repeated. -/
theorem same_program (es : List Entry) (slots : Nat) (merge : Bool) (sentinel : Option Std.U64) (out : List Row) (cov : Coverage es)
    (h : chosen es slots merge sentinel = .Ok out) (x : Nat) : program (find x none out) = program (find x none (es.map row)) := by
  have silent : ∀ (rs : List Row) (found : Option Row), program found = none → (∀ r ∈ rs, r.2.1.val = 1 ∧ r.2.2 = none) →
      program (find x found rs) = none := by
    intro rs
    induction rs with
    | nil => intro found p _; exact p
    | cons r rs ih =>
      intro found p all
      refine ih _ ?_ (fun q m => all q (by simp [m]))
      split
      · simp [program,all r (by simp)]
      · exact p
  cases first : start es with
  | none =>
    obtain ⟨final,self,few,many,rfl⟩ := undescribed_rows es slots merge sentinel out h first
    have none_ : ∀ r ∈ es.map row, r.2.1.val = 1 ∧ r.2.2 = none := by
      intro r m
      obtain ⟨e,inside,rfl⟩ := List.mem_map.mp m
      exact cov.gaps e inside (by simpa using List.findIdx?_eq_none_iff.mp first e inside)
    rw [silent _ none rfl none_,silent _ none rfl (fun r m => none_ r (self ▸ (taken_sublist _ _).subset m))]
  | some n =>
    have order := in_order es slots merge sentinel out cov h
    obtain ⟨pre,e,post,marks,whole,no,-,self,rep,-,few,many,rfl⟩ := described_rows es slots n merge sentinel out cov h first
    have quiet : program (find x none (pre.map row)) = none := by
      refine silent _ none rfl fun r m => ?_
      obtain ⟨q,inside,rfl⟩ := List.mem_map.mp m
      exact cov.gaps q (by rw [whole]; simp [inside]) (no q inside)
    rw [whole,List.map_append,List.map_cons,find_append,find_append,← self]
    simp only [find]
    by_cases low : (row e).1.val ≤ x
    · simp only [ite_eq_left low]
      have := find_taken x marks (slots - (count marks + 1) - (slots - (post.length + 1))) (row e) (some (row e)) (some (row e)) rep rfl (fun _ => rfl)
      have same : ∀ a b : Option Row, a.map (·.2) = b.map (·.2) → program a = program b := by
        intro a b h
        cases a <;> cases b <;> simp at h
        · rfl
        · simp only [program,Option.bind_some,h]
      exact same _ _ this
    · have after : ∀ r ∈ marks.map row, x < r.1.val := by
        have := cov.sorted
        rw [whole,List.pairwise_append,List.pairwise_cons] at this
        intro r m
        rw [self] at m
        obtain ⟨q,inside,rfl⟩ := List.mem_map.mp m
        have : e.1.val ≤ q.1.val := this.2.1.1 q inside
        have low : ¬ e.1.val ≤ x := low
        change x < q.1.val
        omega
      simp only [ite_eq_right low]
      rw [find_later x _ _ after,find_later x _ _ (fun r m => after r ((taken_sublist _ _).subset m)),
        find_later x (List.replicate _ _) none (fun r m => by rw [List.eq_of_mem_replicate m]; omega),quiet]
      rfl

/-- If layout reserved a slot for LLD's end of the code, the last row is that CANTUNWIND, also after another one. -/
theorem last_is_sentinel (es : List Entry) (slots : Nat) (merge : Bool) (e : Entry) (out : List Row)
    (h : chosen es slots merge (some e.1) = .Ok out) (last : es.getLast? = some e) (cant_ : e.2.1.val = 1 ∧ e.2.2.1 = none)
    (reserved : count (walk merge false none none es) < slots) : out.getLast? = some (row e) := by
  have filled : es ≠ [] := by rintro rfl; simp at last
  have some_ := List.length_pos_iff.mpr filled
  have mlen := walk_length merge es false none none
  obtain ⟨m,ending⟩ : ∃ m, (walk merge false none none es).getLast? = some m := by
    cases none_ : (walk merge false none none es).getLast? with
    | some m => exact ⟨m,rfl⟩
    | none =>
      rw [List.getLast?_eq_none_iff.mp none_] at mlen
      simp only [List.length_nil] at mlen
      omega
  have same : row m = row e := by
    have := congrArg List.getLast? (walk_rows merge es false none none)
    rw [List.getLast?_map,List.getLast?_map,ending,last] at this
    simpa using this
  have address : m.1 = e.1 := by
    have : (row m).1 = (row e).1 := by rw [same]
    exact this
  have final : reserve slots (some e.1) (walk merge false none none es) = (walk merge false none none es).dropLast ++ [marked m true] := by
    simp only [reserve,ending]
    exact ite_eq_left ⟨reserved,by rw [address],by rw [same]; exact (cant ..).mpr cant_⟩
  have place : leader es < es.length := by
    unfold leader
    cases f : start es with
    | none => simpa using some_
    | some k =>
      obtain ⟨lt,-⟩ := List.findIdx?_eq_some_iff_getElem.mp f
      exact lt
  unfold chosen at h
  simp only [final] at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [core.result.Result.Ok.injEq] at h
  rw [← h,List.drop_append_of_le_length (by rw [List.length_dropLast]; omega),List.getLast?_append,taken_last _ _ _ rfl]
  simp only [Option.some_or]
  rw [← same]; rfl

#print axioms choose_exact
#print axioms every_slot
#print axioms in_order
#print axioms same_program
#print axioms last_is_sentinel

end ExidxRows
