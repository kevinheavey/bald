import ChosenNumbers
import GnuMerging

/-! **Bald exports what GNU ld's rules leave**: `merge_gnu_requests` forgets, sorts and joins requests as `mergeGnu` of the claim does. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest)
open std.collections.hash.map (HashMap)
open PeParts (spelled)
open PartialLoop (bound returns pushed next_element)
open ParseRun (same)
open ChosenRequest ChosenMaps ChosenFate ChosenMerge ChosenOrder Comparisons PeLink.Link GnuMerging
namespace ChosenGnu
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Text := bstr.bstr.BStr
abbrev Key := (Text × Text) × Option Text × Option Std.U16

/-! ## Keys -/

/-- `== name`, which no claim knows. -/
def other (r : ExportRequest) : Option Text := match r.renames with
  | some ⟨_,some n,_,_,_⟩ => some n.bytes.deref
  | _ => none

def keyed (r : ExportRequest) : Key := ((r.name.bytes.deref,r.target.bytes.deref),other r,number r)

theorem key_ok (r : ExportRequest) : key r = ok (keyed r) := by
  have as_ : r.export_as = ok (other r) := by
    unfold bald_pe_export_request.ExportRequest.export_as
    rcases h : r.renames with _ | ⟨k,_ | n,i,m,u⟩
    all_goals simp [h,other,core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual,core.option.Option.map,
      bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bstr.ext_slice.ByteSlice.as_bstr.default,
      bald_pe_export_request.ExportRequest.export_as.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BStringShared2BStr.call_once,
      bald_pe_export_request.ExportRequest.export_as.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BStringShared2BStr,
      SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes]
  unfold key
  simp [as_,ordinal_ok,keyed,bald_pe_export_request.ExportRequest.target_name,bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,
    bstr.bstring.BString.as_vec,bstr.ext_slice.ByteSlice.as_bstr.default,SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes]

/-- A comparison is the equality of Lean. -/
def Exact {T : Type} [DecidableEq T] (eq : core.cmp.PartialEq T T) : Prop := ∀ a b, eq.eq a b = ok (decide (a = b))

private theorem texts : Exact bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr := by
  intro a b
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  change bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr.eq a b = _
  simp only [bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr.eq,bstr.bstr.BStr.as_bytes,bind_ok]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff,Slice.eq_iff])

private theorem pairs {A B : Type} [DecidableEq A] [DecidableEq B] {a : core.cmp.PartialEq A A} {b : core.cmp.PartialEq B B} (h : Exact a) (k : Exact b) :
    Exact (Pair.Insts.CoreCmpPartialEqPair a b) := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  change core.tuple.PartialEqPair.eq a b (x,y) (z,w) = _
  unfold core.tuple.PartialEqPair.eq
  simp only [h x z,bind_tc_ok]
  by_cases eq : x = z
  · simp [eq,k y w]
  · simp [eq]

private theorem maybe {A : Type} [DecidableEq A] {a : core.cmp.PartialEq A A} (h : Exact a) : Exact (core.cmp.PartialEqOption a) := by
  rintro (_ | x) (_ | y)
  · rfl
  · rfl
  · rfl
  · change core.option.PartialEqOption.eq a (some x) (some y) = _
    simp [core.option.PartialEqOption.eq,h x y]

private theorem numbers : Exact core.cmp.PartialEqU16 := by
  intro a b
  simp

theorem keys : Exact (Pair.Insts.CoreCmpPartialEqPair (Pair.Insts.CoreCmpPartialEqPair (core.cmp.PartialEqShared bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr)
    (core.cmp.PartialEqShared bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr)) (Pair.Insts.CoreCmpPartialEqPair (core.cmp.PartialEqOption
      (core.cmp.PartialEqShared bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr)) (core.cmp.PartialEqOption core.cmp.PartialEqU16))) :=
  pairs (pairs texts texts) (pairs (maybe texts) (maybe numbers))

/-! ## Repeats -/

theorem dedup_ok {v out : alloc.vec.Vec ExportRequest} (ran : alloc.vec.Vec.dedup_by
    merge_gnu_requests.closure.Insts.CoreOpsFunctionFnMutPairMut1ExportRequestMut2ExportRequestBool v () = ok out) :
    fresh keyed [] out.val = fresh keyed [] v.val := by
  have call (a b : ExportRequest) {r} (ran : core.ops.function.FnMut.call_mut
      merge_gnu_requests.closure.Insts.CoreOpsFunctionFnMutPairMut1ExportRequestMut2ExportRequestBool () (a,b) = ok r) :
        r = ((decide (keyed a = keyed b),a,b),()) := by
    obtain ⟨_,inner,ran⟩ := bound ran
    unfold merge_gnu_requests.closure.Insts.CoreOpsFunctionFnMutPairMut1ExportRequestMut2ExportRequestBool.call_mut at inner
    obtain ⟨_,e,inner⟩ := bound inner
    cases same ((key_ok a).symm.trans e)
    obtain ⟨_,e,inner⟩ := bound inner
    cases same ((key_ok b).symm.trans e)
    obtain ⟨_,e,inner⟩ := bound inner
    cases same ((keys (keyed a) (keyed b)).symm.trans e)
    cases same inner
    exact (same ran).symm
  have scan : ∀ (l : List ExportRequest) (last : ExportRequest) (kept : List ExportRequest), alloc.vec.Vec.dedup_by.scan
      merge_gnu_requests.closure.Insts.CoreOpsFunctionFnMutPairMut1ExportRequestMut2ExportRequestBool () last l = ok kept →
      kept = last :: adjacent keyed last l := by
    intro l
    induction l with
    | nil => intro last kept ran; exact (same ran).symm
    | cons a l ih =>
      intro last kept ran
      unfold alloc.vec.Vec.dedup_by.scan at ran
      obtain ⟨⟨⟨b,x,y⟩,_⟩,called,ran⟩ := bound ran
      cases call a last called
      unfold adjacent
      by_cases eq : keyed a = keyed last
      · simp only [eq,decide_true,ite_true] at ran ⊢
        exact ih _ _ ran
      · simp only [eq,decide_false,Bool.false_eq_true,ite_false] at ran ⊢
        obtain ⟨rest,tail,ran⟩ := bound ran
        rw [← same ran,ih _ _ tail]
  unfold alloc.vec.Vec.dedup_by at ran
  split at ran
  · rw [same ran]
  · rename_i a l is
    obtain ⟨kept,scanned,ran⟩ := bound ran
    split at ran
    · rw [← same ran,alloc.vec.Vec.from_val,scan _ _ _ scanned,is]
      unfold fresh
      rw [ite_eq_right (by simp),ite_eq_right (by simp),fresh_adjacent _ (by simp)]
    · exact (ParseRun.failed ran).elim

private theorem insert_key (seen : std.collections.hash.set.HashSet Key) (k : Key) {eq : core.cmp.Eq Key} (h : Exact eq.partialEqInst) :
    std.collections.hash.set.HashSet.insert eq seen k = ok (if k ∈ seen.keys then (false,seen) else (true,⟨k :: seen.keys⟩)) := by
  have search : ∀ l : List Key, std.collections.hash.set.search (core.borrow.Borrow.Blanket Key) eq k l = ok (decide (k ∈ l)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have borrow : core.borrow.Borrow.Blanket.borrow a = ok a := rfl
      by_cases is : a = k
      · subst is
        simp [std.collections.hash.set.search,borrow,h a a]
      · have : k ≠ a := fun h => is h.symm
        simp [std.collections.hash.set.search,borrow,h a k,is,this,ih]
  unfold std.collections.hash.set.HashSet.insert
  rw [search,bind_tc_ok]
  by_cases mem : k ∈ seen.keys <;> simp [mem]

/-- Whether each has a key that none has before. -/
def news (seen : List Key) : List ExportRequest → List Bool
  | [] => []
  | r :: l => decide (keyed r ∉ seen) :: news (if keyed r ∈ seen then seen else keyed r :: seen) l

theorem first_ok {rs : Slice ExportRequest} {keep} (ran : first_ones rs = ok keep) : keep.val = news [] rs.val := by
  unfold first_ones at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold first_ones_loop at ran
  refine returns (fun s => s.1.slice = rs ∧ s.2.2.val ++ news s.2.1.keys (rs.val.drop s.1.i) = news [] rs.val) (fun out => out.val = news [] rs.val) ?_ ?_ ran
  case refine_2 => exact ⟨rfl,by simp [alloc.vec.Vec.with_capacity]⟩
  rintro ⟨it,seen,out⟩ r ⟨whole,parts⟩ ran
  dsimp only at whole parts
  unfold first_ones_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    have := (stop rfl).1
    rw [whole] at this
    rwa [List.drop_of_length_le this,news,List.append_nil] at parts
  | some a =>
    obtain ⟨here,more⟩ := go a rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    rw [List.drop_eq_getElem_cons lt,is,news] at parts
    obtain ⟨k,e,ran⟩ := bound ran
    cases same ((key_ok a).symm.trans e)
    obtain ⟨⟨b,seen'⟩,e,ran⟩ := bound ran
    have e := (insert_key seen (keyed a) keys).symm.trans e
    obtain ⟨out',push,ran⟩ := bound ran
    cases same ran
    refine ⟨same_.trans whole,?_⟩
    dsimp only
    rw [pushed _ push,more]
    by_cases mem : keyed a ∈ seen.keys
    · simp only [mem,ite_true] at e parts
      cases same e
      simpa using parts
    · simp only [mem,ite_false] at e parts
      cases same e
      simpa using parts

private theorem unroll {T F : Type} (pred : core.ops.function.FnMut F T Bool) (f : F) (a : T) (l : List T) :
    alloc.vec.retainList pred f (a :: l) = (do
      let r ← pred.call_mut f a
      let ys ← alloc.vec.retainList pred r.2 l
      ok (if r.1 then a :: ys else ys)) := by
  rw [alloc.vec.retainList]
  rfl

theorem retain_ok {rs out : alloc.vec.Vec ExportRequest} {keep : alloc.vec.Vec Bool} (which : keep.val = news [] rs.val)
    (ran : alloc.vec.Vec.retain merge_gnu_requests.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3ExportRequestBool rs (keep,0#usize) = ok out) :
    out.val = fresh keyed [] rs.val := by
  have walk : ∀ (l : List ExportRequest) (seen : List Key) (i : Std.Usize) (ys : List ExportRequest), keep.val.drop i.val = news seen l →
      alloc.vec.retainList merge_gnu_requests.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3ExportRequestBool (keep,i) l = ok ys → ys = fresh keyed seen l := by
    intro l
    induction l with
    | nil => intro _ _ ys _ ran; exact (same ran).symm
    | cons a l ih =>
      intro seen i ys at_ ran
      unfold news at at_
      have lt : i.val < keep.val.length := by
        by_contra h
        rw [List.drop_of_length_le (Nat.le_of_not_lt h)] at at_
        cases at_
      rw [List.drop_eq_getElem_cons lt] at at_
      obtain ⟨here,later⟩ := List.cons.inj at_
      replace ran := (unroll _ _ a l).symm.trans ran
      obtain ⟨⟨b,next⟩,called,ran⟩ := bound ran
      obtain ⟨zs,rest,ran⟩ := bound ran
      have next_ : b = keep.val[i.val] ∧ ∃ j : Std.Usize, next = (keep,j) ∧ j.val = i.val+1 := by
        obtain ⟨_,inner,called⟩ := bound called
        unfold merge_gnu_requests.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3ExportRequestBool.call_mut at inner
        obtain ⟨b',found,inner⟩ := bound inner
        obtain ⟨j,plus,inner⟩ := bound inner
        cases same inner
        cases same called
        have found := PartialLoop.got _ found
        rw [List.getElem?_eq_getElem lt] at found
        have small := keep.property
        exact ⟨(Option.some.inj found).symm,j,rfl,by sum plus under keep.len⟩
      obtain ⟨which,j,rfl,plus⟩ := next_
      have := ih _ j zs (by rw [plus]; exact later) rest
      rw [← same ran,this,which,here]
      rw [fresh_cons]
      by_cases mem : keyed a ∈ seen <;> simp [mem]
  unfold alloc.vec.Vec.retain at ran
  obtain ⟨ys,kept,ran⟩ := bound ran
  have := walk rs.val [] 0#usize ys (by simpa using which) kept
  split at ran
  · rw [← same ran,alloc.vec.Vec.from_val,this]
  · exact (ParseRun.failed ran).elim

/-! ## The list in order -/

/-- A request as the claim sees it, if nobody looks at what import libraries need. -/
abbrev seen (r : ExportRequest) : Wish := wish (fun _ => []) (r,false)

theorem named_plain {r : ExportRequest} (plain : other r = none) : listed r = r.name.bytes.val := by
  unfold other at plain
  unfold listed
  rcases h : r.renames with _ | ⟨k,_ | n,i,m,u⟩ <;> simp_all

theorem same_key {a b : ExportRequest} (pa : other a = none) (pb : other b = none) : keyed a = keyed b ↔ (seen a).key = (seen b).key := by
  have text (x y : bstr.bstring.BString) : x.bytes.deref = y.bytes.deref ↔ spelled x.bytes.val = spelled y.bytes.val := by
    rw [Slice.eq_iff,PeBytes.viewed,PeBytes.viewed]
    exact ⟨congrArg spelled,SpelledOrder.spelled_inj⟩
  have count : number a = number b ↔ ((number a).map (·.val)).elim 0 (·+1) = ((number b).map (·.val)).elim 0 (·+1) := by
    cases number a <;> cases number b <;> simp [UScalar.eq_equiv]
  simp only [keyed,pa,pb,Prod.mk.injEq,text,count,Wish.key,wish,named_plain pa,named_plain pb,true_and,and_assoc]

/-- What Bald sorts by. -/
def weight (r : ExportRequest) := toLex (toLex (spelled r.name.bytes.val,spelled r.target.bytes.val),
  toLex (first (fun s : Text => spelled s.val) (other r),first (fun n : Std.U16 => n.val) (number r)))

theorem weight_rank {a b : ExportRequest} (pa : other a = none) (pb : other b = none) (h : weight a ≤ weight b) : rank (seen a) ≤ rank (seen b) := by
  have count (h : first (fun n : Std.U16 => n.val) (number a) ≤ first (fun n : Std.U16 => n.val) (number b)) :
      ((number a).map (·.val)).elim 0 (·+1) ≤ ((number b).map (·.val)).elim 0 (·+1) := by
    revert h
    cases number a <;> cases number b <;> simp [first]
  simp only [weight,pa,pb,Prod.Lex.toLex_le_toLex,Prod.Lex.toLex_lt_toLex,toLex_inj,Prod.mk.injEq,lt_irrefl,false_or,true_and,first] at h
  simp only [rank,Wish.key,wish,named_plain pa,named_plain pb,Prod.Lex.toLex_le_toLex]
  rcases h with (h | h) | ⟨⟨one,two⟩,h⟩
  · exact .inl h
  · exact .inr ⟨h.1,.inl h.2⟩
  · exact .inr ⟨one,.inr ⟨two,count h⟩⟩

/-- How Bald compares keys. -/
def comparing : core.cmp.Ord Key := Pair.Insts.CoreCmpOrd (Pair.Insts.CoreCmpOrd (Shared0A.Insts.CoreCmpOrd bstr.bstr.BStr.Insts.CoreCmpOrd)
  (Shared0A.Insts.CoreCmpOrd bstr.bstr.BStr.Insts.CoreCmpOrd)) (Pair.Insts.CoreCmpOrd (core.option.Option.Insts.CoreCmpOrd
    (Shared0A.Insts.CoreCmpOrd bstr.bstr.BStr.Insts.CoreCmpOrd)) (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdU16))

theorem sort_ok {s out : Slice ExportRequest} (ran : core.slice.Slice.sort_unstable_by
    merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering s () = ok out) :
    out.val.Perm s.val ∧ out.val.Pairwise fun a b => weight a ≤ weight b := by
  have follows : Follows (fun a b : ExportRequest => do
      let (o,_) ← merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut () (a,b)
      ok o) weight := by
    intro a b
    have texts := shared (one := bstr.bstr.BStr.Insts.CoreCmpOrd) text_order
    obtain ⟨o,run,less,eq⟩ := (Follows.pair (one := Pair.Insts.CoreCmpOrd _ _) (two := Pair.Insts.CoreCmpOrd _ _) (texts.pair texts)
      ((option texts).pair (option (one := core.cmp.OrdU16) number_order))) (keyed a) (keyed b)
    obtain ⟨q,named,before,alike⟩ := name_order a.name b.name
    cases q with
    | eq =>
      have run : comparing.cmp (keyed a) (keyed b) = ok o := run
      have call : merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut () (a,b) = ok (o,()) := by
        unfold merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut
        change (bstr.bstring.BString.Insts.CoreCmpOrd.cmp a.name b.name >>= _) = _
        rw [named,bind_tc_ok]
        simp only [key_ok,bind_ok,bind_tc_ok]
        change (comparing.cmp (keyed a) (keyed b) >>= fun o => ok (o,())) = _
        simp [run]
      exact ⟨o,by simp [call],by simpa only [weight,keyed,PeBytes.viewed] using less,by simpa only [weight,keyed,PeBytes.viewed] using eq⟩
    | lt =>
      have call : merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut () (a,b) = ok (.lt,()) := by
        unfold merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut
        simp [named]
      have := before.mp rfl
      exact ⟨.lt,by simp [call],by simp [weight,Prod.Lex.toLex_lt_toLex,this],by simp [weight,this.ne]⟩
    | gt =>
      have call : merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut () (a,b) = ok (.gt,()) := by
        unfold merge_gnu_requests.closure_2.Insts.CoreOpsFunctionFnMutPairShared1ExportRequestShared2ExportRequestOrdering.call_mut
        simp [named]
      have no : ¬spelled a.name.bytes.val < spelled b.name.bytes.val := fun h => by simpa using before.mpr h
      have no' : ¬spelled a.name.bytes.val = spelled b.name.bytes.val := fun h => by simpa using alike.mpr h
      exact ⟨.gt,by simp [call],by simp [weight,Prod.Lex.toLex_lt_toLex,no,no'],by simp [weight,no']⟩
  exact follows.sorted ran

/-! ## Joining -/

theorem join_ok {f r j : ExportRequest} (ran : join f r = ok j) : seen j = (seen f).joined (seen r) ∧ j.name = f.name ∧ other j = other f := by
  unfold join at ran
  obtain ⟨a,one,ran⟩ := bound ran
  obtain ⟨b,two,ran⟩ := bound ran
  obtain ⟨c,three,ran⟩ := bound ran
  obtain ⟨d,four,ran⟩ := bound ran
  obtain ⟨e,five,ran⟩ := bound ran
  obtain ⟨g,six,ran⟩ := bound ran
  cases same ran
  refine ⟨?_,rfl,rfl⟩
  rw [noname_ok] at four
  cases same four
  have less : e = (nameless f || nameless r) := by
    cases h : nameless f with
    | true => simp only [h,ite_true] at five; exact (same five).symm
    | false =>
      simp only [h,Bool.false_eq_true,ite_false,noname_ok] at five
      exact (same five).symm
  subst less
  unfold bald_pe_export_request.ExportNumbering.number at one two
  unfold bald_pe_export_request.ExportNumbering.gnu at six
  have named : listed {f with numbering := g, data := f.data || r.data, «private» := f.private || r.private, constant := f.constant || r.constant} = listed f := rfl
  unfold seen wish Wish.joined
  rw [named]
  have both : (number {f with numbering := g, data := f.data || r.data, «private» := f.private || r.private, constant := f.constant || r.constant}) =
      (number r).or (number f) ∧
      nameless {f with numbering := g, data := f.data || r.data, «private» := f.private || r.private, constant := f.constant || r.constant} =
        (nameless f || nameless r) := by
    unfold number nameless at *
    cases hf : f.numbering <;> cases hr : r.numbering <;> simp only [hf,hr] at one two six ⊢ <;> cases same one <;> cases same two <;>
      cases same three <;> simp at six <;> subst six <;> simp
  rw [both.1,both.2]
  simp only [forward]
  cases number r <;> simp

/-- What requests in order leave for a name. -/
def adds_up (k : List Std.U8) (l : List ExportRequest) : Option Wish :=
  ((l.filter fun r => decide (r.name.bytes.val = k)).map seen).foldl (joining Wish.joined) none

theorem adds_more (k : List Std.U8) (l : List ExportRequest) (a : ExportRequest) :
    adds_up k (l ++ [a]) = if k = a.name.bytes.val then joining Wish.joined (adds_up k l) (seen a) else adds_up k l := by
  unfold adds_up
  rw [List.filter_append,List.map_append,List.foldl_append]
  by_cases eq : k = a.name.bytes.val
  · simp [eq]
  · have : ¬a.name.bytes.val = k := fun h => eq h.symm
    simp [eq,this]

/-- A map with what is left, under the right names. -/
structure Left (m : HashMap Name ExportRequest) (l : List ExportRequest) : Prop where
  once : Once m
  has : ∀ k, (held m k).map seen = adds_up k l
  plain : ∀ k r, held m k = some r → r.name.bytes.val = k ∧ other r = none

theorem join_loop {it back w m w'} (plain : ∀ r ∈ left it, other r = none)
    (ran : merge_gnu_requests_loop it back w ⟨[]⟩ = ok (.Ok m,w')) : Left m (left it) := by
  unfold merge_gnu_requests_loop at ran
  refine returns (fun s => ∃ pre, pre ++ left s.1 = left it ∧ Left s.2.2.2 pre) (fun r => ∀ m, r.1 = .Ok m → Left m (left it)) ?_ ?_ ran m rfl
  case refine_2 => exact ⟨[],rfl,List.Pairwise.nil,fun _ => rfl,fun _ _ h => by cases h⟩
  rintro ⟨jt,back,w,m⟩ r ⟨pre,parts,inv⟩ ran
  dsimp only at parts inv
  unfold merge_gnu_requests_loop.body at ran
  obtain ⟨⟨o,jt'⟩,took,ran⟩ := bound ran
  rcases next_ok took with ⟨rfl,nil⟩ | ⟨a,rfl,cons⟩
  · cases same ran
    rw [nil,List.append_nil] at parts
    rintro _ ⟨⟩
    exact parts ▸ inv
  have pa : other a = none := plain a (by rw [← parts,cons]; simp)
  have next (m' : HashMap Name ExportRequest) (once : Once m') (j : ExportRequest) (called : j.name = a.name) (oj : other j = none)
      (is : some (seen j) = joining Wish.joined ((held m a.name.bytes.val).map seen) (seen a))
      (h : ∀ k, held m' k = if k = a.name.bytes.val then some j else held m k) :
      ∃ pre, pre ++ left jt' = left it ∧ Left m' pre := by
    refine ⟨pre ++ [a],by rw [← parts,cons]; simp,once,fun k => ?_,fun k r found => ?_⟩
    · rw [h,adds_more]
      by_cases eq : k = a.name.bytes.val
      · rw [ite_eq_left eq,ite_eq_left eq,Option.map_some,is,eq,inv.has]
      · rw [ite_eq_right eq,ite_eq_right eq,inv.has]
    · rw [h] at found
      by_cases eq : k = a.name.bytes.val
      · rw [ite_eq_left eq] at found
        cases found
        exact ⟨by rw [called,eq],oj⟩
      · rw [ite_eq_right eq] at found
        exact inv.plain k r found
  obtain ⟨put_back,looked,_,none_,put,keep⟩ := get_mut_ok (eq := bstr.bstring.BString.Insts.CoreCmpEq)
    (hash := bstr.bstring.BString.Insts.CoreHashHash) (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
    (hash' := bstr.bstring.BString.Insts.CoreHashHash) (borrow := core.borrow.Borrow.Blanket Name)
    (eq' := bstr.bstring.BString.Insts.CoreCmpEq) m a.name a.name.bytes.val (by_name a.name)
  obtain ⟨⟨_,_⟩,e,ran⟩ := bound ran
  cases same (looked.symm.trans e)
  cases there : held m a.name.bytes.val with
  | none =>
    simp only [there] at ran
    obtain ⟨_,e,ran⟩ := bound ran
    cases same ((name_clone _).symm.trans e)
    obtain ⟨old,m2,stored,has,kept⟩ := insert_ok (hash := bstr.bstring.BString.Insts.CoreHashHash)
      (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) (put_back none) a.name a
    obtain ⟨⟨_,_⟩,e,ran⟩ := bound ran
    cases same (stored.symm.trans e)
    cases same ran
    rw [none_ there] at has kept
    exact next _ (kept inv.once) a rfl pa (by rw [there]; rfl) has
  | some f =>
    simp only [there] at ran put
    have joined {j} (h : join f a = ok j) : ∃ pre, pre ++ left jt' = left it ∧ Left (put_back (some j)) pre := by
      obtain ⟨is,called,oj⟩ := join_ok h
      obtain ⟨fk,fo⟩ := inv.plain _ _ there
      exact next _ (keep inv.once _) j (called.trans (same_name.mpr fk)) (oj.trans fo) (by rw [there,is]; rfl) (put j (by simp))
    obtain ⟨⟨o2,b1,b2⟩,_,ran⟩ := bound ran
    cases o2 with
    | none =>
      obtain ⟨j,one,ran⟩ := bound ran
      cases same ran
      exact joined one
    | some ws =>
      obtain ⟨o3,_,ran⟩ := bound ran
      obtain ⟨o4,_,ran⟩ := bound ran
      cases o3 with
      | none =>
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨j,one,ran⟩ := bound ran
        cases same ran
        exact joined one
      | some x =>
        cases o4 with
        | none =>
          obtain ⟨_,_,ran⟩ := bound ran
          obtain ⟨_,_,ran⟩ := bound ran
          obtain ⟨j,one,ran⟩ := bound ran
          cases same ran
          exact joined one
        | some y =>
          dsimp only at ran
          split at ran
          · obtain ⟨_,_,ran⟩ := bound ran
            cases same ran
            rintro _ ⟨⟩
          · obtain ⟨_,_,ran⟩ := bound ran
            obtain ⟨_,_,ran⟩ := bound ran
            obtain ⟨j,one,ran⟩ := bound ran
            cases same ran
            exact joined one

/-! ## The whole function -/

/-- What the claim leaves of Bald's requests. -/
def wishes (requests : List ExportRequest) (n : Nat) : List Wish :=
  (mergeGnu id (fun _ w => w) ((told requests n).map (wish fun _ => []))).chosen

private def strip (w : Wish) : Wish := {w with directive := false}

/-- **Bald keeps and joins the requests as the claim does.** -/
theorem gnu_merged {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w m w'} (plain : ∀ r ∈ requests.val, other r = none)
    (ran : merge_gnu_requests requests n w = ok (.Ok m,w')) : Once m ∧ (∀ k r, held m k = some r → listed r = k) ∧
      (∀ x ∈ wishes requests.val n.val, ∃ e ∈ m.entries, seen e.2 = {x with directive := false}) ∧
      (∀ e ∈ m.entries, ∃ x ∈ wishes requests.val n.val, seen e.2 = {x with directive := false}) ∧ ∀ e ∈ m.entries, other e.2 = none := by
  unfold merge_gnu_requests at ran
  obtain ⟨n',least,ran⟩ := bound ran
  have least : n'.val = min n.val requests.val.length := by
    rw [← same least]
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> rename_i h <;> simp [UScalar.lt_equiv] at h ⊢ <;> omega
  obtain ⟨⟨s,back⟩,e,ran⟩ := bound ran
  cases same e
  obtain ⟨s1,turned,ran⟩ := bound ran
  obtain ⟨v2,once_,ran⟩ := bound ran
  obtain ⟨keep,which,ran⟩ := bound ran
  obtain ⟨v3,kept,ran⟩ := bound ran
  obtain ⟨⟨s3,back3⟩,e,ran⟩ := bound ran
  cases same e
  obtain ⟨s4,sorted,ran⟩ := bound ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  -- The list that Bald sorts.
  have turn : s1.val = requests.val.drop n.val ++ requests.val.take n.val := by
    unfold bald_pe_export_merge.core.slice.Slice.rotate_left at turned
    split at turned
    · rw [← same turned,Slice.from_val]
      change requests.val.drop n'.val ++ requests.val.take n'.val = _
      rw [least]
      rcases Nat.le_total n.val requests.val.length with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h,List.drop_of_length_le h,List.take_of_length_le h]
        simp
    · exact (ParseRun.failed turned).elim
  have inside : ∀ r ∈ s1.val, r ∈ requests.val := by
    intro r mem
    rw [turn] at mem
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  have news_ := retain_ok (by simpa only [PeBytes.viewed] using first_ok which) kept
  have news_ : v3.val = fresh keyed [] s1.val := by
    rw [news_]
    exact dedup_ok once_
  obtain ⟨perm,order⟩ := sort_ok sorted
  have perm : s4.val.Perm (fresh keyed [] s1.val) := news_ ▸ perm
  have members : ∀ r ∈ s4.val, other r = none := fun r mem => plain r (inside r (fresh_mem (perm.mem_iff.mp mem)).1)
  have left_ : Left m s4.val := join_loop (it := (⟨s4⟩ : alloc.vec.Vec ExportRequest)) members ran
  -- It has the wishes that GNU ld sorts, in the same order.
  have lists : s4.val.map seen = (queue id ((told requests.val n.val).map (wish fun _ => []))).map strip := by
    have parts : ((told requests.val n.val).map (wish fun _ => [])).partition (fun a => (id a).directive) =
        ((requests.val.take n.val).map fun r => wish (fun _ => []) (r,true),(requests.val.drop n.val).map fun r => wish (fun _ => []) (r,false)) := by
      unfold told
      generalize requests.val.take n.val = d
      generalize requests.val.drop n.val = o
      rw [List.partition_eq_filter_filter]
      simp [List.filter_append,List.filter_map,Function.comp_def,wish]
    have same_ : (firsts id ((requests.val.drop n.val).map (fun r => wish (fun _ => []) (r,false)) ++
        (requests.val.take n.val).map fun r => wish (fun _ => []) (r,true))).map strip = (fresh keyed [] s1.val).map seen := by
      rw [← fresh_firsts,fresh_map (key := fun w : Wish => (id w).key) (key' := fun w : Wish => w.key) (seen := []) (seen' := []) strip _ (fun _ _ _ _ => Iff.rfl) (by simp),
        fresh_map (key := keyed) (key' := fun w : Wish => w.key) (seen := []) (seen' := []) seen s1.val (fun a ma b mb => same_key (plain a (inside a ma)) (plain b (inside b mb))) (by simp),turn]
      simp only [List.map_append,List.map_map]
      rfl
    refine List.Perm.eq_of_pairwise (le := fun a b => rank a ≤ rank b) ?_ ?_ ?_ ?_
    · intro a b ma mb one two
      have whole : (s4.val.map seen).Perm ((fresh keyed [] s1.val).map seen) := perm.map seen
      have apart : ((fresh keyed [] s1.val).map seen).Pairwise fun a b => a.key ≠ b.key := by
        rw [fresh_map (key := keyed) (key' := fun w : Wish => w.key) (seen := []) (seen' := []) seen s1.val (fun a ma b mb => same_key (plain a (inside a ma)) (plain b (inside b mb))) (by simp)]
        exact fresh_apart
      have ma := whole.mem_iff.mp ma
      have mb : b ∈ (fresh keyed [] s1.val).map seen := by
        rw [← same_]
        obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mb
        refine List.mem_map_of_mem ?_
        rw [queue,parts] at mc
        exact (List.mergeSort_perm _ _).mem_iff.mp mc
      have key_ : a.key = b.key := rank_key.mp (le_antisymm one two)
      by_contra ne
      have : Std.Symm fun a b : Wish => a.key ≠ b.key := ⟨fun _ _ h => h.symm⟩
      exact apart.forall ma mb ne key_
    · refine List.pairwise_map.mpr ?_
      refine List.Pairwise.imp_of_mem (fun {a b} ma mb h => ?_) order
      exact weight_rank (members a ma) (members b mb) h
    · exact List.pairwise_map.mpr ((queue_order id _).imp fun h => h)
    · refine (perm.map seen).trans ?_
      rw [← same_,queue,parts]
      exact ((List.mergeSort_perm _ _).map strip).symm
  obtain ⟨single,stands⟩ := gnu_standing id (fun _ w => w) (fun a w h => h) ((told requests.val n.val).map (wish fun _ => []))
  have each (k : List Std.U8) : (held m k).map seen = (standing id (spelled k) (wishes requests.val n.val)).map strip := by
    rw [left_.has,adds_up,wishes,stands,joining_map (join' := Wish.joined) strip (fun _ _ => rfl)]
    congr 1
    have by_name_ : (s4.val.filter fun r => decide (r.name.bytes.val = k)).map seen = (s4.val.map seen).filter fun w => w.name == spelled k := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun r mem => ?_
      exact Bool.eq_iff_iff.mpr (by simpa [wish,named_plain (members r mem)] using ⟨congrArg spelled,SpelledOrder.spelled_inj⟩)
    rw [by_name_,lists,List.filter_map]
    rfl
  refine ⟨left_.once,fun k r at_ => (named_plain (left_.plain k r at_).2).trans (left_.plain k r at_).1,fun x mem => ?_,fun e mem => ?_,
    fun e mem => (left_.plain _ _ ((held_iff left_.once).mpr ⟨e,mem,rfl,rfl⟩)).2⟩
  · -- The name of a wish is that of a request.
    have stood := (standing_iff id single (n := x.name)).mpr ⟨mem,rfl⟩
    obtain ⟨k,called⟩ : ∃ k, x.name = spelled k := by
      rw [stands] at stood
      cases some_ : (queue id ((told requests.val n.val).map (wish fun _ => []))).filter fun a => (id a).name == x.name with
      | nil => rw [some_] at stood; cases stood
      | cons w l =>
        have mw : w ∈ (queue id ((told requests.val n.val).map (wish fun _ => []))).filter fun a => (id a).name == x.name := by rw [some_]; simp
        obtain ⟨mw,is⟩ := List.mem_filter.mp mw
        have from_ : ∀ {l : List Wish} {w}, w ∈ firsts id l → w ∈ l := by
          intro l w h
          rw [← fresh_firsts] at h
          exact (fresh_mem h).1
        have mw := from_ ((List.mergeSort_perm _ _).mem_iff.mp mw)
        have mw : w ∈ (told requests.val n.val).map (wish fun _ => []) := by
          rw [List.partition_eq_filter_filter] at mw
          rcases List.mem_append.mp mw with h | h
          · exact (List.mem_filter.mp h).1
          · exact (List.mem_filter.mp h).1
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp mw
        exact ⟨listed a.1,(show (wish (fun _ => []) a).name = x.name by simpa using is).symm⟩
    have := each k
    rw [← called,show standing id x.name (wishes requests.val n.val) = some x from stood] at this
    obtain ⟨r,found,is⟩ := Option.map_eq_some_iff.mp this
    obtain ⟨e,me,_,rfl⟩ := (held_iff left_.once).mp found
    exact ⟨e,me,is⟩
  · have here : held m e.1.bytes.val = some e.2 := (held_iff left_.once).mpr ⟨e,mem,rfl,rfl⟩
    have := each e.1.bytes.val
    rw [here] at this
    obtain ⟨x,found,is⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨x,((standing_iff id single).mp found).1,is.symm⟩

#print axioms key_ok
#print axioms keys
#print axioms dedup_ok
#print axioms first_ok
#print axioms retain_ok
#print axioms sort_ok
#print axioms weight_rank
#print axioms same_key
#print axioms join_ok
#print axioms join_loop
#print axioms gnu_merged
end ChosenGnu
