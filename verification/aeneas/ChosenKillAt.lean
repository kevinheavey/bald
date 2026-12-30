import ChosenAutomatic
import PeLinkMergingFacts

/-! **What `--kill-at` leaves of the names of exports.** Bald cuts them as the claim about PE links does, and of several that get one name the first
counts, in the order of the names before. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest)
open std.collections.hash.map (HashMap)
open PartialLoop (bound returns pushed)
open ParseRun (same)
open PeParts (spelled)
open ChosenMerge (left next_ok told)
open Comparisons (Follows)
open ChosenRequest ChosenMaps ChosenFate ChosenNumbers ChosenOrder ChosenAutomatic PeLink.Link PeLink.Meaning
namespace ChosenKillAt
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## One name -/

/-- The bytes that are left. 63 is `?`, and 64 is `@`. -/
def keeps (last : Bool) (l : List Std.U8) : List Std.U8 :=
  if l.head? = some 63#u8 then l else
    let bare := if l.head? = some 64#u8 then l.tail else l
    let left := if last && bare.contains 64#u8 then (bare.reverse.dropWhile (· != 64#u8)).tail.reverse else bare.takeWhile (· != 64#u8)
    if left.isEmpty then l else left

private theorem is_at (b : Std.U8) : (Char.ofNat b.val != '@') = (b != 64#u8) := by
  have : Char.ofNat b.val = '@' ↔ b = 64#u8 := ⟨fun h => SpelledOrder.byte_same (b := 64#u8) h,fun h => by rw [h]; rfl⟩
  rw [bne,bne,Bool.not_inj_iff]
  exact Bool.eq_iff_iff.mpr (by simpa using this)

private theorem head_is (l : List Std.U8) (b : Std.U8) (c : Char) (is : Char.ofNat b.val = c) :
    (l.map fun b => Char.ofNat b.val).head? = some c ↔ l.head? = some b := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.map_cons,List.head?_cons,Option.some.injEq,← is]
    exact ⟨SpelledOrder.byte_same,fun h => by rw [h]⟩

/-- These are the names that the claim has. -/
theorem keeps_spelled (last : Bool) (l : List Std.U8) : spelled (keeps last l) = PeLink.Link.cut last (spelled l) := by
  unfold keeps PeLink.Link.cut
  simp only [spelled,String.toList_ofList]
  by_cases mangled : l.head? = some 63#u8
  · rw [ite_eq_left mangled,ite_eq_left ((head_is l 63#u8 '?' rfl).mpr mangled)]
  rw [ite_eq_right mangled,ite_eq_right (mt (head_is l 63#u8 '?' rfl).mp mangled)]
  have bare_ : (if (l.map fun b => Char.ofNat b.val).head? = some '@' then (l.map fun b => Char.ofNat b.val).tail else l.map fun b => Char.ofNat b.val) =
      (if l.head? = some 64#u8 then l.tail else l).map fun b => Char.ofNat b.val := by
    by_cases h : l.head? = some 64#u8
    · rw [ite_eq_left h,ite_eq_left ((head_is l 64#u8 '@' rfl).mpr h),List.map_tail]
    · rw [ite_eq_right h,ite_eq_right (mt (head_is l 64#u8 '@' rfl).mp h)]
  rw [bare_]
  generalize (if l.head? = some 64#u8 then l.tail else l) = bare
  have test : ((· != '@') ∘ fun b : Std.U8 => Char.ofNat b.val) = (· != 64#u8) := funext is_at
  have has : (bare.map fun b => Char.ofNat b.val).contains '@' = bare.contains 64#u8 := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.contains_iff_mem,List.mem_map]
    exact ⟨fun ⟨b,mem,is⟩ => SpelledOrder.byte_same (b := 64#u8) is ▸ mem,fun h => ⟨_,h,rfl⟩⟩
  have left_ : (if last && (bare.map fun b => Char.ofNat b.val).contains '@' then
        (((bare.map fun b => Char.ofNat b.val).reverse.dropWhile (· != '@')).tail.reverse) else (bare.map fun b => Char.ofNat b.val).takeWhile (· != '@')) =
      (if last && bare.contains 64#u8 then (bare.reverse.dropWhile (· != 64#u8)).tail.reverse else bare.takeWhile (· != 64#u8)).map fun b => Char.ofNat b.val := by
    rw [has]
    split
    · rw [← List.map_reverse,List.dropWhile_map,test,← List.map_tail,← List.map_reverse]
    · rw [List.takeWhile_map,test]
  rw [left_,List.isEmpty_map]
  generalize (if last && bare.contains 64#u8 then (bare.reverse.dropWhile (· != 64#u8)).tail.reverse else bare.takeWhile (· != 64#u8)) = x
  cases x <;> rfl

/-- Where the loop has found the `@`: `e` counts from the start, and `n` is the length of all. -/
private def At (last : Bool) (n f : Nat) (p : List Std.U8) (e : Nat) : Prop :=
  (64#u8 ∉ p ∧ e = n) ∨ ∃ x r, p = x ++ 64#u8 :: r ∧ e = f+x.length ∧ if last then 64#u8 ∉ r else 64#u8 ∉ x

private theorem At.ends {last : Bool} {l : List Std.U8} {n f e : Nat} (h : At last n f (l.drop f) e) (n_ : n = l.length) (le : f ≤ n) :
    (l.drop f).take (e-f) = (if last && (l.drop f).contains 64#u8 then ((l.drop f).reverse.dropWhile (· != 64#u8)).tail.reverse else (l.drop f).takeWhile (· != 64#u8)) := by
  have long : (l.drop f).length = n-f := by simp [n_]
  generalize l.drop f = p at h long
  have all {x : List Std.U8} (h : 64#u8 ∉ x) : ∀ b ∈ x, (b != 64#u8) = true := fun b mem => by
    rw [bne_iff_ne]
    rintro rfl
    exact h mem
  rcases h with ⟨none_,rfl⟩ | ⟨x,r,rfl,rfl,h⟩
  · rw [List.contains_eq_mem,decide_eq_false none_,Bool.and_false,ite_eq_right (by simp),show p.takeWhile (· != 64#u8) = p by simpa using List.takeWhile_append_of_pos (l₂ := []) (all none_),List.take_of_length_le (by omega)]
  · rw [Nat.add_sub_cancel_left,List.take_left' rfl]
    cases last with
    | true =>
      rw [ite_eq_left (by simp),List.reverse_append,List.reverse_cons,List.append_assoc,List.dropWhile_append_of_pos fun b mem => all h b (List.mem_reverse.mp mem)]
      simp
    | false =>
      rw [ite_eq_right (by simp),List.takeWhile_append_of_pos (all h)]
      simp

/-- **The name is cut as the claim says.** -/
theorem cut_ok {s : Slice Std.U8} {last : Bool} {out} (ran : kill_at.cut s last = ok out) : out.val = keeps last s.val := by
  unfold kill_at.cut at ran
  obtain ⟨b,e,ran⟩ := bound ran
  have e : s.val.isEmpty = b := same (show ok s.val.isEmpty = ok b by rw [← e]; change ok s.val.isEmpty = ok (decide (s.val.length = 0)); cases s.val <;> rfl)
  subst e
  cases l : s.val with
  | nil =>
    rw [l] at ran
    cases same ran
    simp [l,keeps]
  | cons a rest =>
    rw [l] at ran
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at ran
    obtain ⟨c,e,ran⟩ := bound ran
    have first : a = c := same (show ok a = ok c by rw [← e]; simp [Slice.index_usize,l])
    subst first
    by_cases mangled : a = 63#u8
    · rw [ite_eq_left mangled] at ran
      cases same ran
      simp [l,keeps,mangled]
    rw [ite_eq_right mangled] at ran
    obtain ⟨f,e,ran⟩ := bound ran
    have start : f.val = (if a = 64#u8 then 1 else 0) := by
      split at e <;> cases same e <;> simp [*]
    have bare_ : (if (a :: rest).head? = some 64#u8 then (a :: rest).tail else a :: rest) = s.val.drop f.val := by
      rw [start,l]
      by_cases h : a = 64#u8 <;> simp [h]
    have small : f.val ≤ s.val.length := by rw [start,l]; split <;> simp
    obtain ⟨n,looped,ran⟩ := bound ran
    have found : At last s.val.length f.val (s.val.drop f.val) n.val := by
      unfold kill_at.cut_loop at looped
      refine returns (fun x => ∃ k, x.2.val = f.val+k ∧ x.2.val ≤ s.val.length ∧ At last s.val.length f.val ((s.val.drop f.val).take k) x.1.val)
        (fun n => At last s.val.length f.val (s.val.drop f.val) n.val) ?_ ⟨0,rfl,small,.inl ⟨by simp,by simp⟩⟩ looped
      rintro ⟨n,i⟩ r ⟨k,is,le,inv⟩ ran
      dsimp only at is le inv
      unfold kill_at.cut_loop.body at ran
      dsimp only at ran
      by_cases more : i < Slice.len s
      · rw [ite_eq_left more] at ran
        have lt : i.val < s.val.length := by simpa using more
        obtain ⟨b,at_,ran⟩ := bound ran
        have at_ : s.val[i.val]? = some b := by
          rw [Slice.index_usize] at at_
          split at at_ <;> simp_all
        have longer : (s.val.drop f.val).take (k+1) = (s.val.drop f.val).take k ++ [b] := by
          rw [List.take_add_one,List.getElem?_drop,← is,at_]
          rfl
        have long : ((s.val.drop f.val).take k).length = k := by simp; omega
        obtain ⟨n',new,ran⟩ := bound ran
        obtain ⟨j,next,ran⟩ := bound ran
        cases same ran
        have room : i.val+1 ≤ Std.Usize.max := Nat.le_trans lt s.property
        have next : j.val = i.val+1 := by
          first
            | simpa using ParseRun.plus next
            | rw [← same next,Std.Usize.wrapping_add_val_eq]
              refine Nat.mod_eq_of_lt ?_
              have := Nat.two_pow_pos UScalarTy.Usize.numBits
              simp only [UScalar.size_def,Std.Usize.max,Std.Usize.numBits_def] at room ⊢
              simp only [show (1#usize).val = 1 from rfl]
              omega
        refine ⟨k+1,by dsimp only; omega,by dsimp only; omega,?_⟩
        dsimp only
        rw [longer]
        generalize (s.val.drop f.val).take k = p at inv long
        by_cases here : b = 64#u8
        · rw [ite_eq_left here] at new
          subst here
          cases last with
          | true =>
            cases same new
            exact .inr ⟨p,[],rfl,by rw [is,long],by simp⟩
          | false =>
            simp only [Bool.false_eq_true,ite_false] at new
            rcases inv with ⟨none_,end_⟩ | ⟨x,r,rfl,at_n,no⟩
            · rw [ite_eq_left (by scalar_tac)] at new
              cases same new
              exact .inr ⟨p,[],rfl,by rw [is,long],by simpa using none_⟩
            · simp only [List.length_append,List.length_cons] at long
              rw [ite_eq_right (fun h => by have := congrArg UScalar.val h; simp at this; omega)] at new
              cases same new
              exact .inr ⟨x,r ++ [64#u8],by simp,at_n,no⟩
        · rw [ite_eq_right here] at new
          cases same new
          rcases inv with ⟨none_,end_⟩ | ⟨x,r,rfl,at_n,no⟩
          · exact .inl ⟨by simp [none_,Ne.symm here],end_⟩
          · refine .inr ⟨x,r ++ [b],by simp,at_n,?_⟩
            cases last with
            | true => simpa [Ne.symm here] using no
            | false => exact no
      · rw [ite_eq_right more] at ran
        cases same ran
        have ge : ¬i.val < s.val.length := by simpa using more
        rwa [List.take_of_length_le (by simp; omega)] at inv
    have ends := found.ends rfl small
    have shape : keeps last (a :: rest) = if ((s.val.drop f.val).take (n.val-f.val)).isEmpty then a :: rest else (s.val.drop f.val).take (n.val-f.val) := by
      unfold keeps
      rw [ite_eq_right (by simpa using mangled),bare_,ends]
    rw [shape]
    have high : f.val ≤ n.val ∧ n.val ≤ s.val.length := by
      rcases found with ⟨_,e⟩ | ⟨x,r,e,at_n,_⟩
      · omega
      · have := congrArg List.length e
        simp at this
        omega
    by_cases empty : f = n
    · rw [ite_eq_left empty] at ran
      cases same ran
      simp [empty,l]
    · rw [ite_eq_right empty] at ran
      have some_ : f.val < n.val := by scalar_tac
      have cuts : out.val = (s.val.drop f.val).take (n.val-f.val) := by
        simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
        split at ran
        · cases same ran
          simp [List.slice]
        · exact (ParseRun.failed ran).elim
      rw [cuts,ite_eq_right]
      simp only [List.isEmpty_iff,List.take_eq_nil_iff,List.drop_eq_nil_iff,not_or]
      omega

/-! ## Requests -/

theorem keeps_length (last : Bool) (l : List Std.U8) : (keeps last l).length ≤ l.length := by
  have bare : (if l.head? = some 64#u8 then l.tail else l).length ≤ l.length := by split <;> simp
  unfold keeps
  dsimp only
  generalize (if l.head? = some 64#u8 then l.tail else l) = p at bare
  have less_ : (if last && p.contains 64#u8 then (p.reverse.dropWhile (· != 64#u8)).tail.reverse else p.takeWhile (· != 64#u8)).length ≤ p.length := by
    split
    · rw [List.length_reverse,List.length_tail]
      refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (List.dropWhile_sublist _).length_le ?_)
      rw [List.length_reverse]
    · exact (List.takeWhile_sublist _).length_le
  generalize (if last && p.contains 64#u8 then (p.reverse.dropWhile (· != 64#u8)).tail.reverse else p.takeWhile (· != 64#u8)) = x at less_
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_trans less_ bare

/-- The request with its name cut. -/
def less (last : Bool) (r : ExportRequest) : ExportRequest :=
  {r with «name» := ⟨alloc.vec.Vec.from (keeps last r.name.bytes.val) (Nat.le_trans (keeps_length _ _) r.name.bytes.property)⟩}

theorem less_name (last : Bool) (r : ExportRequest) : (less last r).name.bytes.val = keeps last r.name.bytes.val := by
  simp [less]

/-- What both functions do with a request. -/
private theorem step_ok {r : ExportRequest} {last : Bool} {v s : _} {b : Name} (one : bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref r.name = ok v)
    (two : kill_at.cut (alloc.vec.Vec.deref v) last = ok s) (three : bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from s = ok b) :
    {r with «name» := b} = less last r := by
  obtain ⟨_,_,n,made,is⟩ := ChosenMerge.copied s
  cases same (made.symm.trans three)
  have := cut_ok two
  have whole : (alloc.vec.Vec.deref v).val = r.name.bytes.val := by
    cases same one
    exact PeBytes.viewed _
  have : b = (less last r).name := same_name.mpr (by rw [less_name,is,this,whole])
  rw [this]
  rfl

/-- **LLD cuts the name of every request.** -/
theorem cut_requests_ok {requests : alloc.vec.Vec ExportRequest} {out} (ran : kill_at.cut_requests requests = ok out) :
    out.val = requests.val.map (less false) := by
  unfold kill_at.cut_requests at ran
  obtain ⟨it,e,ran⟩ := bound ran
  cases same e
  unfold kill_at.cut_requests_loop at ran
  refine returns (fun s => s.2.val ++ (left s.1).map (less false) = requests.val.map (less false)) (fun out => out.val = requests.val.map (less false)) ?_ ?_ ran
  · rintro ⟨it,done_⟩ r inv ran
    dsimp only at inv ran
    unfold kill_at.cut_requests_loop.body at ran
    obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
    rcases next_ok took with ⟨rfl,nil⟩ | ⟨a,rfl,cons⟩
    · cases same ran
      simpa [nil] using inv
    · obtain ⟨v,one,ran⟩ := bound ran
      obtain ⟨s,two,ran⟩ := bound ran
      obtain ⟨b,three,ran⟩ := bound ran
      obtain ⟨w,put,ran⟩ := bound ran
      cases same ran
      dsimp only
      rw [pushed _ put,step_ok one two three,← inv,cons]
      simp
  · rfl

/-! ## Requests that are merged already -/

/-- The first of the requests that get the name `k`. -/
def firstCut (last : Bool) (l : List ExportRequest) (k : List Std.U8) : Option ExportRequest :=
  (l.find? fun r => decide (keeps last r.name.bytes.val = k)).map (less last)

private theorem same_as (a b : Name) : bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  change bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = _
  rw [name_eq,ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [same_name])

/-- **Of several requests that get one name the first counts, in the order of the names before.** -/
theorem cut_merged_ok {m n : HashMap Name ExportRequest} {last : Bool} (ran : kill_at.cut_merged m last = ok n) :
    Once n ∧ ∃ l : List ExportRequest, l.Perm (m.entries.map (·.2)) ∧ (l.Pairwise fun a b => spelled a.name.bytes.val ≤ spelled b.name.bytes.val) ∧
      ∀ k, held n k = firstCut last l k := by
  unfold kill_at.cut_merged at ran
  obtain ⟨vs,one,ran⟩ := bound ran
  obtain ⟨v,two,ran⟩ := bound ran
  have all := collected one two
  obtain ⟨⟨s,back⟩,e,ran⟩ := bound ran
  cases same e
  obtain ⟨s',order,ran⟩ := bound ran
  have follows : Follows (fun a b : ExportRequest => do
      let (o,_) ← kill_at.cut_merged.closure.Insts.CoreOpsFunctionFnMutPairShared0ExportRequestShared1ExportRequestOrdering.call_mut () (a,b)
      ok o) fun r => spelled r.name.bytes.val := by
    intro a b
    obtain ⟨o,run,less_,eq⟩ := name_order a.name b.name
    refine ⟨o,?_,less_,eq⟩
    simp [kill_at.cut_merged.closure.Insts.CoreOpsFunctionFnMutPairShared0ExportRequestShared1ExportRequestOrdering.call_mut,run]
  obtain ⟨perm,sorted⟩ := follows.sorted order
  obtain ⟨m0,e,ran⟩ := bound ran
  cases same e
  obtain ⟨it,e,ran⟩ := bound ran
  cases same e
  unfold kill_at.cut_merged_loop at ran
  have goal : Once n ∧ ∀ k, held n k = firstCut last s'.val k := by
    refine returns (fun s => ∃ pre, pre ++ left s.1 = s'.val ∧ Once s.2 ∧ ∀ k, held s.2 k = firstCut last pre k)
      (fun n => Once n ∧ ∀ k, held n k = firstCut last s'.val k) ?_ ⟨[],rfl,show Once (⟨[]⟩ : HashMap Name ExportRequest) from List.Pairwise.nil,fun _ => rfl⟩ ran
    rintro ⟨it,m⟩ r ⟨pre,parts,once,holds⟩ ran
    dsimp only at parts once holds ran
    unfold kill_at.cut_merged_loop.body at ran
    obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
    rcases next_ok took with ⟨rfl,nil⟩ | ⟨a,rfl,cons⟩
    · cases same ran
      rw [nil,List.append_nil] at parts
      exact parts ▸ ⟨once,holds⟩
    obtain ⟨v,one,ran⟩ := bound ran
    obtain ⟨t,two,ran⟩ := bound ran
    obtain ⟨b,three,ran⟩ := bound ran
    have cut_ := step_ok one two three
    have named : b.bytes.val = keeps last a.name.bytes.val := by rw [← less_name,← cut_]
    have parts : (pre ++ [a]) ++ left it' = s'.val := by rw [← parts,cons]; simp
    have look : MapLooks.look m b = held m b.bytes.val := by
      unfold MapLooks.look held
      congr 2
      funext e
      exact decide_eq_decide.mpr (by rw [same_name]; exact eq_comm)
    have more (k : List Std.U8) : firstCut last (pre ++ [a]) k = (firstCut last pre k).or (if b.bytes.val = k then some (less last a) else none) := by
      unfold firstCut
      rw [List.find?_append,named]
      by_cases eq : keeps last a.name.bytes.val = k
      · cases pre.find? _ <;> simp [eq]
      · cases pre.find? _ <;> simp [eq]
    have entered := MapLooks.entered bstr.bstring.BString.Insts.CoreCmpEq m b (same_as b)
    rw [look] at entered
    rcases entered with ⟨n,j,r,is,_,entry⟩ | ⟨is,entry⟩
    · rw [entry,bind_ok] at ran
      cases same ran
      refine ⟨pre ++ [a],parts,once,fun k => ?_⟩
      rw [more]
      change held m k = _
      rw [holds]
      by_cases eq : b.bytes.val = k
      · rw [← eq,← holds,is]
        rfl
      · rw [ite_eq_right eq,Option.or_none]
    · rw [entry,bind_ok] at ran
      simp only [bald_pe_export_merge.std.collections.hash.map.VacantEntry.key,name_clone,bind_ok,bind_tc_ok,
        std.collections.hash.map.VacantEntry.insert] at ran
      cases same ran
      refine ⟨pre ++ [a],parts,?_,fun k => ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun e there same_ => ?_,once⟩
        unfold held at is
        rw [Option.map_eq_none_iff,List.find?_eq_none] at is
        exact is e there (by simpa using same_.symm)
      · rw [more,cut_]
        change held ⟨(b,less last a) :: m.entries⟩ k = _
        by_cases eq : b.bytes.val = k
        · rw [← eq,← holds,is]
          simp [held]
        · rw [ite_eq_right eq,Option.or_none,← holds]
          simp [held,eq]
  exact ⟨goal.1,s'.val,perm.trans all,sorted,goal.2⟩

/-- A request with a cut name wishes for the cut name. -/
theorem wish_less {marks : ExportRequest → List String} (blind : ∀ r n, marks {r with «name» := n} = marks r) (last : Bool) {r : ExportRequest} (plain : ChosenGnu.other r = none) (d : Bool) :
    wish marks (less last r,d) = Wish.cut last (wish marks (r,d)) := by
  have same_ : listed (less last r) = keeps last (listed r) := by
    rw [ChosenGnu.named_plain (r := less last r) plain,ChosenGnu.named_plain plain,less_name]
  unfold wish Wish.cut
  dsimp only
  rw [same_,keeps_spelled,show marks (less last r) = marks r from blind r _]
  rfl

/-- **The map then has what the claim leaves of the wishes.** -/
theorem has_cut {m n : HashMap Name ExportRequest} {last : Bool} {W : List Wish} (has : Has m W) (plain : ∀ k r, held m k = some r → ChosenGnu.other r = none)
    (ran : kill_at.cut_merged m last = ok n) : Has n (cutNamed id (Wish.cut last) W) := by
  obtain ⟨once,l,perm,sorted,holds⟩ := cut_merged_ok ran
  have there (r : ExportRequest) : r ∈ l ↔ held m r.name.bytes.val = some r := by
    rw [perm.mem_iff,List.mem_map]
    constructor
    · rintro ⟨e,mem,rfl⟩
      have at_ := (held_iff has.once).mpr ⟨e,mem,rfl,rfl⟩
      rwa [← has.key _ _ at_,ChosenGnu.named_plain (plain _ _ at_)] at at_
    · intro at_
      obtain ⟨e,mem,_,is⟩ := (held_iff has.once).mp at_
      exact ⟨e,mem,is⟩
  have plain_ {r : ExportRequest} (h : r ∈ l) : ChosenGnu.other r = none := plain _ _ ((there r).mp h)
  let w (r : ExportRequest) := shown (wish (fun _ => []) (r,false))
  have called {r : ExportRequest} (h : r ∈ l) : (w r).name = spelled r.name.bytes.val := congrArg spelled (ChosenGnu.named_plain (plain_ h))
  have cut_ {r : ExportRequest} (h : r ∈ l) : w (less last r) = Wish.cut last (w r) := by
    change shown (wish _ (less last r,false)) = _
    rw [wish_less (fun _ _ => rfl) last (plain_ h)]
    rfl
  -- The wishes are those of the requests.
  have wishes (v : Wish) : v ∈ W.map shown ↔ ∃ r ∈ l, w r = v := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x,mx,rfl⟩
      obtain ⟨k,r,at_,is⟩ := has.all x mx
      refine ⟨r,(there r).mpr ?_,is⟩
      rwa [← has.key _ _ at_,ChosenGnu.named_plain (plain _ _ at_)] at at_
    · rintro ⟨r,mr,rfl⟩
      obtain ⟨x,mx,is⟩ := has.none_else _ r ((there r).mp mr)
      exact ⟨x,mx,is.symm⟩
  have unique {r r' : ExportRequest} (h : r ∈ l) (h' : r' ∈ l) (e : (w r).name = (w r').name) : r = r' := by
    rw [called h,called h'] at e
    have one := (there r).mp h
    rw [SpelledOrder.spelled_inj e,(there r').mp h'] at one
    exact (Option.some.inj one).symm
  have single : ∀ a ∈ W.map shown, ∀ b ∈ W.map shown, (id a).name = (id b).name → a = b := by
    intro a ma b mb e
    obtain ⟨r,mr,rfl⟩ := (wishes a).mp ma
    obtain ⟨r',mr',rfl⟩ := (wishes b).mp mb
    rw [unique mr mr' e]
  have left_ (v : Wish) : v ∈ (cutNamed id (Wish.cut last) W).map shown ↔ ∃ r ∈ l, v = w (less last r) ∧
      ∀ u ∈ l, keeps last u.name.bytes.val = keeps last r.name.bytes.val → spelled r.name.bytes.val ≤ spelled u.name.bytes.val := by
    rw [cutNamed_map (view' := id) (rename' := Wish.cut last) id shown (fun _ => rfl) (fun _ => rfl),cutNamed_mem id single]
    have names {u r : ExportRequest} (mu : u ∈ l) (mr : r ∈ l) : (id (Wish.cut last (w u))).name = (id (Wish.cut last (w r))).name ↔
        keeps last u.name.bytes.val = keeps last r.name.bytes.val := by
      change PeLink.Link.cut last (w u).name = PeLink.Link.cut last (w r).name ↔ _
      rw [called mu,called mr,← keeps_spelled,← keeps_spelled]
      exact ⟨SpelledOrder.spelled_inj,congrArg spelled⟩
    constructor
    · rintro ⟨x,mx,rfl,low⟩
      obtain ⟨r,mr,rfl⟩ := (wishes x).mp mx
      refine ⟨r,mr,(cut_ mr).symm,fun u mu e => ?_⟩
      have := low (w u) ((wishes _).mpr ⟨u,mu,rfl⟩) ((names mu mr).mpr e)
      rwa [id,id,called mr,called mu] at this
    · rintro ⟨r,mr,rfl,low⟩
      refine ⟨w r,(wishes _).mpr ⟨r,mr,rfl⟩,cut_ mr,fun x mx e => ?_⟩
      obtain ⟨u,mu,rfl⟩ := (wishes x).mp mx
      rw [id,id,called mr,called mu]
      exact low u mu ((names mu mr).mp e)
  -- The first request with a name is the least one.
  have least {k : List Std.U8} {r' : ExportRequest} (h : firstCut last l k = some r') : ∃ r ∈ l, r' = less last r ∧ keeps last r.name.bytes.val = k ∧
      ∀ u ∈ l, keeps last u.name.bytes.val = k → spelled r.name.bytes.val ≤ spelled u.name.bytes.val := by
    obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨is,before,after,parts,none_⟩ := List.find?_eq_some_iff_append.mp found
    refine ⟨r,List.mem_of_find?_eq_some found,rfl,by simpa using is,fun u mu e => ?_⟩
    rw [parts] at mu sorted
    rcases List.mem_append.mp mu with mu | mu
    · have := none_ u mu
      simp [e] at this
    · rcases List.mem_cons.mp mu with rfl | mu
      · exact le_refl _
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 u mu
  refine ⟨once,fun k r at_ => ?_,fun x mx => ?_,fun k r at_ => ?_⟩
  · rw [holds] at at_
    obtain ⟨r,mr,rfl,is,_⟩ := least at_
    rw [ChosenGnu.named_plain (r := less last r) (show ChosenGnu.other r = none from plain_ mr),less_name,is]
  · obtain ⟨r,mr,is,low⟩ := (left_ _).mp (List.mem_map_of_mem mx)
    cases found : firstCut last l (keeps last r.name.bytes.val) with
    | none =>
      unfold firstCut at found
      rw [Option.map_eq_none_iff,List.find?_eq_none] at found
      exact absurd (by simp) (found r mr)
    | some r' =>
      obtain ⟨u,mu,rfl,same_,low'⟩ := least found
      have : u = r := unique mu mr (by rw [called mu,called mr]; exact le_antisymm (low' r mr rfl) (low u mu same_))
      subst this
      exact ⟨_,_,(holds _).trans found,is.symm⟩
  · rw [holds] at at_
    obtain ⟨u,mu,rfl,is,low⟩ := least at_
    obtain ⟨x,mx,e⟩ := List.mem_map.mp ((left_ _).mpr ⟨u,mu,rfl,fun v mv e => low v mv (e.trans is)⟩)
    exact ⟨x,mx,e.symm⟩

/-! ## With LLD's rules -/

/-- **The requests of LLD after the cut are those that the claim merges.** -/
theorem windows_cut {requests out : alloc.vec.Vec ExportRequest} (ran : kill_at.cut_requests requests = ok out) (plain : ∀ r ∈ requests.val, ChosenGnu.other r = none) (n : Nat) :
    (∀ r ∈ out.val, ChosenGnu.other r = none) ∧ ChosenExports.wishes flags out.val n =
      (mergeWindows id ({· with directive := false}) (((told requests.val n).map (wish flags)).map (Wish.cut false))).chosen := by
  rw [cut_requests_ok ran]
  refine ⟨fun r mem => ?_,?_⟩
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    exact plain a ma
  unfold ChosenExports.wishes
  congr 2
  have told_ : told (requests.val.map (less false)) n = (told requests.val n).map fun a => (less false a.1,a.2) := by
    unfold told
    rw [← List.map_take,← List.map_drop]
    simp [Function.comp_def]
  rw [told_,List.map_map,List.map_map]
  refine List.map_congr_left fun a mem => ?_
  have inside : a.1 ∈ requests.val := by
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp h
      exact List.mem_of_mem_take mr
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp h
      exact List.mem_of_mem_drop mr
  exact wish_less (fun _ _ => rfl) false (plain a.1 inside) a.2

/-- What a loop over a map of definitions exports. -/
def taken (e : Name × ExportRequest) : Name × Name × Bool := (e.1,e.2.target,e.2.data)

private theorem joined_none (O : List Wish) : joined false [] O = O := by simp [joined]

/-- **Definitions that nobody named get the names of the claim** if LLD cuts them, in whatever order the map `n` has them. -/
theorem definitions_cut {ds : List (Name × Name × Bool)} {m n : HashMap Name ExportRequest} {s : std.collections.hash.set.HashSet Name}
    (single : ∀ a ∈ ds, ∀ b ∈ ds, a.1 = b.1 → a.2.1 = b.2.1) (ran : adds ds ⟨[]⟩ ⟨[]⟩ = ok (m,s)) (cuts : kill_at.cut_merged m false = ok n)
    {es : List (Name × ExportRequest)} (perm : es.Perm n.entries) :
    (∀ a ∈ es.map taken, ∀ b ∈ es.map taken, a.1 = b.1 → a.2.1 = b.2.1) ∧
      ∀ w, w ∈ ((es.map taken).map own).map unmarked ↔ w ∈ (cutNamed id (Wish.cut false) (ds.map own)).map unmarked := by
  have empty : Has (⟨[]⟩ : HashMap Name ExportRequest) [] := ⟨List.Pairwise.nil,by rintro k r ⟨⟩,by simp,by rintro k r ⟨⟩⟩
  have has := joined_ok (replace := false) empty ran single (by simp)
  rw [joined_none] at has
  have plain : ∀ k r, held m k = some r → ChosenGnu.other r = none := by
    intro k r at_
    rw [(adds_ok ran).2] at at_
    cases is : first ds k with
    | none => rw [is] at at_; cases at_
    | some x =>
      obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp is
      simp only [is,held,List.find?_nil,Option.map_none,ite_self,Option.none_or,Option.some.injEq] at at_
      rw [← at_]
      rfl
  have cut_ := has_cut has plain cuts
  have at_ {e : Name × ExportRequest} (h : e ∈ es) : held n e.1.bytes.val = some e.2 := (held_iff cut_.once).mpr ⟨e,perm.mem_iff.mp h,rfl,rfl⟩
  -- Such a wish says only a name and a symbol.
  have bare {w : Wish} (h : w ∈ cutNamed id (Wish.cut false) (ds.map own)) : w = {«name» := w.name, target := w.target} := by
    obtain ⟨v,mv,rfl⟩ := cutNamed_sub id h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mv
    rfl
  -- So does what the loop exports.
  have wishes_ {k : List Std.U8} {r : ExportRequest} {w : Wish} (h : held n k = some r) (mem : w ∈ cutNamed id (Wish.cut false) (ds.map own))
      (is : shown (wish (fun _ => []) (r,false)) = shown w) : unmarked w = {«name» := spelled k, target := spelled r.target.bytes.val} := by
    have one := congrArg Wish.name is
    have two := congrArg Wish.target is
    rw [show unmarked w = w by rw [bare mem]; rfl,bare mem,← show spelled (listed r) = w.name from one,← show spelled r.target.bytes.val = w.target from two,
      cut_.key k r h]
  refine ⟨fun a ma b mb same_ => ?_,fun w => ⟨fun mem => ?_,fun mem => ?_⟩⟩
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp ma
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mb
    have one := at_ me
    rw [show e.1 = f.1 from same_,at_ mf] at one
    exact congrArg ExportRequest.target (Option.some.inj one).symm
  · obtain ⟨_,mem₁,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,mem₂,rfl⟩ := List.mem_map.mp mem₁
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem₂
    obtain ⟨x,mx,is⟩ := cut_.none_else _ _ (at_ me)
    exact List.mem_map.mpr ⟨x,mx,wishes_ (at_ me) mx is⟩
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,r,h,is⟩ := cut_.all w mw
    obtain ⟨e,me,rfl,rfl⟩ := (held_iff cut_.once).mp h
    rw [wishes_ h mw is]
    exact List.mem_map_of_mem (f := unmarked) (List.mem_map_of_mem (f := own) (List.mem_map_of_mem (f := taken) (perm.mem_iff.mpr me)))

/-! ## With GNU ld's rules -/

/-- A name of GNU ld's list says all, before names are cut. -/
theorem gnu_single {requests : List ExportRequest} {n : Nat} {ds : List (Name × Name × Bool)} (single : ∀ a ∈ ds, ∀ b ∈ ds, a.1 = b.1 → a.2.1 = b.2.1) :
    ∀ a ∈ (joined false (ChosenGnu.wishes requests n) (ds.map own)).map unmarked, ∀ b ∈ (joined false (ChosenGnu.wishes requests n) (ds.map own)).map unmarked,
      a.name = b.name → a = b := by
  have alone := (GnuMerging.gnu_standing id (fun _ w => w) (fun a w h => h) ((told requests n).map (wish fun _ => []))).1
  have split_ {w : Wish} : w ∈ joined false (ChosenGnu.wishes requests n) (ds.map own) ↔ w ∈ ChosenGnu.wishes requests n ∨
      (∃ d ∈ ds, own d = w) ∧ ∀ v ∈ ChosenGnu.wishes requests n, v.name ≠ w.name := by
    simp [joined]
  intro a ma b mb same_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ma
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mb
  clear ma mb
  have same_ : a.name = b.name := same_
  rcases split_.mp ha with ma | ⟨⟨d,md,rfl⟩,no⟩ <;> rcases split_.mp hb with mb | ⟨⟨e,me,rfl⟩,no'⟩
  · have one := (standing_iff id alone (n := b.name)).mpr ⟨ma,same_⟩
    rw [(standing_iff id alone (n := b.name)).mpr ⟨mb,rfl⟩] at one
    rw [Option.some.inj one]
  · exact absurd same_ (no' a ma)
  · exact absurd same_.symm (no b mb)
  · have name_ : d.1 = e.1 := same_name.mpr (SpelledOrder.spelled_inj same_)
    unfold own
    rw [name_,single d md e me name_]

/-- **The rows of a DLL whose names GNU ld cuts.** Without definitions that nobody named, `ds` is empty. -/
theorem gnu_cut {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w w' m s m' s' c numbered entries}
    {ds : List (Name × Name × Bool)} (plain : ∀ r ∈ requests.val, ChosenGnu.other r = none) (merged : merge_gnu_requests requests n w = ok (.Ok m,w'))
    (none_ : s.keys = []) (ran : adds ds m s = ok (m',s')) (single : ∀ a ∈ ds, ∀ b ∈ ds, a.1 = b.1 → a.2.1 = b.2.1)
    (cuts : kill_at.cut_merged m' true = ok c) (counted : assign_ordinals c true = ok (.Ok numbered)) (table : table_entries numbered.deref = ok entries) :
    (∀ x ∈ cutNamed id (Wish.cut true) (joined false (ChosenGnu.wishes requests.val n.val) (ds.map own)),
        ∃ r ∈ entries.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
      ∀ r ∈ entries.val.map ChosenExports.row, ∃ x ∈ cutNamed id (Wish.cut true) (joined false (ChosenGnu.wishes requests.val n.val) (ds.map own)),
        r.Grants {x with directive := false} := by
  have before := gnu_has plain merged
  have has := joined_ok (replace := false) before ran single fun w _ => by simp [none_]
  have whole : ∀ k r, held m' k = some r → ChosenGnu.other r = none := by
    intro k r at_
    have old {r : ExportRequest} (h : held m k = some r) : ChosenGnu.other r = none := by
      obtain ⟨e,me,_,rfl⟩ := (held_iff before.once).mp h
      exact (ChosenGnu.gnu_merged plain merged).2.2.2.2 e me
    rw [(adds_ok ran).2] at at_
    cases is : first ds k with
    | none => rw [is] at at_; exact old at_
    | some x =>
      obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp is
      simp only [is,none_,List.not_mem_nil,false_and,exists_false,ite_false] at at_
      cases h : held m k with
      | none =>
        rw [h] at at_
        cases at_
        rfl
      | some y =>
        rw [h] at at_
        cases at_
        exact old h
  exact rows_ok (has_cut has whole cuts) counted table

#print axioms cut_ok
#print axioms cut_requests_ok
#print axioms cut_merged_ok
#print axioms has_cut
#print axioms windows_cut
#print axioms definitions_cut
#print axioms gnu_single
#print axioms gnu_cut
end ChosenKillAt
