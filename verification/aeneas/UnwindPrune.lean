import UnwindSpans
import UnwindFields
import ParFold

/-! Bald leaves records out of an input's `__eh_frame`: each function's record keeps its CIE, and refers to it at its new place. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open LeFields (word)
open PartialLoop (bound returns)
open UnwindFinish (step_eq)
open UnwindSpans
namespace UnwindPrune

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- In a sorted list, those below `s` come first. -/
theorem below (s : Nat) : ∀ l : List Span, (l.Pairwise fun a b => a.start.val < b.start.val) → ∃ n, n ≤ l.length ∧ ∀ i (h : i < l.length), i < n ↔ l[i].start.val < s
  | [], _ => ⟨0,Nat.le_refl _,fun i h => by simp at h⟩
  | a :: l, order => by
    obtain ⟨first,order⟩ := List.pairwise_cons.mp order
    by_cases lt : a.start.val < s
    · obtain ⟨n,le,is⟩ := below s l order
      refine ⟨n+1,by simpa using le,fun i h => ?_⟩
      cases i with
      | zero => simpa using lt
      | succ i => simpa using is i (by simpa using h)
    · refine ⟨0,Nat.zero_le _,fun i h => ⟨fun h => absurd h (Nat.not_lt_zero _),fun small => ?_⟩⟩
      cases i with
      | zero => exact absurd small lt
      | succ i => have := first _ (List.getElem_mem (by simpa using h : i < l.length)); simp only [List.getElem_cons_succ] at small; omega

/-- **The search finds the record that starts at `s`**, if there is one. -/
theorem starts_at_is {v : Slice Span} (order : v.val.Pairwise fun a b => a.start.val < b.start.val) (s : Std.Usize) : ∃ o, prune.starts_at v s = ok o ∧ match o with
    | some j => ∃ x, v.val[j.val]? = some x ∧ x.start = s
    | none => ∀ x ∈ v.val, x.start ≠ s := by
  have cap := v.property
  obtain ⟨n,le,is⟩ := below s.val v.val order
  let cmp := core.slice.Slice.binary_search_by_key.compare prune.starts_at.closure.Insts.CoreOpsFunctionFnMutTupleShared1SpanUsize core.cmp.OrdUsize s
  have step (b : Span) : cmp.call_mut () b = ok (compare b.start.val s.val,()) := by
    simp [cmp,prune.starts_at.closure.Insts.CoreOpsFunctionFnMutTupleShared1SpanUsize.call_mut,core.cmp.OrdUsize]
  let m := if h : ∃ h : n < v.val.length, v.val[n].start = s then n+1 else n
  have high : n ≤ m ∧ m ≤ v.val.length := by
    simp only [m]; split
    · next h => obtain ⟨h,_⟩ := h; omega
    · omega
  have ordered : core.slice.Slice.binary_search_by.ordered cmp v () n m := by
    intro i h
    rw [step]
    by_cases c : i < n
    · rw [Nat.compare_eq_lt.mpr ((is i h).mp c),ite_eq_left c]
    · rw [ite_eq_right c]
      have ge := mt (is i h).mpr c
      by_cases d : i < m
      · have d' := d
        simp only [m] at d
        split at d
        · next e =>
          obtain ⟨_,e⟩ := e
          obtain rfl : i = n := by omega
          rw [Nat.compare_eq_eq.mpr (by rw [e]),ite_eq_left d']
        · exact absurd d c
      · rw [ite_eq_right d,Nat.compare_eq_gt.mpr ?_]
        rcases Nat.lt_or_ge n i with lt | ge'
        · have := List.pairwise_iff_getElem.mp order n i (by omega) h lt
          have := mt (is n (by omega)).mpr (Nat.lt_irrefl _)
          omega
        · obtain rfl : i = n := by omega
          have : ¬ v.val[i].start = s := fun e => by
            apply d; simp only [m]; rw [dite_eq_left ⟨h,e⟩]; omega
          have : v.val[i].start.val ≠ s.val := fun e => this (UScalar.eq_of_val_eq e)
          omega
  have found := core.slice.Slice.binary_search_by.eq cmp v () n m high.1 high.2 ordered
  have found : core.slice.Slice.binary_search_by_key prune.starts_at.closure.Insts.CoreOpsFunctionFnMutTupleShared1SpanUsize core.cmp.OrdUsize v s () = _ := found
  unfold prune.starts_at
  rw [found]
  by_cases h : ∃ h : n < v.val.length, v.val[n].start = s
  · have ms : m = n+1 := by simp only [m]; rw [dite_eq_left h]
    obtain ⟨lt,e⟩ := h
    simp only [core.slice.Slice.binary_search_by.answer,ms,Nat.lt_succ_self,ite_true,step_eq,bind_ok,core.result.Result.ok,Nat.add_sub_cancel]
    exact ⟨_,rfl,v.val[n],by simp,e⟩
  · have ms : m = n := by simp only [m]; rw [dite_eq_right h]
    simp only [core.slice.Slice.binary_search_by.answer,ms,Nat.lt_irrefl,ite_false,step_eq,bind_ok,core.result.Result.ok]
    refine ⟨_,rfl,?_⟩
    intro x mx e
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mx
    have low := mt (is i hi).mp (by rw [e]; exact Nat.lt_irrefl _)
    rcases Nat.lt_or_ge n i with lt | ge'
    · have a := List.pairwise_iff_getElem.mp order n i (by omega) hi lt
      have b := mt (is n (by omega)).mpr (Nat.lt_irrefl _)
      rw [e] at a; omega
    · obtain rfl : i = n := by omega
      exact h ⟨hi,e⟩

theorem starts_at_run {v : Slice Span} (order : v.val.Pairwise fun a b => a.start.val < b.start.val) {s : Std.Usize} {o} (run : prune.starts_at v s = ok o) : match o with
    | some j => ∃ x, v.val[j.val]? = some x ∧ x.start = s
    | none => ∀ x ∈ v.val, x.start ≠ s := by
  obtain ⟨o',ran,is⟩ := starts_at_is order s
  rw [run] at ran
  cases ParFold.same ran
  cases o <;> exact is

/-- **The CIE of a function's record** is the one that its second word leads back to. -/
theorem cie_of_run {d : Slice Std.U8} {v : Slice Span} (order : v.val.Pairwise fun a b => a.start.val < b.start.val) {x : Span} (fits : x.start.val+8 ≤ d.val.length) {j : Std.Usize}
    (run : prune.cie_of d v x = ok (some j)) : ∃ y, v.val[j.val]? = some y ∧ y.is_cie = true ∧ y.start.val+word d.val (x.start.val+4) = x.start.val+4 := by
  have cap := d.property
  unfold prune.cie_of at run
  obtain ⟨p,plus,wrap,ps⟩ := Straight.plusSize x.start 4#usize (by change _+4 ≤ _; omega)
  have ps : p.val = x.start.val+4 := ps
  obtain ⟨p',add,run⟩ := bound run
  obtain rfl : p' = p := by first | exact ParFold.same (add.symm.trans plus) | exact ParFold.same (add.symm.trans (by simp only [lift,wrap]))
  obtain ⟨o,read,is⟩ := UnwindPad.read_run d p'
  rw [read] at run
  cases o with
  | none => exact absurd is (by omega)
  | some w =>
  obtain ⟨_,ws⟩ := is
  simp only [step_eq,bind_ok,core.option.Try.branch,lift] at run
  have sub := Usize.checked_sub_bv_spec p' (UScalar.cast .Usize w)
  cases e : Usize.checked_sub p' (UScalar.cast .Usize w) with
  | none => rw [e] at run; simp [core.option.FromResidual.from_residual] at run
  | some z =>
  rw [e] at run sub
  obtain ⟨_,zs,_⟩ := sub
  have cast := UnwindFields.wide w
  have whole : z.val+word d.val (x.start.val+4) = x.start.val+4 := by
    have := cast.trans ws
    rw [← ps]; omega
  simp only [step_eq,bind_ok] at run
  obtain ⟨o,search,run⟩ := bound run
  cases o with
  | none => simp [core.option.FromResidual.from_residual] at run
  | some k =>
  obtain ⟨y,hy,ys⟩ := starts_at_run order search
  simp only [step_eq,bind_ok] at run
  obtain ⟨y',at_,run⟩ := bound run
  have := UnwindFields.at_slice at_
  rw [hy] at this; cases this
  unfold core.bool.Bool.then_some at run
  cases c : y.is_cie with
  | false => rw [c] at run; simp at run
  | true =>
    rw [c] at run
    simp at run
    subst run
    exact ⟨y,hy,c,by rw [ys]; exact whole⟩


abbrev Starts (v : List Span) : Prop := v.Pairwise fun a b => a.start.val < b.start.val

/-- What `keep_cies` makes of the flags. -/
structure Keeps (d : Slice Std.U8) (v : Slice Span) (old new : List Bool) (n : Nat) : Prop where
  length : new.length = old.length
  more : ∀ k : Nat, old[k]? = some true → new[k]? = some true
  same : ∀ (k : Nat) x, v.val[k]? = some x → x.is_cie = false → new[k]? = old[k]?
  /-- Each kept function has its CIE. -/
  cies : ∀ (k : Nat) x, k < n → v.val[k]? = some x → x.is_cie = false → new[k]? = some true → ∃ j, prune.cie_of d v x = ok (some j) ∧ new[j.val]? = some true

theorem set_flag {s s' : Slice Bool} {i : Std.Usize} {b : Bool} (h : Slice.update s i b = ok s') : s'.val = s.val.set i.val b ∧ i.val < s.val.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · next x e =>
    have := ParFold.same h
    subst this
    refine ⟨by simp,?_⟩
    exact (List.getElem?_eq_some_iff.mp e).1

theorem keep_cies_run {d : Slice Std.U8} {v : Slice Span} (order : Starts v.val) (fits : ∀ x ∈ v.val, x.start.val+8 ≤ d.val.length) {keep new : Slice Bool}
    (run : prune.keep_cies d v keep = ok (true,new)) : Keeps d v keep.val new.val v.val.length := by
  unfold prune.keep_cies prune.keep_cies_loop at run
  refine returns (body := fun x : core.ops.range.Range Std.Usize × Slice Bool => prune.keep_cies_loop.body d v x.1 x.2)
    (fun x => x.1.end = Slice.len v ∧ x.1.start.val ≤ v.val.length ∧ Keeps d v keep.val x.2.val x.1.start.val)
    (fun y => y.1 = true → Keeps d v keep.val y.2.val v.val.length) ?_ (x := (⟨0#usize,Slice.len v⟩,keep)) ⟨rfl,Nat.zero_le _,rfl,fun _ h => h,fun _ _ _ _ => rfl,fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ run rfl
  rintro ⟨⟨a,b⟩,s⟩ r ⟨ends,le,inv⟩ run
  simp only at ends le inv run
  subst ends
  unfold prune.keep_cies_loop.body at run
  by_cases lt : a.val < (Slice.len v).val
  · obtain ⟨n,ns,step⟩ := LoopRounds.number a _ lt
    rw [step] at run
    simp only [step_eq,bind_ok,uncurry] at run
    obtain ⟨x,at_,run⟩ := bound run
    have hx := UnwindFields.at_slice at_
    have lt : a.val < v.val.length := lt
    -- A record that adds nothing.
    have plain_ : (x.is_cie = false → s.val[a.val]? ≠ some true) → Keeps d v keep.val s.val n.val := fun none_ => by
      refine ⟨inv.length,inv.more,inv.same,fun k y hk hy fde kept => ?_⟩
      rcases Nat.lt_or_ge k a.val with low | ge
      · exact inv.cies k y low hy fde kept
      · obtain rfl : k = a.val := by omega
        rw [hx] at hy; cases hy
        exact absurd kept (none_ fde)
    cases c : x.is_cie with
    | true =>
      rw [c] at run
      simp only [ite_true] at run
      cases ParFold.same run
      exact ⟨rfl,by simp only; omega,plain_ fun h => by rw [c] at h; cases h⟩
    | false =>
      rw [c] at run
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨f,flag,run⟩ := bound run
      have hf := UnwindFields.at_slice flag
      cases f with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        cases ParFold.same run
        exact ⟨rfl,by simp only; omega,plain_ fun _ => by rw [hf]; simp⟩
      | true =>
        simp only [ite_true] at run
        obtain ⟨o,cie,run⟩ := bound run
        cases o with
        | none => cases ParFold.same run; exact fun h => by cases h
        | some j =>
          simp only at run
          obtain ⟨s',set_,run⟩ := bound run
          cases ParFold.same run
          obtain ⟨is,inside⟩ := set_flag set_
          obtain ⟨y,hy,isc,-⟩ := cie_of_run order (fits x (List.mem_of_getElem? hx)) cie
          have grows : ∀ k : Nat, s.val[k]? = some true → s'.val[k]? = some true := fun k h => by
            rw [is,List.getElem?_set]; split
            · next e => subst e; simp [inside]
            · exact h
          have there : s'.val[j.val]? = some true := by rw [is,List.getElem?_set,ite_eq_left rfl,ite_eq_left inside]
          have other : ∀ (k : Nat) (z : Span), v.val[k]? = some z → z.is_cie = false → s'.val[k]? = s.val[k]? := fun k z hz fde => by
            rw [is,List.getElem?_set,ite_eq_right]
            rintro rfl
            rw [hy] at hz; cases hz
            rw [isc] at fde; cases fde
          refine ⟨rfl,by simp only; omega,by rw [is,List.length_set]; exact inv.length,fun k h => grows k (inv.more k h),fun k z hz fde => (other k z hz fde).trans (inv.same k z hz fde),fun k z hk hz fde kept => ?_⟩
          rw [other k z hz fde] at kept
          rcases Nat.lt_or_ge k a.val with low | ge
          · obtain ⟨i,c,ki⟩ := inv.cies k z low hz fde kept
            exact ⟨i,c,grows _ ki⟩
          · obtain rfl : k = a.val := by simp only at hk; omega
            rw [hx] at hz; cases hz
            exact ⟨j,cie,there⟩
  · rw [LoopRounds.noNumber a _ lt] at run
    simp only [step_eq,bind_ok,uncurry] at run
    cases ParFold.same run
    have : a.val = v.val.length := by have lt : ¬ a.val < v.val.length := lt; omega
    exact fun _ => this ▸ inv

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {e : α} (h : alloc.vec.Vec.push v e = ok w) : w.val = v.val ++ [e] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h
    rw [← h,alloc.vec.Vec.from_val,List.concat_eq_append]
  · simp at h

/-- The bytes of a record. -/
def part (d : List Std.U8) (r : Plain) : List Std.U8 := (d.drop r.1).take (r.2.1-r.1)

/-- The bytes of the records that `keep` has, one after another. -/
def packed (d : List Std.U8) : List Plain → List Bool → List Std.U8
  | r :: rs, b :: bs => (if b then part d r else []) ++ packed d rs bs
  | _, _ => []

theorem packed_append (d : List Std.U8) : ∀ (rs : List Plain) (bs : List Bool) (qs : List Plain) (cs : List Bool), rs.length = bs.length →
    packed d (rs++qs) (bs++cs) = packed d rs bs ++ packed d qs cs
  | [], [], _, _, _ => by simp [packed]
  | r :: rs, b :: bs, qs, cs, h => by simp only [List.cons_append,packed]; rw [packed_append d rs bs qs cs (by simpa using h),List.append_assoc]

theorem packed_next (d : List Std.U8) {rs : List Plain} {bs : List Bool} (len : rs.length = bs.length) {n : Nat} {r : Plain} {b : Bool} (hr : rs[n]? = some r) (hb : bs[n]? = some b) :
    packed d (rs.take (n+1)) (bs.take (n+1)) = packed d (rs.take n) (bs.take n) ++ if b then part d r else [] := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨lt',rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rw [List.take_succ_eq_append_getElem lt,List.take_succ_eq_append_getElem lt',packed_append _ _ _ _ _ (by simp; omega)]
  simp [packed]

/-- **`pack` puts the kept records one after another.** -/
theorem pack_run {d : Slice Std.U8} {v : Slice Span} {keep : Slice Bool} (len : keep.val.length = v.val.length) {out : alloc.vec.Vec Std.U8} {moved : alloc.vec.Vec Std.Usize}
    (run : prune.pack d v keep = ok (out,moved)) : out.val = packed d.val (v.val.map plain) keep.val ∧ moved.val.length = v.val.length ∧
      ∀ (k : Nat) m, moved.val[k]? = some m → m.val = (packed d.val ((v.val.map plain).take k) (keep.val.take k)).length := by
  unfold prune.pack prune.pack_loop at run
  refine returns (body := fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.Usize => prune.pack_loop.body d v keep x.1 x.2.1 x.2.2)
    (fun x => x.1.end = Slice.len v ∧ x.1.start.val ≤ v.val.length ∧ x.2.1.val = packed d.val ((v.val.map plain).take x.1.start.val) (keep.val.take x.1.start.val) ∧ x.2.2.val.length = x.1.start.val ∧
      ∀ (k : Nat) m, x.2.2.val[k]? = some m → m.val = (packed d.val ((v.val.map plain).take k) (keep.val.take k)).length)
    (fun y => y.1.val = packed d.val (v.val.map plain) keep.val ∧ y.2.val.length = v.val.length ∧
      ∀ (k : Nat) m, y.2.val[k]? = some m → m.val = (packed d.val ((v.val.map plain).take k) (keep.val.take k)).length) ?_ (x := (⟨0#usize,Slice.len v⟩,_,_))
    ⟨rfl,Nat.zero_le _,by simp [alloc.vec.Vec.with_capacity,packed],by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity]⟩ run
  rintro ⟨⟨a,b⟩,o,w⟩ r ⟨ends,le,bytes_,count,places⟩ run
  simp only at ends le bytes_ count places run
  subst ends
  unfold prune.pack_loop.body at run
  by_cases lt : a.val < (Slice.len v).val
  · obtain ⟨n,ns,step⟩ := LoopRounds.number a _ lt
    have lt : a.val < v.val.length := lt
    rw [step] at run
    simp only [step_eq,bind_ok,uncurry] at run
    obtain ⟨w',push,run⟩ := bound run
    have ws := pushed push
    obtain ⟨f,flag,run⟩ := bound run
    have hf := UnwindFields.at_slice flag
    have hx : v.val[a.val]? = some v.val[a.val] := List.getElem?_eq_getElem lt
    have next_ := packed_next d.val (rs := v.val.map plain) (bs := keep.val) (by simp [len]) (n := a.val) (r := plain v.val[a.val]) (by simp [hx]) hf
    have places' : ∀ (k : Nat) m, w'.val[k]? = some m → m.val = (packed d.val ((v.val.map plain).take k) (keep.val.take k)).length := fun k m h => by
      rw [ws,List.getElem?_append] at h
      split at h
      · exact places k m h
      · next ge =>
        have : k = a.val := by
          have := (List.getElem?_eq_some_iff.mp h).1
          simp at this; omega
        subst this
        rw [count,Nat.sub_self] at h
        cases h
        rw [← bytes_]; rfl
    cases f with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run next_
      cases ParFold.same run
      exact ⟨rfl,by simp only; omega,by simp only; rw [ns,next_,bytes_]; simp,by simp only; rw [ws]; simp; omega,places'⟩
    | true =>
      simp only [ite_true] at run next_
      obtain ⟨x,at_,run⟩ := bound run
      have := UnwindFields.at_slice at_
      rw [hx] at this; cases this
      obtain ⟨p,cut,run⟩ := bound run
      obtain ⟨o',extend,run⟩ := bound run
      cases ParFold.same run
      have ps : p.val = part d.val (plain v.val[a.val]) := by
        simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at cut
        split at cut
        · have := ParFold.same cut
          rw [← this]
          simp [List.slice,part,plain]
        · simp at cut
      have os : o'.val = o.val ++ p.val := by
        have room : o.val.length+p.val.length ≤ Std.Usize.max := by
          unfold alloc.vec.Vec.extend_from_slice at extend
          split at extend
          · next h => simpa using h
          · simp at extend
        obtain ⟨_,run',is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 o p (by simp) room)
        rw [extend] at run'
        cases ParFold.same run'
        exact is
      exact ⟨rfl,by simp only; omega,by simp only; rw [ns,next_,os,bytes_,ps],by simp only; rw [ws]; simp; omega,places'⟩
  · rw [LoopRounds.noNumber a _ lt] at run
    simp only [step_eq,bind_ok,uncurry] at run
    cases ParFold.same run
    have : a.val = v.val.length := by have lt : ¬ a.val < v.val.length := lt; omega
    refine ⟨?_,by simp only; omega,places⟩
    simp only
    rw [bytes_,this,List.take_of_length_le (by simp),List.take_of_length_le (by omega)]


/-- **`repoint` writes each kept function's distance to its CIE**, and nothing else. `slots` says where the records are. -/
structure Repoints (d : Slice Std.U8) (v : Slice Span) (keep : List Bool) (moved : List Std.Usize) (old new : List Std.U8) (n : Nat) : Prop where
  length : new.length = old.length
  back : ∀ (k : Nat) x m, k < n → v.val[k]? = some x → x.is_cie = false → keep[k]? = some true → moved[k]? = some m →
    ∀ j, prune.cie_of d v x = ok (some j) → ∀ c, moved[j.val]? = some c → word new (m.val+4)+c.val = m.val+4
  other : ∀ i : Nat, (∀ (k : Nat) x m, k < n → v.val[k]? = some x → x.is_cie = false → keep[k]? = some true → moved[k]? = some m → i < m.val+4 ∨ m.val+8 ≤ i) → new[i]? = old[i]?

theorem repoint_run {d : Slice Std.U8} {v : Slice Span} {keep : Slice Bool} {moved : Slice Std.Usize} {out new : Slice Std.U8} (small : out.val.length < 2^32)
    (rooms : ∀ (k : Nat) x m, v.val[k]? = some x → keep.val[k]? = some true → moved.val[k]? = some m → m.val+8 ≤ out.val.length)
    (apart : ∀ (k i : Nat) x y m c, k < i → v.val[k]? = some x → v.val[i]? = some y → keep.val[k]? = some true → keep.val[i]? = some true →
      moved.val[k]? = some m → moved.val[i]? = some c → m.val+8 ≤ c.val)
    (before : ∀ (k : Nat) x m j c, v.val[k]? = some x → x.is_cie = false → keep.val[k]? = some true → moved.val[k]? = some m → prune.cie_of d v x = ok (some j) → moved.val[j.val]? = some c → c.val ≤ m.val)
    (run : prune.repoint d v keep moved out = ok new) : Repoints d v keep.val moved.val out.val new.val v.val.length := by
  have cap := out.property
  unfold prune.repoint prune.repoint_loop at run
  refine returns (body := fun x : core.ops.range.Range Std.Usize × Slice Std.U8 => prune.repoint_loop.body d v keep moved x.1 x.2)
    (fun x => x.1.end = Slice.len v ∧ x.1.start.val ≤ v.val.length ∧ Repoints d v keep.val moved.val out.val x.2.val x.1.start.val)
    (fun y => Repoints d v keep.val moved.val out.val y.val v.val.length) ?_ (x := (⟨0#usize,Slice.len v⟩,out))
    ⟨rfl,Nat.zero_le _,rfl,fun _ _ _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩ run
  rintro ⟨⟨a,b⟩,s⟩ r ⟨ends,le,inv⟩ run
  simp only at ends le inv run
  subst ends
  unfold prune.repoint_loop.body at run
  by_cases lt : a.val < (Slice.len v).val
  · obtain ⟨n,ns,step⟩ := LoopRounds.number a _ lt
    rw [step] at run
    simp only [step_eq,bind_ok,uncurry] at run
    obtain ⟨x,at_,run⟩ := bound run
    have hx := UnwindFields.at_slice at_
    have lt : a.val < v.val.length := lt
    have plain_ : (∀ j, x.is_cie = false → keep.val[a.val]? = some true → prune.cie_of d v x ≠ ok (some j)) → Repoints d v keep.val moved.val out.val s.val n.val := fun none_ => by
      refine ⟨inv.length,fun k y m hk hy fde kept hm j cie => ?_,fun i free => inv.other i fun k y m hk => free k y m (by omega)⟩
      rcases Nat.lt_or_ge k a.val with low | ge
      · exact inv.back k y m low hy fde kept hm j cie
      · obtain rfl : k = a.val := by omega
        rw [hx] at hy; cases hy
        exact absurd cie (none_ j fde kept)
    cases c : x.is_cie with
    | true =>
      rw [c] at run
      simp only [ite_true] at run
      cases ParFold.same run
      exact ⟨rfl,by simp only; omega,plain_ fun _ h => by rw [c] at h; cases h⟩
    | false =>
    rw [c] at run
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨f,flag,run⟩ := bound run
    have hf := UnwindFields.at_slice flag
    cases f with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      cases ParFold.same run
      exact ⟨rfl,by simp only; omega,plain_ fun _ _ h => by rw [hf] at h; cases h⟩
    | true =>
    simp only [ite_true] at run
    obtain ⟨o,cie,run⟩ := bound run
    cases o with
    | none =>
      cases ParFold.same run
      exact ⟨rfl,by simp only; omega,plain_ fun _ _ _ h => by rw [cie] at h; simp at h⟩
    | some j =>
    simp only at run
    obtain ⟨m,at_m,run⟩ := bound run
    have hm := UnwindFields.at_slice at_m
    have room := rooms _ x m hx hf hm
    have len := inv.length
    obtain ⟨p,plus,wrap,ps⟩ := Straight.plusSize m 4#usize (by change _+4 ≤ _; omega)
    have ps : p.val = m.val+4 := ps
    obtain ⟨p',add,run⟩ := bound run
    obtain rfl : p' = p := by first | exact ParFold.same (add.symm.trans plus) | exact ParFold.same (add.symm.trans (by simp only [lift,wrap]))
    obtain ⟨q,add2,run⟩ := bound run
    obtain ⟨⟨hole,back⟩,cut,run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨c',at_c,run⟩ := bound run
    have hc := UnwindFields.at_slice at_c
    have ahead := before _ x m j c' hx c hf hm cie hc
    obtain ⟨z,sub,wsub,zs⟩ := Straight.minusSize p' c' (by omega)
    obtain ⟨z',less,run⟩ := bound run
    obtain rfl : z' = z := by first | exact ParFold.same (less.symm.trans sub) | exact ParFold.same (less.symm.trans (by simp only [lift,wsub]))
    simp only [lift,step_eq,bind_ok] at run
    obtain ⟨s2,copy,run⟩ := bound run
    cases ParFold.same run
    obtain ⟨n4,a4,back4,r4,plus4,wplus4,cut4,copy4,isr,value⟩ := LeFields.put s p' (UScalar.cast .U32 z') (by omega)
    obtain rfl : q = n4 := by first | exact ParFold.same (add2.symm.trans plus4) | exact ParFold.same (add2.symm.trans (by simp only [lift,wplus4]))
    rw [cut] at cut4
    cases ParFold.same cut4
    have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 hole (LeFields.bytes (UScalar.cast .U32 z')) = ok s2 := copy
    rw [copy4] at copy
    cases ParFold.same copy
    rw [isr]
    have number : (UScalar.cast .U32 z' : Std.U32).val = z'.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)
    have others : ∀ i : Nat, i < p'.val ∨ p'.val+4 ≤ i → r4.val[i]? = s.val[i]? := fun i h => by rw [value]; exact LeFields.set_other _ _ _ _ (by omega) h
    refine ⟨rfl,by simp only; omega,by simp only; rw [value,LeFields.set_length]; exact len,fun k y l hk hy fde kept hl i cie' e he => ?_,fun i free => ?_⟩
    · simp only at hk ⊢
      rcases Nat.lt_or_ge k a.val with low | ge
      · have away := apart k a.val y x l m low hy hx kept hf hl hm
        rw [word_congr (r := s.val) fun i _ _ => others i (.inl (by omega))]
        exact inv.back k y l low hy fde kept hl i cie' e he
      · obtain rfl : k = a.val := by omega
        rw [hx] at hy; cases hy
        rw [hm] at hl; cases hl
        rw [cie] at cie'; cases Option.some.inj (ParFold.same cie')
        rw [hc] at he; cases he
        rw [value,← ps,LeFields.word_self _ _ _ (by omega),number]; omega
    · simp only at free ⊢
      rw [others i (by have := free a.val x m (by omega) hx c hf hm; omega)]
      exact inv.other i fun k y l hk => free k y l (by omega)
  · rw [LoopRounds.noNumber a _ lt] at run
    simp only [step_eq,bind_ok,uncurry] at run
    cases ParFold.same run
    have : a.val = v.val.length := by have lt : ¬ a.val < v.val.length := lt; omega
    exact this ▸ inv


/-- **`grow` fills the section with zeros**, which are then in its last record. -/
structure Grown (old new : List Std.U8) (last align pad : Nat) : Prop where
  length : new.length = old.length+pad
  few : pad < align
  whole : new.length%align = 0
  word : word new last = LeFields.word old last+pad
  other : ∀ i : Nat, i < old.length → i < last ∨ last+4 ≤ i → new[i]? = old[i]?
  zeros : ∀ i : Nat, old.length ≤ i → i < new.length → new[i]? = some 0#u8

theorem grow_run {out new : alloc.vec.Vec Std.U8} {last align : Std.Usize} (room : last.val+4 ≤ out.val.length) (small : word out.val last.val+align.val < 2^32) (wide : out.val.length+align.val ≤ Std.Usize.max)
    (run : prune.grow out last align = ok new) : ∃ pad, Grown out.val new.val last.val align.val pad := by
  have cap := out.property
  unfold prune.grow at run
  obtain ⟨a,rem,run⟩ := bound run
  have some_ : align.val ≠ 0 := fun h => by
    have : align = 0#usize := UScalar.eq_of_val_eq h
    subst this
    simp [HMod.hMod,UScalar.rem] at rem
  obtain ⟨a',rem',as_⟩ := Straight.result (UScalar.rem_spec (alloc.vec.Vec.len out) some_)
  obtain rfl := ParFold.same (rem'.symm.trans rem)
  have as_ : a'.val = out.val.length%align.val := as_
  have low := Nat.mod_lt out.val.length (Nat.pos_of_ne_zero some_)
  obtain ⟨b,sub,wsub,bs⟩ := Straight.minusSize align a' (by omega)
  obtain ⟨b',less,run⟩ := bound run
  obtain rfl : b' = b := by first | exact ParFold.same (less.symm.trans sub) | exact ParFold.same (less.symm.trans (by simp only [lift,wsub]))
  obtain ⟨p,rem2,run⟩ := bound run
  obtain ⟨p',rem2',ps⟩ := Straight.result (UScalar.rem_spec b' some_)
  obtain rfl := ParFold.same (rem2'.symm.trans rem2)
  have ps : p'.val = b'.val%align.val := ps
  have few : p'.val < align.val := by rw [ps]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero some_)
  have whole : (out.val.length+p'.val)%align.val = 0 := by
    rw [ps,Nat.add_mod,Nat.mod_mod,← Nat.add_mod,bs,as_]
    have := Nat.div_add_mod out.val.length align.val
    rw [show out.val.length+(align.val-out.val.length%align.val) = align.val*(out.val.length/align.val)+align.val by omega,← Nat.mul_succ]
    exact Nat.mul_mod_right _ _
  by_cases zero : p' = 0#usize
  · subst zero
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at run
    cases ParFold.same run
    exact ⟨0,rfl,by simpa using few,by simpa using whole,rfl,fun _ _ _ => rfl,fun i a b => absurd b (by omega)⟩
  have test : (p' != 0#usize) = true := by simpa using zero
  rw [test] at run
  simp only [ite_true] at run
  have view : (alloc.vec.Vec.deref out).val = out.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨o,read,is⟩ := UnwindPad.read_run (alloc.vec.Vec.deref out) last
  rw [view] at is
  rw [read] at run
  simp only [step_eq,bind_ok] at run
  cases o with
  | none => exact absurd room is
  | some w =>
  obtain ⟨_,ws⟩ := is
  simp only at run
  obtain ⟨q,add,run⟩ := bound run
  obtain ⟨⟨hole,back⟩,cut,run⟩ := bound run
  simp only [uncurry,lift,step_eq,bind_ok] at run
  have number : (UScalar.cast .U32 p' : Std.U32).val = p'.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)
  obtain ⟨n,sum,wsum,ns⟩ := Straight.plus32 w (UScalar.cast .U32 p') (by rw [number,ws]; scalar_tac)
  have ns : n.val = w.val+(UScalar.cast .U32 p' : Std.U32).val := ns
  first
    | rw [sum] at run; simp only [step_eq,bind_ok] at run
    | rw [wsum] at run
  obtain ⟨s2,copy,run⟩ := bound run
  obtain ⟨n4,a4,back4,r4,plus4,wplus4,cut4,copy4,isr,value⟩ := LeFields.put (alloc.vec.Vec.deref out) last n (by rw [view]; exact room)
  obtain rfl : q = n4 := by first | exact ParFold.same (add.symm.trans plus4) | exact ParFold.same (add.symm.trans (by simp only [lift,wplus4]))
  obtain ⟨rfl,backs⟩ : hole = a4 ∧ ∀ o, (back o).val = (back4 o).val := by
    have same : alloc.vec.Vec.deref out = out.slice := by
      apply Slice.eq_iff _ _ |>.mpr; rw [view]; rfl
    rw [same] at cut4
    unfold alloc.vec.Vec.index_mut at cut
    unfold core.slice.index.Slice.index_mut at cut4
    rw [cut4] at cut
    simp only [step_eq,bind_ok] at cut
    have := ParFold.same cut
    cases this
    exact ⟨rfl,fun _ => rfl⟩
  have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 hole (LeFields.bytes n) = ok s2 := by first | exact copy | (rw [← wsum] ; exact copy)
  rw [copy4] at copy
  cases ParFold.same copy
  rw [view] at value
  have filled : (back (LeFields.bytes n)).val = LeFields.set out.val last.val n := by rw [backs,isr,value]
  have len : (back (LeFields.bytes n)).val.length = out.val.length := by rw [filled,LeFields.set_length]
  obtain ⟨z,plus3,wrap3,zs⟩ := Straight.plusSize (alloc.vec.Vec.len (back (LeFields.bytes n))) p' (by change (back (LeFields.bytes n)).val.length+p'.val ≤ _; omega)
  have fits : z.val = out.val.length+p'.val := by
    have : z.val = (back (LeFields.bytes n)).val.length+p'.val := zs
    omega
  first
    | rw [plus3] at run; simp only [step_eq,bind_ok] at run
    | rw [wrap3] at run
  obtain ⟨new',resize,is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 (back (LeFields.bytes n)) z 0#u8 rfl)
  rw [resize] at run
  cases ParFold.same run
  have shape : new.val = LeFields.set out.val last.val n ++ List.replicate p'.val 0#u8 := by
    rw [is,List.resize,ite_eq_left (Nat.zero_le _),filled,LeFields.set_length,fits,List.take_of_length_le (by rw [LeFields.set_length]; omega)]
    congr 2; omega
  have new_len : new.val.length = out.val.length+p'.val := by rw [shape]; simp [LeFields.set_length]
  refine ⟨p'.val,new_len,few,by rw [new_len]; exact whole,?_,fun i lt away => ?_,fun i ge lt => ?_⟩
  · rw [word_congr (r := LeFields.set out.val last.val n) fun j _ _ => by rw [shape,List.getElem?_append_left (by rw [LeFields.set_length]; omega)],LeFields.word_self _ _ _ room]
    omega
  · rw [shape,List.getElem?_append_left (by rw [LeFields.set_length]; omega)]
    exact LeFields.set_other _ _ _ _ room away
  · rw [shape,List.getElem?_append_right (by rw [LeFields.set_length]; omega),LeFields.set_length]
    rw [List.getElem?_replicate,ite_eq_left (by omega)]

#print axioms keep_cies_run
#print axioms pack_run
#print axioms grow_run
#print axioms repoint_run
end UnwindPrune
