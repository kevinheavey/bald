import Straight
import MachoLinkedit

/-! The plan by which threads append the tables of `__LINKEDIT` to an image. -/
open Aeneas Aeneas.Std Result
open bald_macho_linkedit
namespace MachoLinkeditPlan
set_option linter.unusedSimpArgs false

theorem step {α β} {x : Result α} {f : α → Result β} {v : β} (run : (x >>= f) = ok v) : ∃ y, x = ok y ∧ f y = ok v := by
  cases x with
  | ret y => exact ⟨y,rfl,by simpa using run⟩
  | vis e k => simp at run
  | div => simp at run

abbrev Job := Option (Std.Usize × Std.Usize) × Std.Usize

/-- A table's place in the file, and its bytes. -/
abbrev Piece := Nat × List Std.U8

/-- The bytes that a job writes. -/
def render (pieces : List Piece) : Job → List Std.U8
  | (none,n) => List.replicate n.val 0#u8
  | (some (p,a),n) => (((pieces[p.val]?.map (·.2)).getD []).drop a.val).take n.val

/-- The image from `at_` to `stop`: the pieces where the file has them, and zeros between them. There is none if a piece
starts before the one ahead of it ends, or ends behind `stop`. `base` is where the image starts in the file. -/
def tile (base stop : Nat) : Nat → List Piece → Option (List Std.U8)
  | at_, [] => if at_ ≤ stop then some (List.replicate (stop-at_) 0#u8) else none
  | at_, (o,b) :: r => if b = [] then tile base stop at_ r
    else if base+at_ ≤ o ∧ o+b.length ≤ base+stop then (tile base stop (o-base+b.length) r).map (List.replicate (o-base-at_) 0#u8 ++ b ++ ·)
    else none

private theorem sum {x y z : Std.Usize} (run : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (room : x.val + y.val ≤ Std.Usize.max) :
    z.val = x.val + y.val := by
  obtain ⟨w,a,b,is⟩ := Straight.plusSize x y room
  rcases run with run | run
  · rw [a] at run; obtain rfl : w = z := by simpa using run
    exact is
  · rw [b] at run; obtain rfl : w = z := by simpa [lift] using run
    exact is

private theorem less {x y z : Std.Usize} (run : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (room : y.val ≤ x.val) :
    z.val = x.val - y.val := by
  obtain ⟨w,a,b,is⟩ := Straight.minusSize x y room
  rcases run with run | run
  · rw [a] at run; obtain rfl : w = z := by simpa using run
    exact is
  · rw [b] at run; obtain rfl : w = z := by simpa [lift] using run
    exact is

/-- The checked and the wrapping translation of an operation. -/
macro "either " h:ident : tactic => `(tactic| first | exact .inl $h | exact .inr $h)

/-- The next step of a run that succeeds. -/
macro "go " run:ident v:rcasesPat h:ident : tactic => `(tactic| (
  have next := step $run
  clear $run
  obtain ⟨$v,$h:ident,$run:ident⟩ := next))

theorem pushed {α} {v r : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok r) : r.val = v.val ++ [x] := by
  by_cases room : v.val.length < Std.Usize.max
  · obtain ⟨r',run',is⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by omega))
    rw [run] at run'
    obtain rfl : r = r' := by simpa using run'
    exact is
  · unfold alloc.vec.Vec.push at run
    dsimp only at run
    split at run
    · obtain rfl := by simpa using run
      simp
    · simp at run

theorem chunk : ∃ c, put_chunks.CHUNK = ok c ∧ 0 < c.val := by
  obtain ⟨n,run,is⟩ := Straight.sizeOne 20#i32 (by decide)
  refine ⟨n,by simp only [put_chunks.CHUNK]; exact run,by rw [is]; exact Nat.two_pow_pos _⟩

private theorem chunks_run (pieces : List Piece) (p size : Std.Usize) (b : List Std.U8) (this_ : (pieces[p.val]?.map (·.2)).getD [] = b) (long : b.length = size.val) :
    ∀ (left : Nat) (at_ : Std.Usize) (jobs r : alloc.vec.Vec Job), size.val - at_.val ≤ left → at_.val ≤ size.val → put_chunks_loop jobs p size at_ = ok r →
      r.val.flatMap (render pieces) = jobs.val.flatMap (render pieces) ++ b.drop at_.val := by
  intro left
  induction left with
  | zero =>
    intro at_ jobs r few le run
    unfold put_chunks_loop at run
    rw [loop.eq_def] at run
    simp only [put_chunks_loop.body,show ¬ at_ < size from by change ¬ at_.val < size.val; omega,ite_false,bind_ok] at run
    obtain rfl : jobs = r := by simpa using run
    rw [List.drop_eq_nil_of_le (by omega),List.append_nil]
  | succ left ih =>
    intro at_ jobs r few le run
    unfold put_chunks_loop at run
    rw [loop.eq_def] at run
    by_cases more : at_.val < size.val
    swap
    · simp only [put_chunks_loop.body,show ¬ at_ < size from more,ite_false,bind_ok] at run
      obtain rfl : jobs = r := by simpa using run
      rw [List.drop_eq_nil_of_le (by omega),List.append_nil]
    go run c body
    simp only [put_chunks_loop.body,show at_ < size from more,ite_true] at body
    go body i a1
    have i_ := less (by either a1) (by omega)
    go body c' a2
    obtain ⟨c'',run',some_⟩ := chunk
    rw [a2] at run'
    obtain rfl : c' = c'' := by simpa using run'
    go body len a3
    have len_ : len.val = min i.val c'.val := by
      obtain rfl := by simpa [lift] using a3
      simp
    go body jobs1 push
    go body j a4
    have := size.hBounds
    have j_ := sum (by either a4) (by scalar_tac)
    obtain rfl : _ = c := by simpa using body
    simp only at run
    rw [ih j jobs1 r (by omega) (by omega) run,pushed push,List.flatMap_append,List.append_assoc]
    congr 1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,render,this_]
    rw [j_,← List.drop_drop,List.take_append_drop]

private theorem plan_run (base stop : Std.Usize) (spans : Slice (Std.Usize × Std.Usize)) (pieces : List Piece)
    (same : spans.val.map (fun p => (p.1.val,p.2.val)) = pieces.map fun p => (p.1,p.2.length)) :
    ∀ (rest : List Piece) (index at_ : Std.Usize) (jobs : alloc.vec.Vec Job) (r : Option (alloc.vec.Vec Job)), pieces.drop index.val = rest →
      plan_append_loop base spans stop jobs at_ index = ok r →
      r.map (·.val.flatMap (render pieces)) = (tile base.val stop.val at_.val rest).map (jobs.val.flatMap (render pieces) ++ ·) := by
  have count : spans.val.length = pieces.length := by simpa using congrArg List.length same
  have len : (Slice.len spans).val = pieces.length := by simp [count]
  intro rest
  induction rest with
  | nil =>
    intro index at_ jobs r here_ run
    have past : pieces.length ≤ index.val := List.drop_eq_nil_iff.mp here_
    unfold plan_append_loop at run
    rw [loop.eq_def] at run
    simp only [plan_append_loop.body,show ¬ index < Slice.len spans from by change ¬ index.val < (Slice.len spans).val; omega,ite_false] at run
    by_cases beyond : stop.val < at_.val
    · simp only [show at_ > stop from beyond,ite_true,bind_ok] at run
      obtain rfl : none = r := by simpa using run
      simp [tile,show ¬ at_.val ≤ stop.val by omega]
    simp only [show ¬ at_ > stop from beyond,ite_false] at run
    by_cases gap : at_.val < stop.val
    · simp only [show stop > at_ from gap,ite_true] at run
      go run c body
      go body i a1
      have i_ := less (by either a1) (by omega)
      go body jobs1 push
      obtain rfl : _ = c := by simpa using body
      obtain rfl : some jobs1 = r := by simpa using run
      simp [tile,show at_.val ≤ stop.val by omega,pushed push,render,i_]
    · simp only [show ¬ stop > at_ from gap,ite_false,bind_ok] at run
      obtain rfl : some jobs = r := by simpa using run
      simp [tile,show at_.val ≤ stop.val by omega,show stop.val - at_.val = 0 by omega]
  | cons piece rest ih =>
    intro index at_ jobs r here_ run
    obtain ⟨o,b⟩ := piece
    have h : index.val < pieces.length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at here_; simp at here_
    rw [List.drop_eq_getElem_cons h] at here_
    obtain ⟨this_,after⟩ := List.cons.inj here_
    unfold plan_append_loop at run
    rw [loop.eq_def] at run
    go run c body
    simp only [plan_append_loop.body,show index < Slice.len spans from by change index.val < (Slice.len spans).val; omega,ite_true] at body
    go body x get
    obtain ⟨x',get',x_⟩ := Straight.result (Slice.index_usize_spec spans index (by change index.val < spans.val.length; omega))
    rw [get] at get'
    obtain rfl : x = x' := by simpa using get'
    obtain ⟨offset,size⟩ := x
    have pair : (offset.val,size.val) = (o,b.length) := by
      have := congrArg (·[index.val]?) same
      simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem (show index.val < spans.val.length by omega),
        Option.map_some,Option.some.injEq,this_,← x_] at this
      exact this
    obtain ⟨rfl,size_⟩ := Prod.mk.inj pair
    have one : (1#usize : Std.Usize).val = 1 := rfl
    have top : spans.val.length ≤ Std.Usize.max := spans.property
    rw [tile]
    by_cases blank : b = []
    · have : (size != 0#usize) = false := by
        rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [size_,blank]; rfl
      simp only [this,Bool.false_eq_true,ite_false,uncurry] at body
      go body j a1
      have j_ := sum (by either a1) (by omega)
      obtain rfl : _ = c := by simpa using body
      rw [ite_eq_left blank]
      exact ih j at_ jobs r (by rw [j_]; exact after) run
    have some_ : 0 < b.length := List.length_pos_of_ne_nil blank
    have : (size != 0#usize) = true := by
      rw [bne_iff_ne]; intro h; have := congrArg UScalar.val h; change size.val = 0 at this; omega
    simp only [this,ite_true,uncurry] at body
    go body o' a0
    obtain rfl : Std.Usize.checked_sub offset base = o' := by simpa [lift] using a0
    rw [ite_eq_right blank]
    have sub := Std.Usize.checked_sub_bv_spec offset base
    cases e : Std.Usize.checked_sub offset base with
    | none =>
      rw [e] at sub
      have : offset.val < base.val := sub
      simp only [e,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok] at body
      obtain rfl : _ = c := by simpa using body
      obtain rfl : none = r := by simpa using run
      rw [ite_eq_right (by omega)]; rfl
    | some start =>
      rw [e] at sub
      have start_ : base.val ≤ offset.val ∧ start.val = offset.val - base.val := ⟨by omega,by omega⟩
      simp only [e,core.option.Try.branch,bind_ok] at body
      by_cases early : start.val < at_.val
      · simp only [show start < at_ from early,ite_true] at body
        obtain rfl : _ = c := by simpa using body
        obtain rfl : none = r := by simpa using run
        rw [ite_eq_right (by omega)]; rfl
      simp only [show ¬ start < at_ from early,ite_false] at body
      by_cases late : stop.val < start.val
      · simp only [show start > stop from late,ite_true] at body
        obtain rfl : _ = c := by simpa using body
        obtain rfl : none = r := by simpa using run
        rw [ite_eq_right (by omega)]; rfl
      simp only [show ¬ start > stop from late,ite_false] at body
      go body i a1
      have i_ := less (by either a1) (by omega)
      by_cases big : i.val < size.val
      · simp only [show size > i from big,ite_true] at body
        obtain rfl : _ = c := by simpa using body
        obtain rfl : none = r := by simpa using run
        rw [ite_eq_right (by omega)]; rfl
      simp only [show ¬ size > i from big,ite_false] at body
      go body jobs1 fill
      have fill_ : jobs1.val.flatMap (render pieces) = jobs.val.flatMap (render pieces) ++ List.replicate (offset.val-base.val-at_.val) 0#u8 := by
        by_cases gap : at_.val < start.val
        · simp only [show start > at_ from gap,ite_true] at fill
          go fill n a2
          have n_ := less (by either a2) (by omega)
          rw [pushed fill,List.flatMap_append]; simp [render,n_,start_.2]
        · simp only [show ¬ start > at_ from gap,ite_false] at fill
          obtain rfl : jobs = jobs1 := by simpa using fill
          rw [show offset.val-base.val-at_.val = 0 by omega]; simp
      go body jobs2 cut
      go body next a3
      have := stop.hBounds
      have next_ := sum (by either a3) (by scalar_tac)
      go body j a4
      have j_ := sum (by either a4) (by omega)
      obtain rfl : _ = c := by simpa using body
      have cut_ := chunks_run pieces index size b (by rw [List.getElem?_eq_getElem h,this_]; rfl) size_.symm size.val 0#usize jobs1 jobs2 (by simp) (by simp) cut
      rw [ite_eq_left (by omega),ih j next jobs2 r (by rw [j_]; exact after) run,cut_,fill_,next_,start_.2,size_]
      cases tile base.val stop.val (offset.val-base.val+b.length) rest <;> simp

/-- The plan's jobs write the pieces and zeros between them, or there is no plan if the pieces overlap or do not fit. -/
theorem plan_exact {first base stop : Std.Usize} {spans : Slice (Std.Usize × Std.Usize)} {pieces : List Piece} {r : Option (alloc.vec.Vec Job)}
    (same : spans.val.map (fun p => (p.1.val,p.2.val)) = pieces.map fun p => (p.1,p.2.length)) (run : plan_append first base spans stop = ok r) :
    r.map (·.val.flatMap (render pieces)) = tile base.val stop.val first.val pieces := by
  have := plan_run base stop spans pieces same pieces 0#usize first _ r rfl run
  rw [this]; simp

/-- The byte at a place in the file: that of the piece there, or zero. -/
def value : List Piece → Nat → Std.U8
  | [], _ => 0#u8
  | (o,b) :: r, p => if o ≤ p ∧ p < o+b.length then (b[p-o]?).getD 0#u8 else value r p

/-- Whether the pieces with bytes follow one another from `at_` to `stop`. -/
def Fits (base stop at_ : Nat) (pieces : List Piece) : Prop := at_ ≤ stop ∧
  (∀ p ∈ pieces, p.2 ≠ [] → base+at_ ≤ p.1 ∧ p.1+p.2.length ≤ base+stop) ∧
  pieces.Pairwise fun p q => p.2 ≠ [] → q.2 ≠ [] → p.1+p.2.length ≤ q.1

private theorem value_before : ∀ (l : List Piece) (p : Nat), (∀ x ∈ l, x.2 ≠ [] → p < x.1) → value l p = 0#u8
  | [], _, _ => rfl
  | (o,b) :: r, p, h => by
    have : ¬ (o ≤ p ∧ p < o+b.length) := by
      rintro ⟨h1,h2⟩
      have := h (o,b) (List.mem_cons_self ..) (by intro n; simp only at n; rw [n] at h2; simp at h2; omega)
      simp only at this; omega
    rw [value,ite_eq_right this]; exact value_before r p fun x m => h x (List.mem_cons_of_mem _ m)

/-- An image exists exactly for pieces that follow one another and fit. Each of its bytes is the one that the file has there. -/
theorem tile_exact (base stop : Nat) : ∀ (pieces : List Piece) (at_ : Nat),
    (Fits base stop at_ pieces → ∃ t, tile base stop at_ pieces = some t) ∧
    ∀ t, tile base stop at_ pieces = some t → Fits base stop at_ pieces ∧ t = (List.range (stop-at_)).map fun i => value pieces (base+at_+i) := by
  intro pieces
  induction pieces with
  | nil =>
    intro at_
    rw [tile]
    refine ⟨fun h => ⟨_,ite_eq_left h.1⟩,?_⟩
    intro t is
    split_ifs at is with h
    obtain rfl := by simpa using is
    exact ⟨⟨h,by simp,by simp⟩,by simp [value]⟩
  | cons x r ih =>
    intro at_
    obtain ⟨o,b⟩ := x
    rw [tile]
    by_cases blank : b = []
    · subst blank
      rw [ite_eq_left rfl]
      have same : Fits base stop at_ ((o,[]) :: r) ↔ Fits base stop at_ r := by simp [Fits]
      rw [same]
      have gone (p : Nat) : value ((o,[]) :: r) p = value r p := by rw [value,ite_eq_right (by simp)]
      simp only [gone]; exact ih at_
    rw [ite_eq_right blank]
    have some_ : 0 < b.length := List.length_pos_of_ne_nil blank
    constructor
    · rintro ⟨h1,h2,h3⟩
      obtain ⟨p1,p2⟩ := h2 _ (List.mem_cons_self ..) blank
      simp only at p1 p2
      obtain ⟨q1,q2⟩ := List.pairwise_cons.mp h3
      obtain ⟨t,is⟩ := (ih (o-base+b.length)).1 ⟨by omega,fun p m n => ⟨by have := q1 p m blank n; simp only at this; omega,(h2 p (List.mem_cons_of_mem _ m) n).2⟩,q2⟩
      exact ⟨_,by rw [ite_eq_left ⟨p1,p2⟩,is]; rfl⟩
    · intro t is
      split_ifs at is with h
      obtain ⟨u,rest,rfl⟩ := Option.map_eq_some_iff.mp is
      obtain ⟨⟨f1,f2,f3⟩,u_⟩ := (ih (o-base+b.length)).2 u rest
      refine ⟨⟨by omega,?_,List.pairwise_cons.mpr ⟨fun p m _ n => by have := (f2 p m n).1; simp only; omega,f3⟩⟩,?_⟩
      · intro p m n
        rcases List.mem_cons.mp m with rfl | m
        · exact h
        · have := f2 p m n; omega
      · apply List.ext_getElem?
        intro i
        by_cases inside : i < stop-at_
        swap
        · rw [List.getElem?_eq_none (by rw [u_]; simp; omega),List.getElem?_eq_none (by simp; omega)]
        rw [List.getElem?_map,List.getElem?_range inside,Option.map_some,value]
        have w : o-base-at_ + (at_+base) = o := by omega
        by_cases before : i < o-base-at_
        · rw [ite_eq_right (by omega),List.append_assoc,List.getElem?_append_left (by simpa using before),value_before r _ (fun x m n => by have := (f2 x m n).1; omega)]
          simp [before]
        by_cases within_ : i < o-base-at_+b.length
        · rw [ite_eq_left ⟨by omega,by omega⟩,List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rw [show base+at_+i-o = i-(o-base-at_) by omega,List.getElem?_eq_getElem (by omega)]; rfl
        · rw [ite_eq_right (by omega),List.getElem?_append_right (by simp; omega),u_,List.getElem?_map]
          simp only [List.length_append,List.length_replicate]
          rw [List.getElem?_range (by omega),Option.map_some]; congr 2; omega

#print axioms plan_exact
#print axioms tile_exact

end MachoLinkeditPlan
