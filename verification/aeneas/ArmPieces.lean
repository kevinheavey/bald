import Straight
import ArmBe8

/-! The code of a big-endian ARM image is cut out of it, turned around and put back, whatever the ranges are. -/
open Aeneas Aeneas.Std Result bald_arm_be8
set_option linter.unusedSimpArgs false
namespace ArmPieces

/-- The start, end and unit width of a range. -/
abbrev Range := Std.Usize × Std.Usize × Std.Usize
abbrev Pieces := alloc.vec.Vec (Slice Std.U8 × Std.Usize)

/-- The ranges that are used: each starts at or after the end of the one before, and ends in the image. -/
def chosen (size : Nat) : Nat → List Range → List Range
  | _,[] => []
  | at_,r :: rs => if r.1.val < at_ ∨ size < r.2.1.val then chosen size at_ rs else r :: chosen size r.2.1.val rs

/-- The image from `at_` on, with new bytes in the ranges. -/
def joined (l : List Std.U8) : Nat → List Range → List (List Std.U8) → List Std.U8
  | at_,r :: rs,p :: ps => (l.drop at_).take (r.1.val - at_) ++ p ++ joined l r.2.1.val rs ps
  | at_,_,_ => l.drop at_

def piece (l : List Std.U8) (r : Range) : List Std.U8 := (l.drop r.1.val).take (r.2.1.val - r.1.val)

/-- New bytes for each range, as many as there were. -/
def Fits : List Range → List (Slice Std.U8 × Std.Usize) → Prop :=
  List.Forall₂ fun r p => p.1.val.length = r.2.1.val - r.1.val

theorem joined_length (l : List Std.U8) : ∀ (rs : List Range) (ps : List (Slice Std.U8 × Std.Usize)) (at_ : Nat),
    (∀ r ∈ rs, r.1.val ≤ r.2.1.val) → Fits (chosen l.length at_ rs) ps → at_ ≤ l.length →
    (joined l at_ (chosen l.length at_ rs) (ps.map (·.1.val))).length = l.length - at_
  | [],ps,at_,_,fits,_ => by cases fits; simp [chosen,joined]
  | r :: rs,ps,at_,order,fits,inside => by
    have o := order r (by simp)
    have rest := fun q h => order q (List.mem_cons_of_mem _ h)
    unfold chosen at fits ⊢
    by_cases skip : r.1.val < at_ ∨ l.length < r.2.1.val
    · rw [ite_eq_left skip] at fits ⊢
      exact joined_length l rs ps at_ rest fits inside
    · rw [ite_eq_right skip] at fits ⊢
      cases fits with
      | cons head tail =>
        have ih := joined_length l rs _ r.2.1.val rest tail (by omega)
        simp only [List.map_cons,joined,List.length_append,ih,head,List.length_take,List.length_drop]
        omega

private theorem halves (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ a b back, core.slice.Slice.split_at_mut s n = ok ((a,b),back) ∧ a.val = s.val.take n.val ∧ b.val = s.val.drop n.val ∧
      ∀ x y : Slice Std.U8, x.val.length = a.val.length → y.val.length = b.val.length → (back (x,y)).val = x.val ++ y.val := by
  have h' : n ≤ s.length := h
  refine ⟨_,_,_,by unfold core.slice.Slice.split_at_mut; exact dite_eq_left h',by simp,by simp,?_⟩
  intro x y hx hy
  have both : x.length = (s.val.splitAt n.val).fst.length ∧ y.length = (s.val.splitAt n.val).snd.length := by
    simp only [Slice.from_val] at hx hy
    exact ⟨hx,hy⟩
  simp only [both,and_self,↓reduceDIte,Slice.from_val]

private theorem keep (pieces : Pieces) (p : Slice Std.U8) (w : Std.Usize) (room : pieces.val.length < Std.Usize.max) :
    ∃ all back, keep_piece pieces p w = ok (all,back) ∧ all.val = pieces.val ++ [(p,w)] ∧
      ∀ (v : Pieces) old q, v.val = old ++ [q] → (back v).1.val = old ∧ (back v).2 = q.1 := by
  refine ⟨_,_,by unfold keep_piece; exact dite_eq_left room,by simp,?_⟩
  intro v old q is
  simp [is]

private theorem again {iter iter' : alloc.vec.into_iter.IntoIter Range} {back back' : Slice Std.U8 → Pieces → Slice Std.U8 × Pieces}
    {pieces pieces' : Pieces} {rest rest' : Slice Std.U8} {at_ at' : Std.Usize}
    (body : split_code_loop.body iter back pieces rest at_ = ok (.cont (iter',back',pieces',rest',at'))) :
    split_code_loop iter back pieces rest at_ = split_code_loop iter' back' pieces' rest' at' := by
  rw [split_code_loop,loop.eq_def]
  simp only [body,bind_ok]
  rfl

private theorem walk (l : List Std.U8) : ∀ (rs : List Range) (iter : alloc.vec.into_iter.IntoIter Range)
    (back : Slice Std.U8 → Pieces → Slice Std.U8 × Pieces) (pieces : Pieces) (rest : Slice Std.U8) (at_ : Std.Usize),
    iter.val = rs → (∀ r ∈ rs, r.1.val ≤ r.2.1.val) → rest.val = l.drop at_.val → at_.val ≤ l.length → l.length ≤ Std.Usize.max →
    pieces.val.length + rs.length ≤ Std.Usize.max →
    ∃ (all : Pieces) (fin : Pieces → Slice Std.U8), split_code_loop iter back pieces rest at_ = ok (all,fin) ∧
      all.val.map (fun p => (p.1.val,p.2)) = pieces.val.map (fun p => (p.1.val,p.2)) ++ (chosen l.length at_.val rs).map (fun r => (piece l r,r.2.2)) ∧
      ∀ (new : Pieces) (old fresh : List (Slice Std.U8 × Std.Usize)), new.val = old ++ fresh → Fits (chosen l.length at_.val rs) fresh →
        ∃ (rest' : Slice Std.U8) (before : Pieces), rest'.val = joined l at_.val (chosen l.length at_.val rs) (fresh.map (·.1.val)) ∧
          before.val = old ∧ fin new = (back rest' before).1 := by
  intro rs
  induction rs with
  | nil =>
    intro iter back pieces rest at_ is order cut inside big room
    refine ⟨pieces,fun v => (back rest v).1,?_,by simp [chosen],?_⟩
    · rw [split_code_loop,loop.eq_def]
      have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next
        split <;> simp_all
      simp [split_code_loop.body,next]
    · intro new old fresh whole fits
      simp only [chosen] at fits
      cases fits
      exact ⟨rest,new,by simp [chosen,joined,cut],by simpa using whole,rfl⟩
  | cons r rs ih =>
    intro iter back pieces rest at_ is order cut inside big room
    obtain ⟨start,«end»,width⟩ := r
    have o : start.val ≤ «end».val := order (start,«end»,width) (by simp)
    have order' := fun q h => order q (List.mem_cons_of_mem _ h)
    obtain ⟨iter',next,is'⟩ : ∃ iter', alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some (start,«end»,width),iter') ∧ iter'.val = rs := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · simp_all
      · rename_i h
        rw [is] at h
        cases h
        exact ⟨_,rfl,by simp⟩
    have size : rest.val.length = l.length - at_.val := by rw [cut,List.length_drop]
    have len : (Slice.len rest).val = l.length - at_.val := by simp [size]
    obtain ⟨total,add,wadd,ist⟩ := Straight.plusSize at_ (Slice.len rest) (by omega)
    simp only [List.length_cons] at room
    by_cases early : start.val < at_.val
    · have skip : start.val < at_.val ∨ l.length < «end».val := .inl early
      have chose : chosen l.length at_.val ((start,«end»,width) :: rs) = chosen l.length at_.val rs := by rw [chosen]; exact ite_eq_left skip
      rw [again (by simp only [split_code_loop.body,next,bind_ok,uncurry]; exact ite_eq_left (show start < at_ from early)),chose]
      exact ih iter' back pieces rest at_ is' order' cut inside big (by omega)
    have go : ¬ start < at_ := early
    by_cases late : l.length < «end».val
    · have skip : start.val < at_.val ∨ l.length < «end».val := .inr late
      have chose : chosen l.length at_.val ((start,«end»,width) :: rs) = chosen l.length at_.val rs := by rw [chosen]; exact ite_eq_left skip
      have over : «end» > total := by change total.val < «end».val; omega
      rw [again (by simp only [split_code_loop.body,next,bind_ok,uncurry,go,ite_false,lift,add,wadd]; exact ite_eq_left over),chose]
      exact ih iter' back pieces rest at_ is' order' cut inside big (by omega)
    have fine : ¬ «end» > total := by change ¬ total.val < «end».val; omega
    have chose : chosen l.length at_.val ((start,«end»,width) :: rs) = (start,«end»,width) :: chosen l.length «end».val rs := by
      rw [chosen]; exact ite_eq_right (by simp only [not_or]; exact ⟨early,late⟩)
    rw [chose]
    obtain ⟨skip,sub,wsub,iss⟩ := Straight.minusSize start at_ (by omega)
    obtain ⟨width',sub',wsub',isw⟩ := Straight.minusSize «end» start o
    obtain ⟨a,b,back1,cut1,isa,isb,join1⟩ := halves rest skip (by omega)
    have lb : b.val.length = l.length - start.val := by rw [isb,List.length_drop]; omega
    obtain ⟨c,d,back2,cut2,isc,isd,join2⟩ := halves b width' (by omega)
    obtain ⟨pieces',back3,push,isp,pop⟩ := keep pieces c width (by omega)
    have restd : d.val = l.drop «end».val := by
      rw [isd,isb,cut,List.drop_drop,List.drop_drop]; congr 1; omega
    obtain ⟨all,fin,run,made,undo⟩ := ih iter' (fun s1 v => back (back1 (a,back2 ((back3 v).2,s1))) (back3 v).1) pieces' d «end» is' order' restd
      (by omega) big (by rw [isp,List.length_append,List.length_singleton]; omega)
    refine ⟨all,fin,?_,?_,?_⟩
    · rw [again (by simp only [split_code_loop.body,next,bind_ok,uncurry,go,ite_false,lift,add,wadd,fine,sub,wsub,sub',wsub',cut1,cut2,push]; rfl)]
      exact run
    · have here : c.val = piece l (start,«end»,width) := by
        simp only [isc,isb,cut,List.drop_drop,piece]
        rw [show at_.val + skip.val = start.val by omega,isw]
      rw [made,isp]
      simp [here]
    · intro new old fresh whole fits
      cases fits with
      | @cons _ q _ more head tail =>
        have head : q.1.val.length = «end».val - start.val := head
        obtain ⟨rest',before,isr,isb',same⟩ := undo new (old ++ [q]) more (by rw [whole]; simp) tail
        obtain ⟨one,two⟩ := pop before old q isb'
        have lr : rest'.val.length = d.val.length := by
          rw [isr,joined_length l rs more «end».val order' tail (by omega),restd,List.length_drop]
        have lq : q.1.val.length = c.val.length := by rw [head,isc,List.length_take]; omega
        have mid := join2 q.1 rest' lq lr
        have lc : c.val.length + d.val.length = b.val.length := by rw [isc,isd,List.length_take,List.length_drop]; omega
        have outer := join1 a (back2 (q.1,rest')) rfl (by rw [mid,List.length_append,lq,lr,lc])
        refine ⟨_,_,?_,one,by rw [same,two]⟩
        rw [outer,mid,isa,isr,cut,iss]
        simp only [List.map_cons,joined,List.append_assoc]

/-- The pieces are the bytes of the chosen ranges in order. When their borrows end, whatever the workers left in them is back in the
image at the same places and the bytes between are unchanged. -/
theorem split_exact (image : Slice Std.U8) (ranges : alloc.vec.Vec Range) (order : ∀ r ∈ ranges.val, r.1.val ≤ r.2.1.val) :
    ∃ (all : Pieces) (back : Pieces → Slice Std.U8), split_code image ranges = ok (all,back) ∧
      all.val.map (fun p => (p.1.val,p.2)) = (chosen image.val.length 0 ranges.val).map (fun r => (piece image.val r,r.2.2)) ∧
      ∀ new : Pieces, Fits (chosen image.val.length 0 ranges.val) new.val →
        (back new).val = joined image.val 0 (chosen image.val.length 0 ranges.val) (new.val.map (·.1.val)) := by
  obtain ⟨all,fin,run,made,undo⟩ := walk image.val ranges.val ranges (fun s v => (s,v)) (.new _) image 0#usize rfl order (by simp) (by simp)
    image.property (by simp)
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  rw [zero] at made
  simp only [zero] at undo
  refine ⟨all,fin,?_,by simpa using made,?_⟩
  · unfold split_code
    simp only [no_pieces,uncurry,bind_ok]
    exact (Straight.pass rfl _).trans run
  · intro new fits
    obtain ⟨rest',before,is,-,same⟩ := undo new [] new.val rfl fits
    rw [same]
    exact is

/-- The chosen ranges are sorted, disjoint and inside the image. -/
def Sorted (size : Nat) : Nat → List Range → Prop
  | _,[] => True
  | at_,r :: rs => at_ ≤ r.1.val ∧ r.1.val ≤ r.2.1.val ∧ r.2.1.val ≤ size ∧ Sorted size r.2.1.val rs

theorem chosen_sorted (size : Nat) : ∀ (rs : List Range) (at_ : Nat), (∀ r ∈ rs, r.1.val ≤ r.2.1.val) → Sorted size at_ (chosen size at_ rs)
  | [],_,_ => trivial
  | r :: rs,at_,order => by
    have rest := fun q h => order q (List.mem_cons_of_mem _ h)
    unfold chosen
    by_cases skip : r.1.val < at_ ∨ size < r.2.1.val
    · rw [ite_eq_left skip]; exact chosen_sorted size rs at_ rest
    · rw [ite_eq_right skip]
      exact ⟨by omega,order r (by simp),by omega,chosen_sorted size rs _ rest⟩

/-- If the ranges are sorted, disjoint and inside the image already, all are used. -/
theorem every_range (size : Nat) : ∀ (rs : List Range) (at_ : Nat), Sorted size at_ rs → chosen size at_ rs = rs
  | [],_,_ => rfl
  | r :: rs,at_,h => by
    rw [chosen,ite_eq_right (by have := h.1; have := h.2.2.1; omega),every_range size rs _ h.2.2.2]

/-- The byte that a unit of `w` bytes holds at `i` once its bytes are reversed. -/
def mirror (w i : Nat) : Nat := i / w * w + (w - 1 - i % w)

theorem mirror_mirror (w i : Nat) (pos : 0 < w) : mirror w (mirror w i) = i := by
  have small := Nat.mod_lt i pos
  have digits := Nat.div_add_mod i w
  have a : (i / w * w + (w - 1 - i % w)) / w = i / w := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt (a := w - 1 - i % w) (by omega),Nat.add_zero]
  have b : (i / w * w + (w - 1 - i % w)) % w = w - 1 - i % w := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  rw [mirror,mirror,a,b]
  rw [Nat.mul_comm] at digits
  omega

theorem mirror_inside (w i n : Nat) (pos : 0 < w) (whole : w ∣ n) (h : i < n) : mirror w i < n := by
  obtain ⟨k,rfl⟩ := whole
  have small := Nat.mod_lt i pos
  have : i / w < k := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm] at h)
  have : (i / w + 1) * w ≤ k * w := Nat.mul_le_mul_right w this
  rw [Nat.add_mul,Nat.one_mul] at this
  rw [mirror,Nat.mul_comm w k]
  omega

/-- Where byte `i` of the turned image comes from. -/
def source : List Range → Nat → Nat
  | [],i => i
  | r :: rs,i => if r.1.val ≤ i ∧ i < r.2.1.val then r.1.val + mirror r.2.2.val (i - r.1.val) else source rs i

/-- What the workers do: each reverses the units of its piece. -/
def Turned (l : List Std.U8) : List Range → List (Slice Std.U8 × Std.Usize) → Prop :=
  List.Forall₂ fun r p => p.1.val.length = r.2.1.val - r.1.val ∧ ∀ i < r.2.1.val - r.1.val, p.1.val[i]? = l[r.1.val + mirror r.2.2.val i]?

private theorem source_later (size : Nat) : ∀ (rs : List Range) (at_ i : Nat), Sorted size at_ rs → i < at_ → source rs i = i
  | [],_,_,_,_ => rfl
  | r :: rs,at_,i,h,low => by
    rw [source,ite_eq_right (by have := h.1; omega)]
    exact source_later size rs _ i h.2.2.2 (by have := h.1; have := h.2.1; omega)

private theorem joined_get (l : List Std.U8) : ∀ (rs : List Range) (ps : List (Slice Std.U8 × Std.Usize)) (at_ i : Nat),
    Sorted l.length at_ rs → Turned l rs ps → at_ ≤ i → (joined l at_ rs (ps.map (·.1.val)))[i - at_]? = l[source rs i]?
  | [],ps,at_,i,_,turned,low => by
    cases turned
    simp only [joined,source,List.getElem?_drop]
    congr 1; omega
  | r :: rs,_ :: _,at_,i,sorted,.cons head tail,low => by
    obtain ⟨a,b,c,rest⟩ := sorted
    have len : ((l.drop at_).take (r.1.val - at_)).length = r.1.val - at_ := by rw [List.length_take,List.length_drop]; omega
    simp only [List.map_cons,joined,source]
    by_cases before : i < r.1.val
    · rw [ite_eq_right (by omega),source_later _ rs _ i rest (by omega),List.append_assoc,List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt (by omega),List.getElem?_drop]
      congr 1; omega
    by_cases inside : i < r.2.1.val
    · rw [ite_eq_left ⟨by omega,inside⟩,List.append_assoc,List.getElem?_append_right (by omega),List.getElem?_append_left (by rw [head.1]; omega),
        len,show i - at_ - (r.1.val - at_) = i - r.1.val by omega]
      exact head.2 _ (by omega)
    · rw [ite_eq_right (by omega),List.getElem?_append_right (by rw [List.length_append,len,head.1]; omega),List.length_append,len,head.1,
        show i - at_ - (r.1.val - at_ + (r.2.1.val - r.1.val)) = i - r.2.1.val by omega]
      exact joined_get l rs _ _ i rest tail (by omega)

/-- Every byte of every chosen range moves to its mirror place in its unit. No other byte changes, and none is lost. -/
theorem turned (image : Slice Std.U8) (ranges : alloc.vec.Vec Range) (order : ∀ r ∈ ranges.val, r.1.val ≤ r.2.1.val)
    (all new : Pieces) (back : Pieces → Slice Std.U8) (run : split_code image ranges = ok (all,back))
    (work : Turned image.val (chosen image.val.length 0 ranges.val) new.val) :
    (back new).val.length = image.val.length ∧ ∀ i : Nat, (back new).val[i]? = image.val[source (chosen image.val.length 0 ranges.val) i]? := by
  obtain ⟨all',back',run',-,put⟩ := split_exact image ranges order
  rw [run] at run'
  simp only [ok.injEq,Prod.mk.injEq] at run'
  obtain ⟨rfl,rfl⟩ := run'
  have fits : Fits (chosen image.val.length 0 ranges.val) new.val := work.imp fun _ _ h => h.1
  have is := put new fits
  refine ⟨by rw [is,joined_length image.val ranges.val new.val 0 order fits (by omega)]; rfl,fun i => ?_⟩
  rw [is]
  exact joined_get image.val _ _ 0 i (chosen_sorted _ _ _ order) work (by omega)

private theorem source_source (size : Nat) : ∀ (rs : List Range) (at_ i : Nat), Sorted size at_ rs →
    (∀ r ∈ rs, 0 < r.2.2.val ∧ r.2.2.val ∣ r.2.1.val - r.1.val) → at_ ≤ i → at_ ≤ source rs i ∧ source rs (source rs i) = i
  | [],_,_,_,_,low => ⟨low,rfl⟩
  | r :: rs,at_,i,sorted,units,low => by
    obtain ⟨a,b,c,rest⟩ := sorted
    obtain ⟨pos,whole⟩ := units r (by simp)
    by_cases inside : r.1.val ≤ i ∧ i < r.2.1.val
    · have there := mirror_inside r.2.2.val (i - r.1.val) _ pos whole (by omega)
      have is : source (r :: rs) i = r.1.val + mirror r.2.2.val (i - r.1.val) := ite_eq_left inside
      rw [is]
      refine ⟨by omega,?_⟩
      rw [source,ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left,mirror_mirror _ _ pos]
      omega
    · have is : source (r :: rs) i = source rs i := ite_eq_right inside
      rw [is]
      by_cases before : i < r.1.val
      · have same := source_later size rs _ i rest (by omega)
        rw [same,is,same]
        exact ⟨low,rfl⟩
      · obtain ⟨low',twice⟩ := source_source size rs _ i rest (fun q h => units q (List.mem_cons_of_mem _ h)) (by omega)
        refine ⟨by omega,?_⟩
        rw [source,ite_eq_right (by omega),twice]

/-- Turning whole units around twice gives the image back. -/
theorem restored (image middle last : Slice Std.U8) (ranges : alloc.vec.Vec Range) (order : ∀ r ∈ ranges.val, r.1.val ≤ r.2.1.val)
    (units : ∀ r ∈ chosen image.val.length 0 ranges.val, 0 < r.2.2.val ∧ r.2.2.val ∣ r.2.1.val - r.1.val)
    (all new all' new' : Pieces) (back back' : Pieces → Slice Std.U8)
    (first : split_code image ranges = ok (all,back)) (work : Turned image.val (chosen image.val.length 0 ranges.val) new.val) (is : back new = middle)
    (second : split_code middle ranges = ok (all',back')) (work' : Turned middle.val (chosen image.val.length 0 ranges.val) new'.val)
    (is' : back' new' = last) : last = image := by
  subst is is'
  obtain ⟨len,one⟩ := turned image ranges order all new back first work
  obtain ⟨-,two⟩ := turned (back new) ranges order all' new' back' second (by rw [len]; exact work')
  apply Slice.ext
  apply List.ext_getElem?
  intro i
  rw [two,one,len,(source_source _ _ 0 i (chosen_sorted _ _ _ order) units (by omega)).2]

#print axioms split_exact
#print axioms every_range
#print axioms turned
#print axioms restored

end ArmPieces
