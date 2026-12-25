import OwnRooms
import PartialLoop
import TakenSpans

/-! Where a section goes that does not stay: `settle` makes one of the claims of `ReplacedRooms`, and records what it uses again. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_spans
open PartialLoop (Gives)
open OwnRooms (rooms span)
open ReplacedRooms (Span Apart Within)
namespace Settled

/-- The free places of an object, of every kind. -/
def places (own : List FreeRooms) : List Span := own.flatMap fun f => (rooms f).map span

/-- The places of each kind are in order, and no two of any kind share a byte. -/
structure Good (own : Own) : Prop where
  tidy : ∀ f ∈ own.val, OwnRooms.Tidy f ∧ (rooms f).length ≤ Std.Usize.max
  apart : (places own.val).Pairwise Apart

/-- The bytes `c` are cut from a free place. -/
def Cut (before after : List Span) (c : Span) : Prop :=
  ∃ r ∈ before, Within c r ∧ ∀ x ∈ after, (x ∈ before ∧ Apart x r) ∨ (Within x r ∧ c.stop ≤ x.start)

/-- One kind gives a place, or keeps what it has. -/
private theorem asked {own own' : Own} (good : Good own) {k : Nat} {f f' : FreeRooms} {o : Option Std.U64}
    (at_ : own.val[k]? = some f) (size : Std.U64) (align : LinkAllocation.Extracted.Alignment) (ran : f.take size align = ok (o,f'))
    (set : own'.val = own.val.set k f') : Good own' ∧
      match o with
      | none => places own'.val = places own.val
      | some p => align.inner.val.val ∣ p.val ∧ Cut (places own.val) (places own'.val) ⟨p.val,p.val + size.val⟩ := by
  obtain ⟨tidy,few⟩ := good.tidy f (List.mem_of_getElem? at_)
  obtain ⟨o₁,f₁,run,tidy',less,post⟩ := OwnRooms.taken tidy size align few
  obtain ⟨rfl,rfl⟩ : o₁ = o ∧ f₁ = f' := by rw [run] at ran; simpa using ran
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  have whole : own.val = own.val.take k ++ f :: own.val.drop (k+1) := by
    rw [← is,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have now : own'.val = own.val.take k ++ f₁ :: own.val.drop (k+1) := by
    rw [set,List.set_eq_take_append_cons_drop,ite_eq_left lt]
  generalize own.val.take k = xs at whole now
  generalize own.val.drop (k+1) = ys at whole now
  have before : places own.val = places xs ++ ((rooms f).map span ++ places ys) := by simp [places,whole]
  have after : places own'.val = places xs ++ ((rooms f₁).map span ++ places ys) := by simp [places,now]
  have old := good.apart
  rw [before,List.pairwise_append,List.pairwise_append] at old
  have tidies : ∀ g ∈ own'.val, OwnRooms.Tidy g ∧ (rooms g).length ≤ Std.Usize.max := by
    intro g mem
    rw [now] at mem
    rcases List.mem_append.mp mem with m | m
    · exact good.tidy g (by rw [whole]; simp [m])
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨tidy',by omega⟩
      · exact good.tidy g (by rw [whole]; simp [m])
  cases o₁ with
  | none =>
    have post : rooms f₁ = rooms f := post
    have same : places own'.val = places own.val := by rw [after,before,post]
    exact ⟨⟨tidies,by rw [same]; exact good.apart⟩,same⟩
  | some p =>
    obtain ⟨r,mem,low,high,dvd,cut⟩ := post
    have inside : ∀ x ∈ (rooms f₁).map span, ∃ y ∈ (rooms f).map span, Within x y := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rcases cut y hy with ⟨m,_⟩ | ⟨a,b⟩
      · exact ⟨_,List.mem_map_of_mem m,ReplacedRooms.within_refl _⟩
      · exact ⟨_,List.mem_map_of_mem mem,by simp only [span]; omega,by simp only [span]; omega⟩
    have r_in : span r ∈ (rooms f).map span := List.mem_map_of_mem mem
    refine ⟨⟨tidies,?_⟩,dvd,span r,by rw [before]; simp [r_in],⟨low,high⟩,?_⟩
    · rw [after]
      refine List.pairwise_append.mpr ⟨old.1,List.pairwise_append.mpr ⟨tidy'.spans,old.2.1.2.1,?_⟩,?_⟩
      · intro x hx y hy
        obtain ⟨z,hz,w⟩ := inside x hx
        exact (old.2.1.2.2 z hz y hy).within w (ReplacedRooms.within_refl y)
      · intro x hx y hy
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨z,hz,w⟩ := inside y hy
          exact (old.2.2 x hx z (by simp only [List.mem_append]; exact .inl hz)).within (ReplacedRooms.within_refl x) w
        · exact old.2.2 x hx y (by simp only [List.mem_append]; exact .inr hy)
    · intro x hx
      rw [after] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl ⟨by rw [before]; simp [hx],old.2.2 x hx _ (by simp only [List.mem_append]; exact .inl r_in)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          rcases cut y hy with ⟨m,ne⟩ | ⟨a,b⟩
          · refine .inl ⟨by rw [before]; simp only [List.mem_append]; exact .inr (.inl (List.mem_map_of_mem m)),?_⟩
            exact tidy.apart y m r mem ne
          · exact .inr ⟨⟨by simp only [span]; omega,by simp only [span]; omega⟩,a⟩
        · exact .inl ⟨by rw [before]; simp only [List.mem_append]; exact .inr (.inr hx),(old.2.1.2.2 _ r_in x hx).symm⟩

theorem put_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih => cases i <;> simp [List.set_opt,ih]

theorem put_some {α : Type} (l : List α) (i : Nat) (y : α) : l.set_opt i (some y) = l.set i y := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih => cases i <;> simp [List.set_opt,ih]

theorem mutable {α : Type} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s i = ok (s.val[i.val]?,s.set_opt i) := by
  simp [core.slice.Slice.get_mut]

/-- The kinds are asked in turn, and the first with room gives it. -/
theorem own_takes {own : Own} (good : Good own) (kinds : Slice Std.Usize) (size align : Std.U64) :
    Gives (own.take kinds size align) fun r => Good r.2 ∧
      match r.1 with
      | none => places r.2.val = places own.val
      | some p => max align.val 1 ∣ p.val ∧ Cut (places own.val) (places r.2.val) ⟨p.val,p.val + size.val⟩ := by
  unfold Own.take
  refine Gives.step fun o nonzero => Gives.step fun a one => ?_
  have a_ : a.inner.val.val = max align.val 1 := by
    simp only [core.num.nonzero.NonZero.new,ok.injEq] at nonzero
    simp only [lift,ok.injEq] at one
    rw [← one,← nonzero]
    by_cases zero : align.val = 0
    · simp [zero,core.num.nonzero.NonZeroU64.MIN]
    · simp [zero]; omega
  refine Gives.step fun it start => ?_
  rw [← a_]
  unfold Own.take_loop
  refine Gives.loops (fun x : core.slice.iter.Iter Std.Usize × Own => Good x.2 ∧ places x.2.val = places own.val) ?_ ⟨good,rfl⟩
  rintro ⟨it,now⟩ ⟨good,same⟩
  dsimp only at good same ⊢
  unfold Own.take_loop.body
  refine Gives.step fun ⟨o,it'⟩ _ => ?_
  cases o with
  | none => exact Gives.ret ⟨good,same⟩
  | some kind =>
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,mutable]
    show Gives (match now.slice.val[kind.val]? with
      | none => ok (cont (it',(⟨now.slice.set_opt kind none⟩ : alloc.vec.Vec FreeRooms)))
      | some rooms_ => do
        let (o,rooms') ← rooms_.take size a
        match o with
        | none => ok (cont (it',(⟨now.slice.set_opt kind (some rooms')⟩ : alloc.vec.Vec FreeRooms)))
        | some _ => ok (done (o,(⟨now.slice.set_opt kind (some rooms')⟩ : alloc.vec.Vec FreeRooms)))) _
    cases at_ : now.slice.val[kind.val]? with
    | none =>
      have back : (⟨now.slice.set_opt kind none⟩ : alloc.vec.Vec FreeRooms) = now :=
        congrArg alloc.vec.Vec.mk (Slice.ext _ _ (by simp [Slice.set_opt,put_none]))
      rw [back]
      exact Gives.ret ⟨good,same⟩
    | some rooms_ =>
      refine Gives.step fun ⟨o,rooms'⟩ ran => ?_
      have put : ∀ own' : Own, own'.val = now.val.set kind.val rooms' → _ := fun own' set => asked good (o := o) at_ size a ran set
      have back : (⟨now.slice.set_opt kind (some rooms')⟩ : alloc.vec.Vec FreeRooms).val = now.val.set kind.val rooms' := by
        show (now.slice.set_opt kind (some rooms')).val = now.slice.val.set kind.val rooms'
        simp [Slice.set_opt,put_some]
      have put := put _ back
      cases o with
      | none => exact Gives.ret ⟨put.1,put.2.trans same⟩
      | some p =>
        refine Gives.ret ⟨put.1,put.2.1,?_⟩
        rw [← same]; exact put.2.2

/-- A range is taken, if there is room to note it. -/
theorem pushed {taken : Taken} {ranges : List (Std.U64 × Std.U64)} (has : TakenSpans.Good taken ranges) (r : Std.U64 × Std.U64) :
    Gives (taken.push r) fun t => TakenSpans.Good t (ranges ++ [r]) := by
  intro t ran
  have few : ranges.length < Std.Usize.max := by
    have ran := ran
    unfold Taken.push at ran
    obtain ⟨v,add,_⟩ := PartialLoop.bound ran
    have add := PartialLoop.pushed _ add
    have := v.property
    rw [show v.val = _ from add,← has.all] at *
    simp at this
    omega
  obtain ⟨t',run,good⟩ := TakenSpans.push_good has r few
  obtain rfl : t' = t := by rw [run] at ran; simpa using ran
  exact good

/-- **Where a section goes that does not stay.** It is at its alignment, and it is one of the claims `again` and `fresh`: its bytes
are cut from an old place of its object, which `taken` has then, or from the start of the segment's unused end. -/
theorem settled {own : Own} (good : Good own) (kinds : Slice Std.Usize) (size align : Std.U64) (end_ : cursor.Cursor)
    (valid : end_.next ≤ end_.end) {taken : Taken} {ranges : List (Std.U64 × Std.U64)} (has : TakenSpans.Good taken ranges)
    (l : ReplacedRooms.Land) (s : ReplacedRooms.State) (free : s.free = places own.val)
    (before after : List Span) (unused : s.unused = before ++ ⟨end_.next.val,end_.end.val⟩ :: after) :
    Gives (own.settle kinds (size,align) end_ taken) fun r => ∀ p, r.1 = .Ok p → max align.val 1 ∣ p.val ∧
      ∃ t : ReplacedRooms.State, ReplacedRooms.Claims l s ⟨p.val,p.val + size.val⟩ t ∧
        t.object = s.object ∧ t.next = s.next ∧ t.claimed = ⟨p.val,p.val + size.val⟩ :: s.claimed ∧ Good r.2.1 ∧ t.free = places r.2.1.val ∧
        t.unused = before ++ ⟨r.2.2.1.next.val,r.2.2.1.end.val⟩ :: after ∧ r.2.2.1.next ≤ r.2.2.1.end ∧
        (TakenSpans.Good r.2.2.2 (ranges ++ [(p,size)]) ∨ r.2.2.2 = taken ∧ ∃ x ∈ s.unused, Within ⟨p.val,p.val + size.val⟩ x) := by
  unfold Own.settle
  -- With no old place, the cursor gives one.
  have new {own' : Own} (good' : Good own') (same : places own'.val = places own.val) (r : core.result.Result Std.U64 String)
      (end' : cursor.Cursor) (ran : cursor.Cursor.take end_ size align = ok (r,end')) (p : Std.U64) (is : r = .Ok p) :
      max align.val 1 ∣ p.val ∧
      ∃ t : ReplacedRooms.State, ReplacedRooms.Claims l s ⟨p.val,p.val + size.val⟩ t ∧
        t.object = s.object ∧ t.next = s.next ∧ t.claimed = ⟨p.val,p.val + size.val⟩ :: s.claimed ∧ Good own' ∧ t.free = places own'.val ∧
        t.unused = before ++ ⟨end'.next.val,end'.end.val⟩ :: after ∧ end'.next ≤ end'.end ∧
        (TakenSpans.Good taken (ranges ++ [(p,size)]) ∨ taken = taken ∧ ∃ x ∈ s.unused, Within ⟨p.val,p.val + size.val⟩ x) := by
    subst is
    obtain ⟨dvd,claims,left,within⟩ := OwnRooms.fresh_claims end_ size align valid ran l s before after unused
    exact ⟨dvd,_,claims,rfl,rfl,rfl,good',by rw [same]; exact free,rfl,left,.inr ⟨rfl,_,by rw [unused]; simp,within⟩⟩
  show Gives (if (size != 0#u64) = true then _ else _) _
  split
  · refine Gives.step fun ⟨o,own'⟩ ran => ?_
    obtain ⟨good',post⟩ := own_takes good kinds size align _ ran
    dsimp only at good' post ⊢
    cases o with
    | none => exact Gives.step fun ⟨r,end'⟩ ran => Gives.ret fun p is => new good' post r end' ran p is
    | some p =>
      obtain ⟨dvd,r,mem,within,cut⟩ := post
      refine Gives.step fun taken' push => Gives.ret fun q is => ?_
      obtain rfl : p = q := by simpa using is
      exact ⟨dvd,_,.again s _ r (places own'.val) (by rw [free]; exact mem) within (by rw [free]; exact cut) good'.apart,
        rfl,rfl,rfl,good',rfl,unused,valid,.inl (pushed has _ _ push)⟩
  · exact Gives.step fun ⟨r,end'⟩ ran => Gives.ret fun p is => new good rfl r end' ran p is

#print axioms pushed
#print axioms settled
end Settled
