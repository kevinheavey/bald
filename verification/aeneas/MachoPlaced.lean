import MachoSpans
import MachoSorted

/-! `place` in `bald-macho-layout`: every output section gets an address, and no two share a byte. -/
open Aeneas Aeneas.Std Result bald_macho_layout
open LoopInverse (step got)
open MachoStack (Set moved upward stack_is fails bandOf)
open MachoSpans (Span So ids Row join place_data_is)
open MachoGroups (Grouped named bytes groups_is)
open MachoGrown (Grown All)
open MachoLink.Bald (Part Packed Band Arranged)
namespace MachoPlaced
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- **The segments of an image** at `base` with `header` bytes at its start: the sections `text` lie in `__TEXT`, which has `size` bytes, and those of each list in `data` in a
segment of their own, which has a row in `rows`. -/
structure Placed (page base header : Nat) (old new : List bald_macho_core.OutSec) (text : List Nat) (data : List (alloc.vec.Vec bald_macho_ids.OutputSectionId)) (size : Nat)
    (rows : List Row) : Prop where
  set : ∃ stop, Set (base+header) (text ++ data.flatMap ids) old new stop stop
  whole : page ∣ size
  text : ∀ k ∈ text, ∃ s, new[k]? = some s ∧ base+header ≤ s.addr.val ∧ s.addr.val+s.extent.size.val ≤ base+size
  spans : List.Forall₂ (fun m x => Span page new (ids m) x.1.val x.2.1.val x.2.2.val ∧ base+size ≤ x.1.val) data rows
  order : rows.Pairwise fun x y => x.1.val+x.2.1.val ≤ y.1.val

/-- `checked_add` as `ok_or` and `?` use it. -/
theorem sum {a b : Std.U64} {ε : Type} {e : ε} {r} (run : core.option.Option.ok_or (U64.checked_add a b) e = ok r) : r = .Err e ∨ ∃ c : Std.U64, r = .Ok c ∧ c.val = a.val+b.val := by
  have spec := U64.checked_add_bv_spec a b
  cases o : U64.checked_add a b with
  | none => rw [o] at run; exact .inl (got run).symm
  | some c => rw [o] at run spec; exact .inr ⟨c,(got run).symm,spec.2.1⟩

theorem fails' {β γ : Type} (e : γ) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame γ) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- An error stays one with its segment. -/
theorem still_err {T E F O : Type} {fn : core.ops.function.FnOnce O E F} {e : E} {f : O} {r} (run : core.result.Result.map_err (T := T) fn (.Err e) f = ok r) : ∃ z, r = .Err z := by
  obtain ⟨m,_,run1⟩ := step (show fn.call_once f e >>= (fun m => ok (core.result.Result.Err m)) = ok r from run)
  exact ⟨m,(got run1).symm⟩

theorem still_ok {T E F O : Type} {fn : core.ops.function.FnOnce O E F} {v : T} {f : O} {r} (run : core.result.Result.map_err fn (.Ok v) f = ok r) : r = .Ok v :=
  (got run).symm

/-- **`place` is right**, if it succeeds and no section is listed twice. -/
theorem place_is {old new : Slice bald_macho_core.OutSec} {text : Slice bald_macho_ids.OutputSectionId} {data : Slice (alloc.vec.Vec bald_macho_ids.OutputSectionId)}
    {base header page size : Std.U64} {spans : alloc.vec.Vec Row} (pow : AlignUp.Power page) (once : (text.val.map (·.val) ++ data.val.flatMap ids).Nodup)
    (run : place old text data (base,header) page = ok (.Ok (size,spans),new)) :
    Placed page.val base.val header.val old.val new.val (text.val.map (·.val)) data.val size.val spans.val := by
  unfold place at run
  obtain ⟨o0,o0_,run0⟩ := step run
  obtain rfl := got o0_
  obtain ⟨r1,first,run1⟩ := step run0
  rcases sum first with rfl | ⟨start,rfl,start_⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,fails'] at run1
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run1
  obtain ⟨⟨r2,mid⟩,stacked,run2⟩ := step run1
  cases r2 with
  | Err w =>
    obtain ⟨r,r_,run3⟩ := step run2
    obtain ⟨z,rfl⟩ := still_err r_
    simp [core.result.Result.Insts.CoreOpsTry.branch,fails'] at run3
  | Ok ef =>
  obtain ⟨stop,filled⟩ := ef
  obtain ⟨r3,r3_,run2⟩ := step run2
  obtain rfl := still_ok r3_
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run2
  have k := stack_is (List.nodup_append.mp once).1 stacked
  have ends := k.ends
  obtain ⟨d,d_,run3⟩ := step run2
  obtain ⟨d1,s1,s2,s3⟩ := Straight.minus64 stop base (by omega)
  obtain rfl : d1 = d := by
    first
    | exact got (s1.symm.trans d_)
    | exact s2.symm.trans (got d_)
  obtain ⟨o,up,spec,_⟩ := upward d1 page pow
  obtain ⟨o',same,run4⟩ := step run3
  obtain rfl := got (up.symm.trans same)
  cases o with
  | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,fails'] at run4
  | some q =>
  obtain ⟨q1,q2,_⟩ := spec q rfl
  simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run4
  obtain ⟨o1,o1_,run4⟩ := step run4
  obtain rfl := got o1_
  obtain ⟨r5,second,run5⟩ := step run4
  rcases sum second with rfl | ⟨next,rfl,next_⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,fails'] at run5
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run5
  obtain ⟨⟨r6,last⟩,rest,run6⟩ := step run5
  cases r6 with
  | Err w =>
    obtain ⟨r,r_,run7⟩ := step run6
    obtain ⟨z,rfl⟩ := still_err r_
    simp [core.result.Result.Insts.CoreOpsTry.branch,fails'] at run7
  | Ok rows =>
  obtain ⟨r7,r7_,run6⟩ := step run6
  obtain rfl := still_ok r7_
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (q = size ∧ rows = spans) ∧ last = new := by
    simpa [core.result.Result.Insts.CoreOpsTry.branch] using run6
  obtain ⟨top,so⟩ := place_data_is pow (List.nodup_append.mp once).2.1 rest
  have apart : ∀ x ∈ text.val.map (·.val), x ∉ data.val.flatMap ids := fun x hx hy => (List.nodup_append.mp once).2.2 x hx x hy rfl
  refine ⟨⟨top,?_⟩,q2,fun x hx => ?_,?_,so.order⟩
  · rw [← start_]; exact join k so.set (by omega) apart
  · obtain ⟨s,s_,b1,b2,_⟩ := k.spots x hx
    obtain ⟨a,a_,same⟩ := so.set.same x s s_
    rw [same (apart x hx)] at a_
    exact ⟨s,a_,by omega,by omega⟩
  · rw [← next_]; exact so.spans

/-- The numbers of all sections, segment by segment. -/
def all (g : Groups) : List Nat := g.text.val.map (·.val) ++ g.data.val.flatMap ids

theorem both {α : Type} {p q : α → Bool} {l : List α} (apart : ∀ x ∈ l, p x = true → q x = false) : (l.filter p ++ l.filter q).Perm (l.filter fun x => p x || q x) := by
  have h := List.filter_append_perm p (l.filter fun x => p x || q x)
  rw [List.filter_filter,List.filter_filter] at h
  rw [List.filter_congr (p := fun x => p x && (p x || q x)) (q := p) (fun x _ => by cases p x <;> simp),
    List.filter_congr (p := fun x => !p x && (p x || q x)) (q := q) (fun x m => by
      have := apart x m
      cases hp : p x <;> cases hq : q x <;> simp_all)] at h
  exact h

/-- **Each section is in one segment.** -/
theorem all_is {secs : List bald_macho_core.OutSec} {order : List bald_macho_ids.OutputSectionId} {g : Groups} (h : Grouped secs order g) : (all g).Perm (order.map (·.val)) := by
  have split (l : List String) (data : List (alloc.vec.Vec bald_macho_ids.OutputSectionId)) (once : l.Nodup)
      (d : List.Forall₂ (fun n m => m.val = order.filter fun i => decide (named secs i = bytes n)) l data) :
      (data.flatMap ids).Perm ((order.filter fun i => decide (∃ n ∈ l, named secs i = bytes n)).map (·.val)) := by
    induction d with
    | nil => simp
    | @cons n m l data a _ ih =>
      rw [List.nodup_cons] at once
      rw [List.flatMap_cons]
      refine (List.Perm.append_left _ (ih once.2)).trans ?_
      rw [show ids m = m.val.map (·.val) from rfl,a,← List.map_append]
      refine ((both fun x _ hx => ?_).trans (.of_eq ?_)).map _
      · rw [decide_eq_true_iff] at hx
        rw [decide_eq_false_iff_not]; rintro ⟨n',m',e⟩
        exact once.1 (MachoGroups.bytes_inj (hx.symm.trans e) ▸ m')
      · exact List.filter_congr fun x _ => by simp
  refine (List.Perm.append_left _ (split _ _ h.names.once h.data)).trans ?_
  rw [h.text,← List.map_append]
  refine ((both fun x _ hx => ?_).trans (.of_eq ?_)).map _
  · rw [decide_eq_true_iff] at hx
    rw [decide_eq_false_iff_not]; rintro ⟨n,m,e⟩
    exact h.names.other (MachoGroups.text_name.mp (e.symm.trans hx) ▸ m)
  · refine List.filter_eq_self.mpr fun x m => ?_
    simpa using h.all x m

/-- The output sections in the order of their addresses. `parts k` are the atoms in section `k`. -/
def bands (secs : List bald_macho_core.OutSec) (parts : Nat → List Part) (l : List Nat) : List Band := l.filterMap fun k => (secs[k]?).map (bandOf (parts k))

theorem All.at {l m : List bald_macho_core.OutSec} (h : All l m) : ∀ {k : Nat} {t}, m[k]? = some t → ∃ s, l[k]? = some s ∧ Grown s t := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro k t t_
    cases k with
    | zero => obtain rfl := Option.some.inj t_; exact ⟨_,rfl,a⟩
    | succ k => exact ih t_

theorem Short.grow {l m : List bald_macho_core.OutSec} (h : All l m) (short : MachoSorted.Short l) : MachoSorted.Short m := by
  intro t ht
  obtain ⟨k,k_⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨s,s_,g⟩ := All.at h k_
  rcases g.segment with e | ⟨_,e⟩
  · rw [e]; exact short s (List.mem_of_getElem? s_)
  · rw [e]
    have : (bytes "__DATA_CONST").length = 12 := by decide +kernel
    have := Std.Usize.bounds_eq
    rw [‹(bytes _).length = 12›]; scalar_tac

/-- **Layout is right**: it gives every section that merging left an address, no two share a byte, and the atoms in them keep their seats. `parts k` are the atoms that merging
has put into section `k`. Between `align_threads` and `order` is `reserve`, or nothing if the image needs no room to grow. -/
theorem layout_is {merged s1 s2 s3 new : Slice bald_macho_core.OutSec} {d a inc asked v g} {base header page size : Std.U64} {spans : alloc.vec.Vec Row}
    (adjusted : adjust merged d a = ok s1) (aligned : align_threads s1 = ok s2) (reserved : All s2.val s3.val) (sorted : order s3 inc = ok v)
    (grouped : groups s3 (alloc.vec.Vec.deref v) asked = ok (.Ok g)) (pow : AlignUp.Power page)
    (placed : place s3 (alloc.vec.Vec.deref g.text) (alloc.vec.Vec.deref g.data) (base,header) page = ok (.Ok (size,spans),new))
    (short : MachoSorted.Short merged.val) (few : merged.val.length < 2^32) {parts : Nat → List Part}
    (packed : ∀ k s, merged.val[k]? = some s → Packed (s.extent.size.val-s.extent.private_tail.val) s.align_pow2.val (parts k)) :
    Arranged (bands new.val parts (all g)) ∧ (all g).Perm (List.range merged.val.length) ∧ new.val.length = merged.val.length ∧
      Placed page.val base.val header.val s3.val new.val (g.text.val.map (·.val)) g.data.val size.val spans.val := by
  have grown := ((MachoGrown.adjust_is adjusted).trans (MachoGrown.align_is aligned)).trans reserved
  have len := grown.length_eq
  have perm := MachoSorted.order_is (Short.grow grown short) (len ▸ few) sorted
  have same {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have h := groups_is (by
    rw [same]; intro i m
    exact List.mem_range.mp (perm.mem_iff.mp (List.mem_map_of_mem m))) grouped
  rw [same] at h
  have every := (all_is h).trans perm
  have once : (all g).Nodup := every.nodup_iff.mpr List.nodup_range
  have p := place_is pow (by rw [same,same]; exact once) placed
  rw [same,same] at p
  obtain ⟨stop,set⟩ := p.set
  refine ⟨⟨?_,?_,?_⟩,len ▸ every,set.size.trans len.symm,p⟩
  · unfold bands
    rw [List.pairwise_filterMap]
    refine set.order.imp fun {j k} before s s_ t t_ => ?_
    obtain ⟨u,u_,rfl⟩ := Option.map_eq_some_iff.mp s_
    obtain ⟨w,w_,rfl⟩ := Option.map_eq_some_iff.mp t_
    exact before u w u_ w_
  · intro b hb
    obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp hb
    obtain ⟨t,t_,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨u,u_,_,_,_,b4,_⟩ := set.spots k hk
    obtain rfl := Option.some.inj (t_.symm.trans u_)
    exact b4
  · intro b hb
    obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp hb
    obtain ⟨t,t_,rfl⟩ := Option.map_eq_some_iff.mp e
    have less : k < s3.val.length := by rw [← set.size]; exact (List.getElem?_eq_some_iff.mp t_).1
    obtain ⟨x,x_,_⟩ := set.same k _ (List.getElem?_eq_getElem less)
    obtain rfl := Option.some.inj (x_.symm.trans t_)
    obtain ⟨s,s_,w⟩ := All.at grown (List.getElem?_eq_getElem less)
    have := w.size
    exact (packed k s s_).grow (show s.extent.size.val-s.extent.private_tail.val ≤ (s3.val[k]).extent.size.val by omega) w.align

#print axioms place_is
#print axioms all_is
#print axioms layout_is
end MachoPlaced
