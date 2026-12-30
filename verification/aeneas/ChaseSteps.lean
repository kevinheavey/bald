import ChaseWaiting

/-! The steps before the chase: following the records of a group once, and the table of the records that wait. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind bald_gc_unwind.chase
open ScanFrames ChaseWaiting
namespace ChaseSteps
set_option linter.unusedSimpArgs false
variable {M : Type} {marks : Marks M} {held : M → Set Id} {follows : Id → Id → Prop}

/-- Asking for a mark gives the truth. -/
def Asks (marks : Marks M) (held : M → Set Id) : Prop := ∀ m a b, marks.live m a = ok b → (b = true ↔ a ∈ held m)

/-- What following records of a group does. Each new mark is on the list, and the marked sections reach it. -/
structure Went (held : M → Set Id) (E : Id → Id → Prop) (m m' : M) (w w' : List Id) : Prop where
  grew : Grew held (fun _ => True) m m' w w'
  added : Added E (held m) (held m')

theorem Went.refl (E : Id → Id → Prop) (m : M) (w : List Id) : Went held E m m w w := ⟨.refl _ _ _,.refl _ _⟩
theorem Went.trans {E : Id → Id → Prop} {a b c : M} {u v w : List Id} (x : Went held E a b u v) (y : Went held E b c v w) :
    Went held E a c u w := ⟨x.grew.trans y.grew,x.added.trans y.added⟩

private theorem at_index {α : Type} (v : alloc.vec.Vec α) {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index] at h
  exact indexed h

/-- One record: `mark_all` for a live function. -/
private theorem one (c : Marking marks held follows) (G : ArmedFdeGroup) (fits : UnwindPass.Fits G) {f : Fde} (mem : f ∈ G.fdes.val)
    {m m' : M} {w w' : alloc.vec.Vec Id} (alive : f.func ∈ held m) {s : Slice Id} (list : dependents G f = ok s)
    (run : mark_all marks f.func s w m = ok (w',m')) :
    Went held (UnwindPass.Keeps G) m m' w.val w'.val ∧ ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  obtain ⟨ts,list',are⟩ := UnwindPass.dependents_exact G f (fits f mem)
  obtain rfl := ok_injective (list.symm.trans list')
  obtain ⟨grew,all⟩ := mark_all_exact c f.func s (fun n => n ∈ UnwindPass.of G f) (fun t h => are ▸ h) run
  refine ⟨⟨grew.widen fun _ _ => trivial,grew.keeps,fun n hn => ?_⟩,fun t h => all t (are ▸ h)⟩
  rcases grew.owed n hn with h | h
  · exact ⟨n,h,.refl⟩
  · exact ⟨f.func,alive,.single ⟨f,mem,rfl,h.1⟩⟩

/-- A step of an iterator over a slice. -/
theorem step_iter {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α}
    (h : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) : it'.slice = it.slice ∧ match o with
      | none => it.slice.val.length ≤ it.i
      | some x => it.slice.val[it.i]? = some x ∧ it'.i = it.i + 1 := by
  obtain ⟨s,i⟩ := it
  by_cases more : i < s.val.length
  · obtain ⟨next,-,-⟩ := LoopRounds.item s i s.val[i] (s.val.drop (i+1)) (List.drop_eq_getElem_cons more)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (next.symm.trans h))
    exact ⟨rfl,List.getElem?_eq_getElem more,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ((LoopRounds.noItem s i (List.drop_eq_nil_of_le (by omega))).symm.trans h))
    exact ⟨rfl,by simpa using more⟩

theorem follow_group_exact (c : Marking marks held follows) (asks : Asks marks held) (G : ArmedFdeGroup) (fits : UnwindPass.Fits G)
    {w w' : alloc.vec.Vec Id} {m m' : M} (run : follow_group marks G w m = ok (w',m')) :
    Went held (UnwindPass.Keeps G) m m' w.val w'.val ∧ ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  simp only [follow_group,follow_group_loop,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,bind_ok] at run
  refine PartialLoop.returns
    (inv := fun x : core.slice.iter.Iter Fde × alloc.vec.Vec Id × M => x.1.slice.val = G.fdes.val ∧
      Went held (UnwindPass.Keeps G) m x.2.2 w.val x.2.1.val ∧
      ∀ j f, j < x.1.i → G.fdes.val[j]? = some f → f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held x.2.2)
    (post := fun y : alloc.vec.Vec Id × M => Went held (UnwindPass.Keeps G) m y.2 w.val y.1.val ∧
      ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held y.2) ?_ ⟨by simp [alloc.vec.Vec.deref],.refl _ _ _,fun j f h => by simp at h⟩ run
  clear run
  rintro ⟨it,w1,m1⟩ r ⟨records,went,done_⟩ body
  dsimp only at records went done_
  simp only [follow_group_loop.body] at body
  obtain ⟨⟨o,it1⟩,next,body⟩ := split body
  obtain ⟨still,item⟩ := step_iter next
  simp only [uncurry] at body
  cases o with
  | some f =>
    obtain ⟨here,up_⟩ := item
    rw [records] at here
    obtain ⟨b,ask,body⟩ := split body
    have is := asks _ _ _ ask
    have step : ∃ w2 m2, r = .cont (it1,w2,m2) ∧ Went held (UnwindPass.Keeps G) m1 m2 w1.val w2.val ∧
        (f.func ∈ held m1 → ∀ t ∈ UnwindPass.of G f, t ∈ held m2) := by
      cases b with
      | true =>
        simp only [ite_true] at body
        obtain ⟨s,list,body⟩ := split body
        obtain ⟨⟨w2,m2⟩,go,body⟩ := split body
        obtain ⟨a,b⟩ := one c G fits (List.mem_of_getElem? here) (is.mp rfl) list go
        exact ⟨w2,m2,(ok_injective body).symm,a,fun _ => b⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false] at body
        exact ⟨w1,m1,(ok_injective body).symm,.refl _ _ _,fun h => by simpa using is.mpr h⟩
    obtain ⟨w2,m2,rfl,step,all⟩ := step
    refine ⟨by rw [still]; exact records,went.trans step,fun j g lt at_ alive t mem => ?_⟩
    dsimp only at lt
    rcases Nat.lt_or_eq_of_le (show j ≤ it.i by omega) with less | rfl
    · exact step.grew.keeps (done_ j g less at_ alive t mem)
    · rw [here] at at_
      obtain rfl := Option.some.inj at_
      exact all (went.grew.keeps alive) t mem
  | none =>
    obtain rfl := ok_injective body
    rw [records] at item
    refine ⟨went,fun f mem => ?_⟩
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
    exact done_ j f (Nat.lt_of_lt_of_le lt item) at_

theorem follow_shared_exact (c : Marking marks held follows) (asks : Asks marks held) (groups : List ArmedFdeGroup) (shared : Nat)
    (same : Shared groups shared) (g : Nat) (late : shared ≤ g) (G : ArmedFdeGroup) (is : groups[g]? = some G) (fits : UnwindPass.Fits G)
    {d d' : Slice Bool} {w w' : alloc.vec.Vec Id} {m m' : M} (claims : Claimed groups shared d.val (held m))
    (run : follow_shared marks G d w m = ok (d',w',m')) :
    Went held (UnwindPass.Keeps G) m m' w.val w'.val ∧ Claimed groups shared d'.val (held m') ∧
      ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  simp only [follow_shared,follow_shared_loop,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,bind_ok] at run
  refine PartialLoop.returns
    (inv := fun x : core.slice.iter.Iter Fde × Slice Bool × alloc.vec.Vec Id × M => x.1.slice.val = G.fdes.val ∧
      Went held (UnwindPass.Keeps G) m x.2.2.2 w.val x.2.2.1.val ∧ Claimed groups shared x.2.1.val (held x.2.2.2) ∧
      ∀ j f, j < x.1.i → G.fdes.val[j]? = some f → f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held x.2.2.2)
    (post := fun y : Slice Bool × alloc.vec.Vec Id × M => Went held (UnwindPass.Keeps G) m y.2.2 w.val y.2.1.val ∧
      Claimed groups shared y.1.val (held y.2.2) ∧ ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held y.2.2)
    ?_ ⟨by simp [alloc.vec.Vec.deref],.refl _ _ _,claims,fun j f h => by simp at h⟩ run
  clear run claims
  rintro ⟨it,d1,w1,m1⟩ r ⟨records,went,claims,done_⟩ body
  dsimp only at records went claims done_
  simp only [follow_shared_loop.body] at body
  obtain ⟨⟨o,it1⟩,next,body⟩ := split body
  obtain ⟨still,item⟩ := step_iter next
  simp only [uncurry] at body
  cases o with
  | some f =>
    obtain ⟨here,up_⟩ := item
    rw [records] at here
    have mem := List.mem_of_getElem? here
    simp only [lift,bind_ok] at body
    have step : ∃ d2 w2 m2, r = .cont (it1,d2,w2,m2) ∧ Went held (UnwindPass.Keeps G) m1 m2 w1.val w2.val ∧
        Claimed groups shared d2.val (held m2) ∧ (f.func ∈ held m1 → ∀ t ∈ UnwindPass.of G f, t ∈ held m2) := by
      by_cases none_ : f.lsda_len = 0#u32
      · simp only [none_,bne_self_eq_false,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false] at body
        exact ⟨d1,w1,m1,(ok_injective body).symm,.refl _ _ _,claims,fun _ t h => by simp [UnwindPass.of,none_] at h⟩
      · have some_ : f.lsda_len.val ≠ 0 := fun h => none_ (UScalar.eq_of_val_eq (by simpa using h))
        simp only [none_,bne_iff_ne,ne_eq,not_false_eq_true,ite_true] at body
        obtain ⟨known,read_,body⟩ := split body
        have wide : (UScalar.cast .Usize f.lsda_start : Std.Usize).val = f.lsda_start.val := by simp
        have was := indexed read_
        rw [wide] at was
        cases known with
        | true =>
          simp only [ite_true] at body
          exact ⟨d1,w1,m1,(ok_injective body).symm,.refl _ _ _,claims,fun _ => claims g G f late is mem was⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at body
          obtain ⟨b,ask,body⟩ := split body
          have ask := asks _ _ _ ask
          cases b with
          | false =>
            simp only [Bool.false_eq_true,ite_false] at body
            exact ⟨d1,w1,m1,(ok_injective body).symm,.refl _ _ _,claims,fun h => by simpa using ask.mpr h⟩
          | true =>
            simp only [ite_true] at body
            obtain ⟨d3,write_,body⟩ := split body
            obtain ⟨s,list,body⟩ := split body
            obtain ⟨⟨w3,m3⟩,go,body⟩ := split body
            obtain ⟨went1,all⟩ := one c G fits mem (ask.mp rfl) list go
            have now : d3.val = d1.val.set f.lsda_start.val true := by
              unfold Slice.update at write_
              split at write_
              · simp at write_
              · rw [← ok_injective write_]; simp
            refine ⟨d3,w3,m3,(ok_injective body).symm,went1,fun g' G' f' h1 h2 h3 h4 t h5 => ?_,fun _ => all⟩
            by_cases e : f.lsda_start.val = f'.lsda_start.val
            · exact all t (same g G g' G' f f' late h1 is h2 mem h3 e some_ t h5)
            · rw [now,List.getElem?_set_ne e] at h4
              exact went1.grew.keeps (claims g' G' f' h1 h2 h3 h4 t h5)
    obtain ⟨d2,w2,m2,rfl,step,claims2,all⟩ := step
    refine ⟨by rw [still]; exact records,went.trans step,claims2,fun j q lt at_ alive t mem => ?_⟩
    dsimp only at lt
    rcases Nat.lt_or_eq_of_le (show j ≤ it.i by omega) with less | rfl
    · exact step.grew.keeps (done_ j q less at_ alive t mem)
    · rw [here] at at_
      obtain rfl := Option.some.inj at_
      exact all (went.grew.keeps alive) t mem
  | none =>
    obtain rfl := ok_injective body
    rw [records] at item
    refine ⟨went,claims,fun f mem => ?_⟩
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
    exact done_ j f (Nat.lt_of_lt_of_le lt item) at_

theorem push_exact {α : Type} (w : alloc.vec.Vec α) (t : α) {w' : alloc.vec.Vec α} (run : alloc.vec.Vec.push w t = ok w') : w'.val = w.val ++ [t] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← ok_injective run]; simp
  · simp at run

/-- The rows of one group: its records whose functions are not marked. -/
theorem waiting_exact (asks : Asks marks held) (G : ArmedFdeGroup) (few : G.fdes.val.length < 2^32) (at_ : Std.U32) (m : M)
    {rows : alloc.vec.Vec Row} (run : waiting_records marks G at_ m = ok rows) (r : Row) :
    r ∈ rows.val ↔ r.2.1 = at_ ∧ ∃ f, G.fdes.val[r.2.2.val]? = some f ∧ f.func = r.1 ∧ f.func ∉ held m := by
  unfold waiting_records waiting_records_loop at run
  have size : (alloc.vec.Vec.len G.fdes).val = G.fdes.val.length := by simp
  have limit := G.fdes.property
  have last := PartialLoop.returns
    (inv := fun x : alloc.vec.Vec Row × Std.Usize => ∀ r : Row, r ∈ x.1.val ↔
      r.2.2.val < x.2.val ∧ r.2.1 = at_ ∧ ∃ f, G.fdes.val[r.2.2.val]? = some f ∧ f.func = r.1 ∧ f.func ∉ held m)
    (post := fun y : alloc.vec.Vec Row => ∀ r : Row, r ∈ y.val ↔
      r.2.1 = at_ ∧ ∃ f, G.fdes.val[r.2.2.val]? = some f ∧ f.func = r.1 ∧ f.func ∉ held m) ?_ (fun r => by simp) run
  · exact last r
  clear run r
  rintro ⟨rows,i⟩ y known body
  simp only [waiting_records_loop.body,UScalar.lt_equiv,size] at body
  by_cases more : i.val < G.fdes.val.length
  · simp only [more,ite_true] at body
    obtain ⟨f,here,body⟩ := split body
    obtain ⟨b,ask,body⟩ := split body
    obtain ⟨rows1,step,body⟩ := split body
    obtain ⟨up,plus,wrap,up_⟩ := next_ i (by omega)
    simp only [plus,wrap,lift,bind_ok] at body
    obtain rfl := ok_injective body
    have here := at_index _ here
    have is := asks _ _ _ ask
    have narrow : (UScalar.cast .U32 i : Std.U32).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    intro r
    dsimp only at known ⊢
    have grown : r ∈ rows1.val ↔ r ∈ rows.val ∨ f.func ∉ held m ∧ r = (f.func,at_,UScalar.cast .U32 i) := by
      cases b with
      | true =>
        simp only [ite_true,ok.injEq] at step
        subst step
        exact ⟨.inl,fun h => h.elim id fun h => absurd (is.mp rfl) h.1⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false,lift,bind_ok] at step
        rw [push_exact _ _ step,List.mem_append,List.mem_singleton]
        exact ⟨fun h => h.imp_right fun h => ⟨fun yes => by simpa using is.mpr yes,h⟩,fun h => h.imp_right (·.2)⟩
    rw [grown,known,up_]
    constructor
    · rintro (⟨a,b,c⟩ | ⟨a,rfl⟩)
      · exact ⟨by omega,b,c⟩
      · exact ⟨by simp only [narrow]; omega,rfl,f,by simp only [narrow]; exact here,rfl,a⟩
    · rintro ⟨a,b,q,at',func,dead⟩
      rcases Nat.lt_or_eq_of_le (show r.2.2.val ≤ i.val by omega) with less | eq
      · exact .inl ⟨less,b,q,at',func,dead⟩
      · rw [eq,here] at at'
        obtain rfl := Option.some.inj at'
        refine .inr ⟨dead,?_⟩
        obtain ⟨x,y,z⟩ := r
        simp only at b func eq
        rw [b,← func,show z = UScalar.cast .U32 i from UScalar.eq_of_val_eq (eq.trans narrow.symm)]
  · simp only [more,ite_false] at body
    obtain rfl := ok_injective body
    intro r
    rw [known r]
    refine ⟨(·.2),fun h => ⟨?_,h⟩⟩
    obtain ⟨_,q,at',_⟩ := h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at'
    dsimp only
    omega

/-- The end of the fixpoint, from marks `m` that ordinary edges have left nothing to follow: the table of the records that
wait, one step over all groups, then the chase. The threads can take that step in any order. -/
theorem finish_exact (c : Marking marks held follows) (groups : Slice ArmedFdeGroup) (shared : Std.Usize) (waiting : Slice Row)
    (fits : ∀ G ∈ groups.val, UnwindPass.Fits G) (same : Shared groups.val shared.val)
    (sorted : (waiting.val.map (key ·.1)).Pairwise (· ≤ ·)) {m m1 m' : M}
    (rows : ∀ r, r ∈ waiting.val ↔ ∃ G f, Record groups.val r G f ∧ f.func ∉ held m)
    (few : groups.val.length < 2^32 ∧ ∀ G ∈ groups.val, G.fdes.val.length < 2^32)
    (drained : Closed follows (held m)) {d d' : Slice Bool} {w w' : alloc.vec.Vec Id} (went : Went held (Kept groups.val) m m1 [] w.val)
    (claims : Claimed groups.val shared.val d.val (held m1))
    (once : ∀ G ∈ groups.val, ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m1)
    (run : chase_waiting marks groups shared waiting d w m1 = ok (d',w',m')) :
    Added (fun a b => Kept groups.val a b ∨ follows a b) (held m) (held m') ∧ Closed (fun a b => Kept groups.val a b ∨ follows a b) (held m') := by
  have table : Table groups.val shared.val waiting.val := ⟨fits,same,sorted,fun r h => by
    obtain ⟨G,f,record,_⟩ := (rows r).mp h
    exact ⟨G,f,record⟩⟩
  have stand : Stand held follows groups.val shared.val waiting.val w.val d.val m1 := by
    refine ⟨fun a h => ?_,fun a h => ?_,fun G hG f hf h => ?_,claims⟩
    · rcases went.grew.new a h with h | h
      · simp at h
      · exact h.1
    · rcases went.grew.owed a h with h | h
      · refine .inr fun n e => e.elim ?_ fun e => went.grew.keeps (drained a n e h)
        rintro ⟨G,hG,f,hf,rfl,mem⟩
        exact once G hG f hf h n mem
      · exact .inl h.2
    · have dead : f.func ∉ held m := by
        rcases h with h | h
        · rcases went.grew.new _ h with h | h
          · simp at h
          · exact h.2
        · exact fun yes => h (went.grew.keeps yes)
      obtain ⟨g,at_⟩ := List.getElem?_of_mem hG
      obtain ⟨i,at'⟩ := List.getElem?_of_mem hf
      obtain ⟨lg,_⟩ := List.getElem?_eq_some_iff.mp at_
      obtain ⟨li,_⟩ := List.getElem?_eq_some_iff.mp at'
      have fg : g < 2^32 := by have := few.1; omega
      have fi : i < 2^32 := by have := few.2 G hG; omega
      have record : Record groups.val (f.func,UScalar.ofNatCore g (by simpa using fg),UScalar.ofNatCore i (by simpa using fi)) G f :=
        ⟨by simpa using at_,by simpa using at',rfl⟩
      exact ⟨_,(rows _).mpr ⟨G,f,record,dead⟩,record⟩
  have is := chase_exact c groups shared waiting table stand run
  have more : Added (fun a b => Kept groups.val a b ∨ follows a b) (held m1) (held m') := by
    rw [is]
    exact ⟨fun n h => ⟨n,h,.refl⟩,fun n h => h⟩
  refine ⟨Added.trans ⟨went.added.1,fun n h => ?_⟩ more,fun a b e ha => ?_⟩
  · obtain ⟨a,ha,path⟩ := went.added.2 n h
    exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ path⟩
  · rw [is] at ha ⊢
    obtain ⟨x,hx,path⟩ := ha
    exact ⟨x,hx,path.tail e⟩

#print axioms follow_group_exact
#print axioms follow_shared_exact
#print axioms waiting_exact
#print axioms finish_exact
end ChaseSteps
