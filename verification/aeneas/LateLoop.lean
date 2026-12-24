import SettleRun
import LateRefs

/-! The whole drain, on the Rust that ships. `drain_with_threshold` takes the late references out of the queue, serves the rest, and
then decides the late ones in order. What one of them loads is served to the end before the next one is looked at. This is for the
drain without GNU ld's order of visits and without LLD's. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace LateLoop
open DrainRun AppendRows SettleRun
open SeedNeeds (Table Entry)
open ServeStep (Member Takes)
variable {σ : Type} [Foreign σ] [Calls σ]

section
variable {M R E : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)
  (m : M) (rename : R) (why : Bool) (raise : Table → Member → Table → Prop)

/-- The late references, one after the other. One is dropped if it is settled or its member is loaded. Otherwise it goes to the end
of the queue, and the queue is served to its end. -/
inductive Lates : Table → State (σ := σ) → List Entry → Table → State (σ := σ) → Prop
  | nil {t s} : Lates t s [] t s
  | drop {t s q qs t' s'} : (q.settled t = ok true ∨ q.settled t = ok false ∧ ∃ i : Std.Usize, q.target = ok i ∧ s.flags.val[i.val]? = some true) →
      Lates t s qs t' s' → Lates t s (q :: qs) t' s'
  | serve {t s q qs t1 s1 t' s' queue causes} {i : Std.Usize} : q.settled t = ok false → q.target = ok i → s.flags.val[i.val]? = some false →
      queue.val = s.queue.val ++ [q] → Steps members names m rename why raise t { s with queue := queue, causes := causes } t1 s1 →
      s1.queue.val.length ≤ s1.head.val → Lates t1 s1 qs t' s' → Lates t s (q :: qs) t' s'

theorem Lates.trans {t s t1 s1 t2 s2 l k} (h : Lates (σ := σ) members names m rename why raise t s l t1 s1)
    (g : Lates members names m rename why raise t1 s1 k t2 s2) : Lates members names m rename why raise t s (l ++ k) t2 s2 := by
  induction h with
  | nil => exact g
  | drop a _ ih => exact .drop a (ih g)
  | serve a b c d e f _ ih => exact .serve a b c d e f (ih g)

/-- `W` holds of each state that the drain visits: no COMMON symbol waits for a definition, and the order is neither GNU ld's nor
LLD's. -/
structure Visits (t : Table) (late : List Entry) (W : State (σ := σ) → Prop) : Prop where
  step : ∀ {s s'}, W s → ∀ {new}, Step members names m rename why (fun a _ b => a = b) t s t s' new → W s'
  push : ∀ {s : State (σ := σ)} {q queue causes}, W s → q ∈ late → queue.val = s.queue.val ++ [q] → W { s with queue := queue, causes := causes }
  plain : ∀ {s}, W s → ∀ q ∈ s.queue.val, q.upgrade_common = false
  order : ∀ {s}, W s → Chosen.in_order s.chosen = ok false ∧ Chosen.lld_order s.chosen = ok false

theorem Visits.steps {t late W} (v : Visits (σ := σ) members names m rename why t late W) {t1 t2 s s'}
    (h : Steps members names m rename why (fun a _ b => a = b) t1 s t2 s') : t1 = t → W s → W s' := by
  induction h with
  | nil => exact fun _ w => w
  | @cons t s t1 s1 t2 s2 _ one _ ih =>
    rintro rfl w
    have : t1 = t := by
      cases one with
      | idle | refuse | other => rfl
      | batch _ raised =>
        clear * - raised
        generalize List.map Prod.snd _ = is at raised
        induction raised with
        | nil => rfl
        | without _ _ ih => exact ih
        | row _ up _ ih => exact ih.trans up.symm
      | load _ _ _ _ _ takes raised still =>
        rcases takes.what with ⟨none_,_,_⟩ | ⟨row,symbols,_⟩
        · exact still none_
        · exact (raised row symbols).symm
    subst this
    exact ih rfl (v.step w one)

/-- What `settle` returns. -/
def Settled (t : Table) (s : State (σ := σ)) (d : bald_resolve_extract_drain.DrainState (σ := σ)) :
    core.result.Result Unit anyhow.Error × bald_resolve_extract_drain.DrainState (σ := σ) × Std.Usize × E → Prop
  | (.Ok _,d',h,_) => Steps members names m rename why (fun a _ b => a = b) t s t ⟨h,d'.chosen,d'.queue,d'.causes,d'.live⟩ ∧
      (d'.queue.val.length ≤ h.val ∨ Chosen.needs_restart d'.chosen = ok true) ∧
      d' = { d with queue := d'.queue, causes := d'.causes, live := d'.live, chosen := d'.chosen }
  | (.Err _,_) => True

theorem settle_exact {t : Table} {late} {W : State (σ := σ) → Prop} (v : Visits members names m rename why t late W) {MIN : Std.Usize} {par : bald_par.Par}
    (helps : SpeculateRun.Helps (σ := σ) members m) (neutral : DrainStep.Neutral (σ := σ) M members) {d : bald_resolve_extract_drain.DrainState (σ := σ)} (table : d.lazy = t) {head : Std.Usize} {e : E} {y}
    (w : W ⟨head,d.chosen,d.queue,d.causes,d.live⟩)
    (run : bald_resolve_extract_drain.settle MIN members names extract par m rename why d head e = ok y) :
    Settled members names m rename why t ⟨head,d.chosen,d.queue,d.causes,d.live⟩ d y := by
  subst table
  unfold bald_resolve_extract_drain.settle at run
  obtain ⟨o1,o2⟩ := v.order w
  replace run := bound run
  obtain ⟨b,h1,run⟩ := run
  cases ok_inj (o1.symm.trans h1)
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run
  obtain ⟨b,h2,run⟩ := run
  cases ok_inj (o2.symm.trans h2)
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run
  obtain ⟨⟨r,q,cs,f,c,h,e'⟩,looped,run⟩ := run
  have got := loop_exact members names extract m rename why (s := ⟨head,d.chosen,d.queue,d.causes,d.live⟩) helps neutral
    (fun s' g => v.plain (v.steps members names m rename why g rfl w)) looped
  cases ok_inj run
  cases r with
  | Err _ => trivial
  | Ok _ => exact ⟨got.1,got.2,rfl⟩
#print axioms settle_exact

theorem next_item {T : Type} {it it' : alloc.vec.into_iter.IntoIter T} {o} (run : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    match o with | none => it.val = [] | some x => it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run
  · rename_i h
    cases ok_inj run
    exact h
  · rename_i h
    cases ok_inj run
    simpa using h

/-- What the loop over the late references returns: all of them were decided, unless a restart was asked for. -/
def Decided (t : Table) (s : State (σ := σ)) (late : List Entry) :
    core.result.Result Unit anyhow.Error × alloc.vec.Vec Entry × Causes × Slice Bool × Chosen (σ := σ) → Prop
  | (.Ok _,q,cs,f,c) => (s.queue.val.length ≤ s.head.val ∧ ∃ s' : State (σ := σ), Lates members names m rename why (fun a _ b => a = b) t s late t s' ∧ s'.queue.val.length ≤ s'.head.val ∧
      s'.queue = q ∧ s'.causes = cs ∧ s'.flags = f) ∨ Chosen.needs_restart c = ok true
  | (.Err _,_) => True

theorem late_exact {t : Table} {late : List Entry} {W : State (σ := σ) → Prop} (v : Visits members names m rename why t late W) {MIN : Std.Usize} {par : bald_par.Par}
    (helps : SpeculateRun.Helps (σ := σ) members m) (neutral : DrainStep.Neutral (σ := σ) M members) {pool defs lists} {s : State (σ := σ)} {e : E} {iter} {y}
    (items : iter.val.map Prod.fst = late) (w : W s) (over : s.queue.val.length ≤ s.head.val ∨ Chosen.needs_restart s.chosen = ok true)
    (run : bald_resolve_extract_drain.drain_with_threshold_loop MIN members names extract iter par m rename why e t pool defs lists s.queue s.causes s.flags s.chosen s.head = ok y) :
    Decided members names m rename why t s late y := by
  unfold bald_resolve_extract_drain.drain_with_threshold_loop at run
  refine PartialLoop.returns (inv := fun x : _ × E × _ × _ × _ × _ × _ => W ⟨x.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1⟩ ∧
      (Chosen.needs_restart x.2.2.2.2.2.1 = ok true ∨ x.2.2.1.val.length ≤ x.2.2.2.2.2.2.val ∧ s.queue.val.length ≤ s.head.val ∧ ∃ done, done ++ x.1.val.map Prod.fst = late ∧
        Lates members names m rename why (fun a _ b => a = b) t s done t ⟨x.2.2.2.2.2.2,x.2.2.2.2.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1⟩))
    (post := Decided members names m rename why t s late) ?_ ⟨w,over.symm.imp id fun over => ⟨over,over,[],items,.nil⟩⟩ run
  clear run over w items
  rintro ⟨it,e,q,cs,f,c,h⟩ r ⟨w,state⟩ one
  dsimp only at w state one
  unfold bald_resolve_extract_drain.drain_with_threshold_loop.body at one
  replace one := bound one
  obtain ⟨⟨o,it'⟩,next,one⟩ := one
  have item := next_item next
  cases o with
  | none =>
    dsimp only at one item
    replace one := bound one
    obtain ⟨b,again,one⟩ := one
    cases b with
    | true =>
      cases ok_inj one
      exact .inr again
    | false =>
      simp only [Bool.false_eq_true,ite_false] at one
      obtain ⟨over,over0,done,items,here⟩ := state.resolve_left (by rw [again]; intro h; cases ok_inj h)
      have all : done = late := by rw [← items,item]; simp
      subst all
      replace one := bound one
      obtain ⟨c1,_,one⟩ := one
      cases ok_inj one
      exact .inl ⟨over0,_,here,over,rfl,rfl,rfl⟩
  | some p =>
    obtain ⟨x,cause⟩ := p
    dsimp only at one item
    replace one := bound one
    obtain ⟨b,again,one⟩ := one
    cases b with
    | true =>
      cases ok_inj one
      exact .inr again
    | false =>
      simp only [Bool.false_eq_true,ite_false] at one
      obtain ⟨over,over0,done,items,here⟩ := state.resolve_left (by rw [again]; intro h; cases ok_inj h)
      have split_ : (done ++ [x]) ++ it'.val.map Prod.fst = late := by rw [← items,item]; simp
      have mem : x ∈ late := by rw [← split_]; simp
      replace one := bound one
      obtain ⟨b1,settled,one⟩ := one
      have settled : x.settled t = ok b1 := settled
      cases b1 with
      | true =>
        have : r = .cont (it',e,q,cs,f,c,h) := by
          simp only [ite_true] at one
          split at one
          · replace one := bound one
            obtain ⟨_,_,one⟩ := one
            exact (ok_inj one).symm
          · exact (ok_inj one).symm
        subst this
        exact ⟨w,.inr ⟨over,over0,_,split_,here.trans _ _ _ _ _ _ (.drop (.inl settled) .nil)⟩⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false] at one
        replace one := bound one
        obtain ⟨i,target,one⟩ := one
        have target : x.target = ok i := target
        replace one := bound one
        obtain ⟨b2,flag,one⟩ := one
        have flag : f.val[i.val]? = some b2 := by
          unfold Slice.index_usize at flag
          split at flag
          · simp at flag
          · rename_i found
            exact (show f.val[i.val]? = _ from found).trans (congrArg some (ok_inj flag))
        cases b2 with
        | true =>
          cases ok_inj one
          exact ⟨w,.inr ⟨over,over0,_,split_,here.trans _ _ _ _ _ _ (.drop (.inr ⟨settled,i,target,flag⟩) .nil)⟩⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at one
          replace one := bound one
          obtain ⟨q1,push,one⟩ := one
          have push : q1.val = q.val ++ [x] := push_val push
          replace one := bound one
          obtain ⟨cs1,_,one⟩ := one
          replace one := bound one
          obtain ⟨⟨r1,d,h1,e1⟩,settle_,one⟩ := one
          have w1 := v.push (causes := cs1) w mem push
          have got := settle_exact members names extract m rename why v helps neutral
            (d := ⟨t,q1,cs1,f,c,pool,defs,lists⟩) rfl w1 settle_
          replace one := bound one
          obtain ⟨cf,hc,one⟩ := one
          cases r1 with
          | Err z =>
            cases ok_inj hc
            replace one := bound one
            obtain ⟨r2,hr,one⟩ := one
            cases ok_inj one
            replace hr := bound hr
            obtain ⟨_,_,hr⟩ := hr
            cases ok_inj hr
            trivial
          | Ok _ =>
            cases ok_inj hc
            cases ok_inj one
            obtain ⟨steps,end_,_⟩ := got
            have w2 := v.steps members names m rename why steps rfl w1
            exact ⟨w2,end_.symm.imp id fun end_ => ⟨end_,over0,_,split_,here.trans _ _ _ _ _ _ (.serve (i := i) settled target flag push steps end_ .nil)⟩⟩
#print axioms late_exact

/-- What the drain returns, from a queue whose late references are `late`. `s` is the state in which it starts. -/
def Drained (t : Table) (s : State (σ := σ)) (late : List Entry) :
    core.result.Result Unit anyhow.Error × bald_resolve_extract_drain.DrainState (σ := σ) → Prop
  | (.Ok _,d) => (∃ s1 s2 : State (σ := σ), Steps members names m rename why (fun a _ b => a = b) t s t s1 ∧ s1.queue.val.length ≤ s1.head.val ∧
      Lates members names m rename why (fun a _ b => a = b) t s1 late t s2 ∧ s2.queue.val.length ≤ s2.head.val ∧ s2.flags = d.live) ∨
      Chosen.needs_restart d.chosen = ok true
  | (.Err _,_) => True

/-- **The whole drain.** It serves the references that are not late, and then decides the late ones, unless it fails or asks for a
restart. -/
theorem whole_exact {t : Table} {MIN : Std.Usize} {par : bald_par.Par} (helps : SpeculateRun.Helps (σ := σ) members m) (neutral : DrainStep.Neutral (σ := σ) M members)
    {d : bald_resolve_extract_drain.DrainState (σ := σ)} (table : d.lazy = t) {e : E} {y}
    (order : Chosen.in_order d.chosen = ok false ∧ Chosen.lld_order d.chosen = ok false)
    (run : bald_resolve_extract_drain.drain_with_threshold MIN members names extract par m rename why d e = ok y) :
    ∃ chosen, ∃ queue : alloc.vec.Vec Entry, ∃ causes, Chosen.start_drain d.chosen queue.len = ok chosen ∧ queue.val = d.queue.val.filter (!·.after_provider) ∧
      ∀ W, Visits members names m rename why t (d.queue.val.filter (·.after_provider)) W → W ⟨0#usize,chosen,queue,causes,d.live⟩ →
        Drained members names m rename why t ⟨0#usize,chosen,queue,causes,d.live⟩ (d.queue.val.filter (·.after_provider)) y := by
  subst table
  unfold bald_resolve_extract_drain.drain_with_threshold at run
  replace run := bound run
  obtain ⟨b,h1,run⟩ := run
  cases ok_inj (order.2.symm.trans h1)
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run
  obtain ⟨⟨queue,causes,late⟩,parts,run⟩ := run
  replace parts := bound parts
  obtain ⟨b,h2,parts⟩ := parts
  cases ok_inj (order.1.symm.trans h2)
  replace parts := bound parts
  obtain ⟨⟨late',causes',queue'⟩,taken,parts⟩ := parts
  cases ok_inj parts
  obtain ⟨kept,gone⟩ := LateRefs.split_exact taken
  replace run := bound run
  obtain ⟨chosen,begun,run⟩ := run
  refine ⟨chosen,queue,causes,begun,kept,fun W v w => ?_⟩
  replace run := bound run
  obtain ⟨⟨r,d1,h,e1⟩,settle_,run⟩ := run
  have got := settle_exact members names extract m rename why v helps neutral (d := { d with queue := queue, causes := causes, chosen := chosen }) rfl w settle_
  replace run := bound run
  obtain ⟨cf,hc,run⟩ := run
  cases r with
  | Err z =>
    cases ok_inj hc
    replace run := bound run
    obtain ⟨r2,hr,run⟩ := run
    cases ok_inj run
    replace hr := bound hr
    obtain ⟨_,_,hr⟩ := hr
    cases ok_inj hr
    trivial
  | Ok _ =>
    cases ok_inj hc
    obtain ⟨steps,end_,_⟩ := got
    replace run := bound run
    obtain ⟨iter,into,run⟩ := run
    cases ok_inj (show ok late = ok iter from into)
    replace run := bound run
    obtain ⟨⟨r1,q,cs,f,c⟩,looped,run⟩ := run
    have w1 := v.steps members names m rename why steps rfl w
    have got := late_exact members names extract m rename why v helps neutral (s := ⟨h,d1.chosen,d1.queue,d1.causes,d1.live⟩) gone w1 end_ looped
    cases ok_inj run
    cases r1 with
    | Err _ => trivial
    | Ok _ =>
      rcases got with ⟨over1,s2,lates,over,_,_,flags⟩ | again
      · exact .inl ⟨_,s2,steps,over1,lates,over,flags⟩
      · exact .inr again
#print axioms whole_exact
end
end LateLoop
