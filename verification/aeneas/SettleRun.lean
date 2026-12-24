import DrainStep
import PartialLoop

/-! The loop of the drain, on the Rust that ships. `settle` serves the entries of the queue in order until it reaches the end, or
until `Chosen` asks for a restart. Long queues go to `speculate`, which is only assumed to do the same (`Same`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace SettleRun
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun AppendRows
open SeedNeeds (Table Entry)
open ServeStep (Member Takes)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the loop changes. -/
structure State where
  head : Std.Usize
  chosen : Chosen (σ := σ)
  queue : alloc.vec.Vec Entry
  causes : Causes
  flags : Slice Bool

section
variable {M R E : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)
  (m : M) (rename : R) (why : Bool) (raise : Table → Member → Table → Prop)

/-- Two states of the claims that no later decision tells apart. The rest of `Chosen` is for messages and for the ordered drains. -/
structure Alike (c d : Chosen (σ := σ)) : Prop where
  claims : ∀ n, ClaimStep.got d n = ClaimStep.got c n
  contested : d.contested = c.contested
  order : d.order = c.order

/-- One entry is served. `other` allows any change to what is kept for messages. `raise` says which table the drain sees after the names of a member are raised. In Rust that is the same
table with other bytes. In the translation it is the same value, because the bytes are atomics. -/
inductive Step : Table → State (σ := σ) → Table → State (σ := σ) → Prop
  | idle {t s q} {h : Std.Usize} : s.queue.val[s.head.val]? = some q → q.upgrade_common = false → h.val = s.head.val + 1 → q.wanted t s.flags = ok none →
      Step t s t { s with head := h }
  | refuse {t s q admitted} {h i : Std.Usize} : s.queue.val[s.head.val]? = some q → q.upgrade_common = false → h.val = s.head.val + 1 → q.wanted t s.flags = ok (some i) →
      Chosen.admits s.chosen t q i = ok (false,admitted) → Step t s t { s with head := h, chosen := admitted }
  | load {t s q admitted later after causes' queue' flags'} {h i : Std.Usize} : s.queue.val[s.head.val]? = some q → q.upgrade_common = false → h.val = s.head.val + 1 →
      q.wanted t s.flags = ok (some i) → Chosen.admits s.chosen t q i = ok (true,admitted) →
      Takes members names t later m rename why q i s.queue s.causes s.head s.flags admitted (.Ok (some i)) after causes' queue' flags' →
      (∀ row, members.call m i = ok (some row) → raise t row later) → (members.call m i = ok none → later = t) → Step t s later ⟨h,after,queue',causes',flags'⟩
  | other {t s chosen causes} : Alike s.chosen chosen → Step t s t { s with chosen := chosen, causes := causes }

/-- Entries are served one after the other. -/
inductive Steps : Table → State (σ := σ) → Table → State (σ := σ) → Prop
  | nil {t s} : Steps t s t s
  | cons {t s t1 s1 t2 s2} : Step members names m rename why raise t s t1 s1 → Steps t1 s1 t2 s2 → Steps t s t2 s2

theorem Steps.trans {t s t1 s1 t2 s2} (h : Steps (σ := σ) members names m rename why raise t s t1 s1) (g : Steps members names m rename why raise t1 s1 t2 s2) :
    Steps members names m rename why raise t s t2 s2 := by
  induction h with
  | nil => exact g
  | cons one _ ih => exact .cons one (ih g)

theorem Steps.snoc {t s t1 s1 t2 s2} (h : Steps (σ := σ) members names m rename why raise t s t1 s1) (g : Step members names m rename why raise t1 s1 t2 s2) :
    Steps members names m rename why raise t s t2 s2 := h.trans _ _ _ _ _ _ (.cons g .nil)

/-- The next position, with or without overflow checks. -/
theorem next_val {q : alloc.vec.Vec Entry} {e : Entry} {x y : Std.Usize} (here : q.val[x.val]? = some e)
    (h : x + 1#usize = ok y ∨ lift (Std.Usize.wrapping_add x 1#usize) = ok y) : y.val = x.val + 1 := by
  have lt := (List.getElem?_eq_some_iff.1 here).1
  have le := q.property
  obtain ⟨z,checked,wraps,v⟩ := Straight.plusSize x 1#usize (by scalar_tac)
  rcases h with h | h
  · cases ok_inj (checked.symm.trans h); exact v
  · cases ok_inj (show ok _ = ok y from h); rw [wraps]; exact v

/-- One pass of the inner loop. -/
theorem pass_exact {t : Table} {stop : Std.Usize} {s : State (σ := σ)} {e : E} {r} (plain : ∀ q ∈ s.queue.val, q.upgrade_common = false)
    (run : bald_resolve_extract_drain.settle_loop0_loop0.body members names extract m rename why t stop s.head e s.chosen s.queue s.causes s.flags = ok r) :
    match r with
    | .cont (h,_,c,q,cs,f) => Step members names m rename why (fun a _ b => a = b) t s t ⟨h,c,q,cs,f⟩
    | .done (h,_,c,q,cs,f,none) => s = ⟨h,c,q,cs,f⟩ ∧ (stop.val ≤ h.val ∨ Chosen.needs_restart c = ok true)
    | .done (_,_,_,_,_,_,some x) => ∃ y, x = .Err y := by
  unfold bald_resolve_extract_drain.settle_loop0_loop0.body at run
  split at run
  · replace run := bound run
    obtain ⟨b,again,run⟩ := run
    cases b with
    | true =>
      cases ok_inj run
      exact ⟨rfl,.inr again⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      replace run := bound run
      obtain ⟨y,step,run⟩ := run
      have inside : ∃ q, s.queue.val[s.head.val]? = some q := by
        have x := step
        unfold bald_resolve_extract_drain.serial_step at x
        simp only [Bool.false_eq_true,ite_false,not_false_eq_true,ite_true] at x
        replace x := bound x
        obtain ⟨_,_,x⟩ := x
        replace x := bound x
        obtain ⟨q',hq,_⟩ := x
        exact ⟨q',PartialLoop.got q' hq⟩
      obtain ⟨q,at_⟩ := inside
      have flat := plain q (List.mem_of_getElem? at_)
      obtain ⟨w,wants,what⟩ := ServeStep.step_exact members names extract at_ flat step
      cases w with
      | none =>
        cases what
        replace run := bound run
        obtain ⟨cf,hc,run⟩ := run
        cases ok_inj hc
        replace run := bound run
        obtain ⟨h,hh,run⟩ := run
        cases ok_inj run
        exact .idle at_ flat (next_val at_ (by first | exact .inl hh | exact .inr hh)) wants
      | some i =>
        obtain ⟨b,admitted,admits,what⟩ := what
        cases b with
        | false =>
          simp only [Bool.false_eq_true,ite_false] at what
          cases what
          replace run := bound run
          obtain ⟨cf,hc,run⟩ := run
          cases ok_inj hc
          replace run := bound run
          obtain ⟨h,hh,run⟩ := run
          cases ok_inj run
          exact .refuse at_ flat (next_val at_ (by first | exact .inl hh | exact .inr hh)) wants admits
        | true =>
          simp only [ite_true] at what
          obtain ⟨res,after,causes',queue',flags',e',rfl,takes⟩ := what
          replace run := bound run
          obtain ⟨cf,hc,run⟩ := run
          cases res with
          | Err x =>
            cases ok_inj hc
            replace run := bound run
            obtain ⟨r1,hr,run⟩ := run
            cases ok_inj run
            replace hr := bound hr
            obtain ⟨_,_,hr⟩ := hr
            cases ok_inj hr
            exact ⟨_,rfl⟩
          | Ok v =>
            cases ok_inj hc
            replace run := bound run
            obtain ⟨h,hh,run⟩ := run
            cases ok_inj run
            have : v = some i := by
              rcases takes.what with ⟨_,h,_⟩ | ⟨_,_,_,_,_,_,_,raised,_,_,_,_,h⟩
              · cases h; rfl
              · cases raised with
                | Err _ => obtain ⟨_,h⟩ := h; cases h
                | Ok _ =>
                  obtain ⟨_,_,r,_,_,_,h⟩ := h
                  cases r with
                  | Ok _ => cases h; rfl
                  | Err _ => obtain ⟨_,h⟩ := h; cases h
            subst this
            exact .load at_ flat (next_val at_ (by first | exact .inl hh | exact .inr hh)) wants admits takes (fun _ _ => rfl) fun _ => rfl
  · rename_i over
    cases ok_inj run
    exact ⟨rfl,.inl (by simpa using over)⟩
#print axioms pass_exact

/-- What the inner loop returns. -/
def Inner (t : Table) (s : State (σ := σ)) (stop : Std.Usize) :
    Std.Usize × E × Chosen (σ := σ) × alloc.vec.Vec Entry × Causes × Slice Bool × Option (core.result.Result Unit anyhow.Error) → Prop
  | (h,_,c,q,cs,f,none) => Steps members names m rename why (fun a _ b => a = b) t s t ⟨h,c,q,cs,f⟩ ∧ (stop.val ≤ h.val ∨ Chosen.needs_restart c = ok true)
  | (_,_,_,_,_,_,some x) => ∃ z, x = .Err z

/-- What the outer loop returns. -/
def Outer (t : Table) (s : State (σ := σ)) :
    core.result.Result Unit anyhow.Error × alloc.vec.Vec Entry × Causes × Slice Bool × Chosen (σ := σ) × Std.Usize × E → Prop
  | (.Ok _,q,cs,f,c,h,_) => Steps members names m rename why (fun a _ b => a = b) t s t ⟨h,c,q,cs,f⟩ ∧ (q.val.length ≤ h.val ∨ Chosen.needs_restart c = ok true)
  | (.Err _,_) => True

/-- The inner loop, from any state. -/
theorem inner_exact {t : Table} {stop : Std.Usize} {s : State (σ := σ)} {e : E} {y}
    (plain : ∀ s', Steps members names m rename why (fun a _ b => a = b) t s t s' → ∀ q ∈ s'.queue.val, q.upgrade_common = false)
    (run : bald_resolve_extract_drain.settle_loop0_loop0 members names extract m rename why s.head e t s.chosen s.queue s.causes s.flags stop = ok y) :
    Inner members names m rename why t s stop y := by
  unfold bald_resolve_extract_drain.settle_loop0_loop0 at run
  refine PartialLoop.returns (inv := fun x => Steps members names m rename why (fun a _ b => a = b) t s t ⟨x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩)
    (post := Inner members names m rename why t s stop) ?_ .nil run
  rintro ⟨h,e,c,q,cs,f⟩ r here one
  have got := pass_exact members names extract m rename why (s := ⟨h,c,q,cs,f⟩) (plain _ here) one
  rcases r with ⟨h',e',c',q',cs',f'⟩ | ⟨h',e',c',q',cs',f',x⟩
  · exact here.snoc _ _ _ _ _ _ got
  · cases x with
    | some x => exact got
    | none =>
      obtain ⟨same,over⟩ := got
      cases same
      exact ⟨here,over⟩

/-- What is assumed of `speculate`: the serial steps reach the state that it returns, but for what is kept for messages. This is false of
Rust where a member needs one that the same call loads after it: only the serial steps queue that reference. -/
def Same (par : bald_par.Par) (t : Table) : Prop := ∀ pool (s : State (σ := σ)) segment (e : E) h c cs q f e',
  bald_resolve_extract_speculate.speculate members names extract par pool t s.chosen m rename why s.queue s.causes s.flags segment e = ok (.Ok h,c,cs,q,f,e') →
    Steps members names m rename why (fun a _ b => a = b) t s t ⟨h,c,q,cs,f⟩

/-- The two copies of the inner loop are the same. -/
theorem twin : @bald_resolve_extract_drain.settle_loop0_loop1 σ _ _ M R E = bald_resolve_extract_drain.settle_loop0_loop0 := rfl

/-- **The loop of the drain serves the queue to its end**, or until a restart is asked for, unless it fails. -/
theorem loop_exact {MIN : Std.Usize} {par : bald_par.Par} {pool} {t : Table} {s : State (σ := σ)} {e : E} {y}
    (same : Same (σ := σ) members names extract m rename why par t)
    (plain : ∀ s', Steps members names m rename why (fun a _ b => a = b) t s t s' → ∀ q ∈ s'.queue.val, q.upgrade_common = false)
    (run : bald_resolve_extract_drain.settle_loop0 MIN members names extract par m rename why s.head e t s.chosen s.queue s.causes s.flags pool = ok y) :
    Outer members names m rename why t s y := by
  unfold bald_resolve_extract_drain.settle_loop0 at run
  refine PartialLoop.returns (inv := fun x => Steps members names m rename why (fun a _ b => a = b) t s t ⟨x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩)
    (post := Outer members names m rename why t s) ?_ .nil run
  clear run
  rintro ⟨h,e,c,q,cs,f⟩ r here one
  dsimp only at here one
  unfold bald_resolve_extract_drain.settle_loop0.body at one
  rw [twin] at one
  dsimp only at one
  have serial : ∀ {stop : Std.Usize} {r : Aeneas.Std.ControlFlow (Std.Usize × E × Chosen (σ := σ) × alloc.vec.Vec Entry × Causes × Slice Bool)
      (core.result.Result Unit anyhow.Error × alloc.vec.Vec Entry × Causes × Slice Bool × Chosen (σ := σ) × Std.Usize × E)}, (do
      let (head1, on_extract1, chosen1, queue1, causes1, live1, o1) ← bald_resolve_extract_drain.settle_loop0_loop0 members names extract m rename why h e t c q cs f stop
      match o1 with
        | none => ok (.cont (head1, on_extract1, chosen1, queue1, causes1, live1))
        | some r => ok (.done (r, queue1, causes1, live1, chosen1, head1, on_extract1))) = ok r →
      match r with
      | .cont x => Steps members names m rename why (fun a _ b => a = b) t s t ⟨x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩
      | .done y => Outer members names m rename why t s y := by
    intro stop r run
    replace run := bound run
    obtain ⟨⟨h1,e1,c1,q1,cs1,f1,o1⟩,inner,run⟩ := run
    have got := inner_exact members names extract m rename why (s := ⟨h,c,q,cs,f⟩) (fun s' g => plain s' (here.trans _ _ _ _ _ _ g)) inner
    cases o1 with
    | none =>
      cases ok_inj run
      exact here.trans _ _ _ _ _ _ got.1
    | some x =>
      cases ok_inj run
      obtain ⟨z,rfl⟩ := got
      trivial
  split at one
  · replace one := bound one
    obtain ⟨b,again,one⟩ := one
    cases b with
    | true =>
      cases ok_inj one
      exact ⟨here,.inr again⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at one
      replace one := bound one
      obtain ⟨_,_,one⟩ := one
      replace one := bound one
      obtain ⟨_,_,one⟩ := one
      replace one := bound one
      obtain ⟨⟨o,_⟩,_,one⟩ := one
      replace one := bound one
      obtain ⟨segment,_,one⟩ := one
      replace one := bound one
      obtain ⟨reasons,_,one⟩ := one
      replace one := bound one
      obtain ⟨_,_,one⟩ := one
      replace one := bound one
      obtain ⟨_,_,one⟩ := one
      split at one
      · replace one := bound one
        obtain ⟨_,_,one⟩ := one
        replace one := bound one
        obtain ⟨_,_,one⟩ := one
        replace one := bound one
        obtain ⟨_,_,one⟩ := one
        have got := serial one
        cases r <;> exact got
      · split at one
        · replace one := bound one
          obtain ⟨_,_,one⟩ := one
          replace one := bound one
          obtain ⟨_,_,one⟩ := one
          replace one := bound one
          obtain ⟨_,_,one⟩ := one
          have got := serial one
          cases r <;> exact got
        · replace one := bound one
          obtain ⟨_,_,one⟩ := one
          replace one := bound one
          obtain ⟨_,_,one⟩ := one
          replace one := bound one
          obtain ⟨_,_,one⟩ := one
          replace one := bound one
          obtain ⟨⟨r1,c1,cs1,q1,f1,e1⟩,spec,one⟩ := one
          replace one := bound one
          obtain ⟨cf,hc,one⟩ := one
          cases r1 with
          | Err x =>
            cases ok_inj hc
            replace one := bound one
            obtain ⟨r2,hr,one⟩ := one
            cases ok_inj one
            replace hr := bound hr
            obtain ⟨_,_,hr⟩ := hr
            cases ok_inj hr
            trivial
          | Ok h1 =>
            cases ok_inj hc
            cases ok_inj one
            exact here.trans _ _ _ _ _ _ (same _ ⟨h,c,q,cs,f⟩ _ _ _ _ _ _ _ _ spec)
  · rename_i over
    cases ok_inj one
    exact ⟨here,.inl (by simpa [alloc.vec.Vec.len] using over)⟩
#print axioms loop_exact
end
end SettleRun
