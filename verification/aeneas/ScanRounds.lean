import ScanReplay

/-! The translated loop of `settle_in_scan_order` makes the rounds that `ScanReplay` describes. In Rust the table's bytes change through
atomics, which the translation doesn't show. So here the table is the same value in every round (`raise t row t`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
namespace ScanRounds
open ScanReplay
open AppendRows (bound ok_inj Causes)
open PartialLoop (Gives.loops)
open SeedNeeds (Table Entry)
open ServeStep (Member)
open ServeScan (listOf)
variable {σ : Type} [Foreign σ] [Calls σ]

section
variable {M R E : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)
  (lists : Lists (σ := σ)) (m : M) (rename : R) (definitions : Slice bald_resolve_extract_queue.ReadDefinition) (raise : Table → Member → Table → Prop)

theorem Rounds.snoc {t s t1 s1 t2 s2} (h : Rounds (σ := σ) members names lists m rename definitions raise t s t1 s1) (g : Round members names lists m rename definitions raise t1 s1 t2 s2) :
    Rounds members names lists m rename definitions raise t s t2 s2 := by
  induction h with
  | nil => exact .cons g .nil
  | cons one _ ih => exact .cons one (ih g)

/-- What the loop has between two rounds. -/
abbrev Loop (E : Type) := Std.Usize × E × Chosen (σ := σ) × alloc.vec.Vec Entry × Causes × Slice Bool × Scan (σ := σ)
def Loop.state {E : Type} (x : Loop (σ := σ) E) : State (σ := σ) := ⟨x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩

private theorem mut_slice {q : alloc.vec.Vec Entry} {s back} (h : lift (alloc.vec.Vec.deref_mut q) = ok (s,back)) :
    s.val = q.val ∧ ∀ x : Slice Entry, (back x).val = x.val := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj (show ok (alloc.vec.Vec.deref_mut q) = ok (s,back) from h))
  exact ⟨rfl,fun _ => rfl⟩

private theorem serve_inside {t : Table} {c : Chosen (σ := σ)} {why : Bool} {queue : alloc.vec.Vec Entry} {causes : Causes} {flags : Slice Bool} {i : Std.Usize} {e : E} {o p y}
    (run : bald_resolve_extract_drain.serial_step false members names extract t c m rename why queue causes flags i e o p = ok y) : ∃ q, queue.val[i.val]? = some q := by
  unfold bald_resolve_extract_drain.serial_step at run
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨q,hq,_⟩ := bound run
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize] at hq
  split at hq
  · simp at hq
  · rename_i found
    exact ⟨_,found⟩

theorem body_round {t : Table} {x : Loop (σ := σ) E} {r}
    (plain : ∀ {v k i s1 q}, Turn members m definitions t x.state v k i true s1 → s1.queue.val[i.val]? = some q → q.upgrade_common = false)
    (fits : ∀ i defs refs, listOf lists i = ok (some (defs,refs)) → ScanAppend.Fits t refs) (still : ∀ row, raise t row t)
    (run : bald_resolve_extract_drain.settle_in_scan_order_loop.body members names extract m rename t definitions lists
      x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = ok r) :
    match r with
    | .cont y => Round members names lists m rename definitions raise t x.state t (Loop.state y)
    | .done y => y.1 = .Ok () → y.2.2.2.1 = x.state.flags ∧ ∃ u, x.state.scan.pending.pop = ok (none,u) := by
  obtain ⟨head,e,chosen,queue,causes,flags,scan⟩ := x
  unfold Loop.state at *
  dsimp only at *
  unfold bald_resolve_extract_drain.settle_in_scan_order_loop.body at run
  obtain ⟨⟨o,w⟩,pop,run⟩ := bound run
  cases o with
  | none =>
    obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    cases ok_inj run
    exact fun _ => ⟨rfl,w,pop⟩
  | some turn =>
    obtain ⟨v,k,i⟩ := turn
    simp only [uncurry] at run
    obtain ⟨⟨s,back⟩,h1,run⟩ := bound run
    obtain ⟨e1,e2⟩ := mut_slice h1
    obtain ⟨⟨b,c1,s2,scan1⟩,turn_,run⟩ := bound run
    have took : Turn members m definitions t ⟨head,chosen,queue,causes,flags,scan⟩ v k i b ⟨head,c1,back s2,causes,flags,scan1⟩ :=
      ⟨⟨w,s,s2,pop,e1,e2 s2,turn_⟩,rfl,rfl,rfl⟩
    cases b with
    | false => cases ok_inj run; exact .over took
    | true =>
      obtain ⟨⟨res,c2,causes1,queue2,flags1,e1',o1⟩,serve,run⟩ := bound run
      have inside : ∃ q, (back s2).val[i.val]? = some q := serve_inside members names extract m rename serve
      obtain ⟨q,at_⟩ := inside
      obtain ⟨want,wants,what⟩ := ServeScan.scan_exact members names extract at_ (plain took at_) fits serve
      cases want with
      | none =>
        cases what
        obtain ⟨cf,hc,run⟩ := bound run
        cases ok_inj hc
        cases ok_inj run
        exact .idle took at_ wants
      | some j =>
        obtain ⟨b,admitted,admits,what⟩ := what
        cases b with
        | false =>
          rw [ite_eq_right (by decide)] at what
          cases what
          obtain ⟨cf,hc,run⟩ := bound run
          cases ok_inj hc
          cases ok_inj run
          exact .refuse took at_ wants admits
        | true =>
          rw [ite_eq_left rfl] at what
          obtain ⟨res',after,causes',queue',flags',e2',seen',eq,takes⟩ := what
          cases eq
          cases res with
          | Err x =>
            obtain ⟨cf,hc,run⟩ := bound run
            cases ok_inj hc
            obtain ⟨r1,hr,run⟩ := bound run
            obtain ⟨_,_,hr⟩ := bound hr
            cases ok_inj hr
            cases ok_inj run
            exact fun h => by cases h
          | Ok val =>
            have is : val = some j := by
              rcases takes.what with ⟨_,h,_⟩ | ⟨_,_,_,_,_,_,_,_,_,raised,_,_,_,_,_,_,_,rest⟩
              · cases h; rfl
              · cases raised with
                | Err _ => obtain ⟨_,h⟩ := rest; cases h
                | Ok _ =>
                  obtain ⟨_,r,_,_,_,_,_,_,_,_,h⟩ := rest
                  cases r with
                  | Ok _ => cases h; rfl
                  | Err _ => obtain ⟨_,h⟩ := h; cases h
            subst is
            obtain ⟨cf,hc,run⟩ := bound run
            cases ok_inj hc
            dsimp only at run
            obtain ⟨⟨c3,scan2⟩,note,run⟩ := bound run
            obtain ⟨⟨s3,back1⟩,h3,run⟩ := bound run
            obtain ⟨e3,e4⟩ := mut_slice h3
            obtain ⟨⟨s4,scan3⟩,moves,run⟩ := bound run
            cases ok_inj run
            exact .load took at_ wants admits takes (fun row _ => still row) note e3 moves (e4 s4) (by simp) rfl rfl rfl

/-- **The loop.** If it returns without an error, it has made rounds until nothing waited. -/
theorem loop_rounds {t : Table} {s : State (σ := σ)} {e : E} {y}
    (plain : ∀ {s0 v k i s1 q}, Rounds members names lists m rename definitions raise t s t s0 → Turn members m definitions t s0 v k i true s1 →
      s1.queue.val[i.val]? = some q → q.upgrade_common = false)
    (fits : ∀ i defs refs, listOf lists i = ok (some (defs,refs)) → ScanAppend.Fits t refs) (still : ∀ row, raise t row t)
    (run : bald_resolve_extract_drain.settle_in_scan_order_loop members names extract m rename s.head e t definitions lists s.chosen s.queue s.causes s.flags s.scan = ok y)
    (fine : y.1 = .Ok ()) :
    ∃ s', Rounds members names lists m rename definitions raise t s t s' ∧ s'.flags = y.2.2.2.1 ∧ ∃ u, s'.scan.pending.pop = ok (none,u) := by
  unfold bald_resolve_extract_drain.settle_in_scan_order_loop at run
  refine Gives.loops (fun x : Loop (σ := σ) E => Rounds members names lists m rename definitions raise t s t x.state)
    (post := fun y => y.1 = .Ok () → ∃ s', Rounds members names lists m rename definitions raise t s t s' ∧ s'.flags = y.2.2.2.1 ∧ ∃ u, s'.scan.pending.pop = ok (none,u))
    ?_ .nil _ run fine
  intro x sofar r step
  have one := body_round members names extract lists m rename definitions raise (fun turn at_ => plain sofar turn at_) fits still step
  cases r with
  | cont y => exact Rounds.snoc members names lists m rename definitions raise sofar one
  | done y => exact fun h => ⟨_,sofar,(one h).1.symm,(one h).2⟩
end
#print axioms body_round
#print axioms loop_rounds
end ScanRounds
