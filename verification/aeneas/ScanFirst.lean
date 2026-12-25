import ScanWait
import ScanListed

/-! The first turn of the references that wait when the scan starts: `wait_for_first_visits` gives each one
the next visit of its member after the file that made it was read. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_resolve_extract_pipeline bald_resolve_extract_waiting.scan
open ScanVisits PartialLoop ScanWait
set_option linter.unusedSimpArgs false
namespace ScanFirst
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Chosen := bald_resolve_extract_chosen.Chosen (σ := σ)
abbrev Cause := Slice Std.U8 × bald_resolve_extract_types.WhyReferrer

section
variable (t : bald_resolve_lazy_table.LazyTable) (c : Chosen (σ := σ)) (causes : Slice Cause)

/-- The visit in which the file with this reference was read. -/
def source (position : Std.Usize) : Result Visit := do
  let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Cause) causes position
  let script ← core.option.Option.and_then
    bald_resolve_extract_drain.wait_for_first_visits.closure.Insts.CoreOpsFunctionFnOnceTupleShared9PairShared10SliceU8WhyReferrerOptionVisit o (c,t)
  core.option.Option.unwrap_or_else bald_resolve_extract_drain.wait_for_first_visits.closure_1.Insts.CoreOpsFunctionFnOnceTupleVisit script (causes,position,c)

/-- The first turn of one reference. -/
def first (position : Std.Usize) (q : Entry) : Result Row := do
  let from_ ← source t c causes position
  let target ← q.target
  let next ← t.order.next_visit target from_
  ok (q,next,0#u32)

theorem first_exact {queue : Slice Entry} {live : Slice Bool} {scan scan' : bald_resolve_extract_drain.Scan (σ := σ)} {head : Std.Usize}
    (run : bald_resolve_extract_drain.wait_for_first_visits t c queue causes live scan head = ok scan') :
    ∃ rows : List Row, List.Forall₂ (fun p r => ∃ i : Std.Usize, i.val = p.2 ∧ first t c causes i p.1 = ok r) ((queue.val.drop head.val).zipIdx head.val) rows ∧
      Queued (σ := σ) live head.val scan.pending rows scan'.pending := by
  unfold bald_resolve_extract_drain.wait_for_first_visits at run
  obtain ⟨s,h1,run⟩ := bound run
  obtain ⟨inside,es⟩ : head.val ≤ queue.val.length ∧ s.val = queue.val.drop head.val := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _ at h1
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h1
    split at h1
    · rename_i h
      cases ok_inj h1
      exact ⟨by simpa using h,by simp⟩
    · simp at h1
  obtain ⟨i,h2,run⟩ := bound run
  cases ok_inj (show ok (⟨s,0⟩ : core.slice.iter.Iter Entry) = ok i from h2)
  obtain ⟨en,h3,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨s,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Entry)) = ok en from h3)
  have len : head.val + s.val.length = queue.val.length := by rw [es,List.length_drop]; omega
  have most : queue.val.length ≤ Usize.max := queue.property
  unfold bald_resolve_extract_drain.wait_for_first_visits_loop at run
  rw [← es]
  refine Gives.loops (fun st => ∃ (k : Nat) (n : Std.Usize) (rows : List Row), st.1 = ⟨⟨s,k⟩,n⟩ ∧ n.val = k ∧ k ≤ s.val.length ∧ rows.length = k ∧
      List.Forall₂ (fun p r => ∃ i : Std.Usize, i.val = p.2 ∧ first t c causes i p.1 = ok r) ((s.val.take k).zipIdx head.val) rows ∧
      Queued (σ := σ) live head.val scan.pending rows st.2.pending)
    (post := fun z => ∃ rows : List Row, List.Forall₂ (fun p r => ∃ i : Std.Usize, i.val = p.2 ∧ first t c causes i p.1 = ok r) (s.val.zipIdx head.val) rows ∧
      Queued (σ := σ) live head.val scan.pending rows z.pending)
    ?_ ⟨0,_,[],rfl,rfl,Nat.zero_le _,rfl,by simp,.nil⟩ _ run
  rintro ⟨_,now⟩ ⟨k,n,rows,rfl,en,le,size,each,queued⟩ res step
  dsimp only at queued step
  unfold bald_resolve_extract_drain.wait_for_first_visits_loop.body at step
  obtain ⟨⟨o,it⟩,next,step⟩ := bound step
  have next := ScanListed.one_next next
  cases found : s.val[k]? with
  | none =>
    rw [found] at next
    dsimp only at next
    subst next
    cases ok_inj step
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp found)] at each
    exact ⟨rows,each,queued⟩
  | some q =>
    rw [found] at next
    obtain ⟨n',eq,en'⟩ := next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have lt := (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨i,at1,at2,ei⟩ := Straight.plusSize head n (by omega)
    simp only [uncurry,at1,at2,lift,bind_ok] at step
    obtain ⟨cause,h4,step⟩ := bound step
    obtain ⟨script,h5,step⟩ := bound step
    obtain ⟨from_,h6,step⟩ := bound step
    obtain ⟨target,h7,step⟩ := bound step
    obtain ⟨order,h8,step⟩ := bound step
    cases ok_inj (show ok t.order = ok order from h8)
    obtain ⟨u,h9,step⟩ := bound step
    obtain ⟨⟨w,bs⟩,h10,step⟩ := bound step
    cases ok_inj step
    have made : first t c causes i q = ok (q,u,0#u32) := by
      have from_exact : source t c causes i = ok from_ := by
        unfold source
        rw [h4,bind_ok]
        exact (congrArg (· >>= _) h5).trans ((bind_ok _ _).trans h6)
      unfold first
      rw [from_exact,bind_ok]
      change q.target = ok target at h7
      rw [h7,bind_ok,h9,bind_ok]
    refine ⟨k+1,n',rows ++ [(q,u,0#u32)],rfl,by omega,lt,by simp [size],?_,.snoc queued h7 (by omega) h10⟩
    rw [List.take_add_one,found,List.zipIdx_append]
    refine List.rel_append each (.cons ⟨i,?_,made⟩ .nil)
    rw [List.length_take]
    omega

/-- The names of the visit stay. -/
theorem first_names {queue : Slice Entry} {live : Slice Bool} {scan scan' : bald_resolve_extract_drain.Scan (σ := σ)} {head : Std.Usize}
    (run : bald_resolve_extract_drain.wait_for_first_visits t c queue causes live scan head = ok scan') : scan'.defined = scan.defined := by
  unfold bald_resolve_extract_drain.wait_for_first_visits at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  unfold bald_resolve_extract_drain.wait_for_first_visits_loop at run
  refine Gives.loops (fun st => st.2.defined = scan.defined) (post := fun z => z.defined = scan.defined) ?_ rfl _ run
  rintro ⟨it,now⟩ same res step
  dsimp only at same step
  unfold bald_resolve_extract_drain.wait_for_first_visits_loop.body at step
  obtain ⟨⟨o,_⟩,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact same
  | some p =>
    simp only [uncurry] at step
    repeat (obtain ⟨_,_,step⟩ := bound step)
    cases ok_inj step; exact same
end

/-- Without a linker script, a reference from the command starts before every visit, and one from a file starts at the visit
that is noted for this file. -/
theorem source_exact {t : bald_resolve_lazy_table.LazyTable} {c : Chosen (σ := σ)} {causes : Slice Cause} {i : Std.Usize} {v : Visit}
    (plain : ∀ s o, bald_resolve_map_walk.MapWalk.script_source c.map_walk t s = ok o → o = none) (run : source t c causes i = ok v) :
    match causes.val[i.val]? with
    | some (_,.File f) => ∃ o, c.visits = ok o ∧ match o with
        | some vs => ∃ k : Std.Usize, bald_input_types.FileId.index f = ok k ∧ vs.val[k.val]? = some v
        | none => v = ⟨0#u32,0#u32,0#u32⟩
    | _ => v = ⟨0#u32,0#u32,0#u32⟩ := by
  unfold source at run
  obtain ⟨o,g1,run⟩ := bound run
  have found : causes.val[i.val]? = o := by simpa [core.slice.Slice.get,core.slice.index.Usize.get] using ok_inj g1
  obtain ⟨script,h2,run⟩ := bound run
  have none_ : script = none := by
    cases o with
    | none => exact (ok_inj h2).symm
    | some p => exact plain p.1 script h2
  subst none_
  have ran : bald_resolve_extract_drain.wait_for_first_visits.closure_1.Insts.CoreOpsFunctionFnOnceTupleVisit.call_once (causes,i,c) () = ok v := run
  unfold bald_resolve_extract_drain.wait_for_first_visits.closure_1.Insts.CoreOpsFunctionFnOnceTupleVisit.call_once at ran
  simp only [uncurry] at ran
  obtain ⟨o',h3,ran⟩ := bound ran
  cases ok_inj (h3.symm.trans g1)
  obtain ⟨vs,h4,ran⟩ := bound ran
  have zero {x : Visit} (h : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreDefaultDefault.default = ok x) : x = ⟨0#u32,0#u32,0#u32⟩ :=
    (ok_inj h).symm
  rw [found]
  cases o with
  | none => exact zero ran
  | some p =>
    obtain ⟨sym,who⟩ := p
    cases who with
    | CommandLine =>
      cases vs with
      | none => exact zero ran
      | some _ => exact zero ran
    | File f =>
      refine ⟨vs,h4,?_⟩
      cases vs with
      | none => exact zero ran
      | some vs =>
        obtain ⟨k,h5,ran⟩ := bound ran
        exact ⟨k,h5,index_found ran⟩

#print axioms first_exact
#print axioms first_names
#print axioms source_exact
end ScanFirst
