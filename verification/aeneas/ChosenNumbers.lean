import ChosenMerge
import ChosenOrder

/-! Every request gets a number, the one that it asks for if there is one, and the table lists it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest AssignedExport)
open std.collections.hash.map (HashMap)
open PartialLoop (bound returns pushed next_element)
open ParseRun (same branched)
open ChosenRequest ChosenMaps ChosenMerge ChosenOrder
namespace ChosenNumbers
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- `e` is the request `r` with a number. -/
structure Made (r : ExportRequest) (e : AssignedExport) : Prop where
  called : e.name = r.name
  target : e.target = r.target
  destination : e.destination = r.destination
  renames : e.renames = r.renames
  nameless : e.noname = nameless r
  ordinal : ∀ n, number r = some n → e.ordinal = n

private theorem assign_ok {r : ExportRequest} {n : Std.U16} {e} (ran : r.assign n = ok e) (asked : ∀ m, number r = some m → n = m) : Made r e := by
  unfold bald_pe_export_request.ExportRequest.assign at ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨b,less,ran⟩ := bound ran
  cases same ran
  have : r.noname = ok b := less
  rw [noname_ok] at this
  exact ⟨rfl,rfl,rfl,rfl,(same this).symm,asked⟩

/-- Each request in turn. -/
theorem assigned_ok {claimed last} {rs : alloc.vec.Vec ExportRequest} {done_ out stop} (none_ : done_.val = [])
    (ran : assign_ordinals_loop0_loop0 rs claimed last done_ = ok (out,stop)) (fine : stop = none ∨ ∃ v, stop = some (.Ok v)) :
    stop = none ∧ List.Forall₂ Made rs.val out.val := by
  unfold assign_ordinals_loop0_loop0 at ran
  revert fine
  refine returns (fun s => ∃ pre, pre ++ left s.1 = rs.val ∧ List.Forall₂ Made pre s.2.2.val)
    (fun r => (r.2 = none ∨ ∃ v, r.2 = some (.Ok v)) → r.2 = none ∧ List.Forall₂ Made rs.val r.1.val) ?_ ?_ ran
  case refine_2 => exact ⟨[],rfl,by rw [none_]; exact .nil⟩
  rintro ⟨it,last,done_⟩ r ⟨pre,parts,made⟩ ran
  dsimp only at parts made
  unfold assign_ordinals_loop0_loop0.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  rcases next_ok took with ⟨rfl,nil⟩ | ⟨a,rfl,cons⟩
  · cases same ran
    rw [nil,List.append_nil] at parts
    exact fun _ => ⟨rfl,parts ▸ made⟩
  have next {e : AssignedExport} {done' : alloc.vec.Vec AssignedExport} (one : Made a e) (put : done'.val = done_.val ++ [e]) :
      ∃ pre, pre ++ left it' = rs.val ∧ List.Forall₂ Made pre done'.val := by
    refine ⟨pre ++ [a],by rw [← parts,cons]; simp,?_⟩
    rw [put]
    exact List.rel_append made (.cons one .nil)
  obtain ⟨o,asked,ran⟩ := bound ran
  rw [ordinal_ok] at asked
  cases same asked
  cases is : number a with
  | some n =>
    simp only [is] at ran
    obtain ⟨e,one,ran⟩ := bound ran
    obtain ⟨done',push,ran⟩ := bound ran
    cases same ran
    exact next (assign_ok one fun m h => by rw [is] at h; exact Option.some.inj h) (pushed _ push)
  | none =>
    simp only [is] at ran
    obtain ⟨free,_,ran⟩ := bound ran
    obtain ⟨cf,go,ran⟩ := bound ran
    obtain ⟨n,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · obtain ⟨e,one,ran⟩ := bound ran
      obtain ⟨done',push,ran⟩ := bound ran
      cases same ran
      exact next (assign_ok one fun m h => by rw [is] at h; cases h) (pushed _ push)
    · obtain ⟨r1,back,ran⟩ := bound ran
      cases same ran
      rintro (no | ⟨v,no⟩)
      · cases no
      · cases no
        exact (ParseRun.residual back).elim

/-- The loop that looks at the numbers that are asked for. -/
private theorem counted_ok {it gnu} {rs : alloc.vec.Vec ExportRequest} {claimed low high out}
    (ran : assign_ordinals_loop0 it gnu rs claimed low high = ok (.Ok out)) : List.Forall₂ Made rs.val out.val := by
  unfold assign_ordinals_loop0 at ran
  refine returns (fun _ => True) (fun r => ∀ out, r = .Ok out → List.Forall₂ Made rs.val out.val) ?_ trivial ran out rfl
  rintro ⟨it,claimed,low,high⟩ r _ ran
  unfold assign_ordinals_loop0.body at ran
  obtain ⟨⟨o,it'⟩,_,ran⟩ := bound ran
  cases o with
  | none =>
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨⟨done_,stop⟩,numbered,ran⟩ := bound ran
    cases stop with
    | none =>
      cases same ran
      rintro out ⟨⟩
      exact (assigned_ok rfl numbered (.inl rfl)).2
    | some s =>
      cases same ran
      rintro out rfl
      cases (assigned_ok rfl numbered (.inr ⟨_,rfl⟩)).1
  | some p =>
    obtain ⟨i,a⟩ := p
    obtain ⟨n,_,ran⟩ := bound ran
    cases n with
    | none => cases same ran; trivial
    | some n =>
      obtain ⟨⟨old,claimed'⟩,_,ran⟩ := bound ran
      cases old with
      | none =>
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        cases same ran
        trivial
      | some _ =>
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        cases same ran
        rintro _ ⟨⟩

/-- The requests of a map in some order. -/
private theorem collected {m : HashMap Name ExportRequest} {vs v}
    (one : std.collections.hash.map.HashMap.into_values m = ok vs)
    (made : core.iter.traits.iterator.Iterator.collect.default (std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator
      Name ExportRequest alloc.alloc.Global) (core.iter.traits.collect.FromIteratorVec ExportRequest) vs = ok v) :
    v.val.Perm (m.entries.map (·.2)) := by
  have walk : ∀ l : List ExportRequest, (std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator
      Name ExportRequest alloc.alloc.Global).Yields l l := by
    intro l
    induction l with
    | nil => exact .nil (t := []) rfl
    | cons a l ih => exact .cons (t := l) rfl ih
  cases same one
  have run := (walk ((core.slice.Slice.ties m.entries).val.map (·.2)))
  have perm := (core.slice.Slice.ties m.entries).property.map (·.2)
  by_cases small : ((core.slice.Slice.ties m.entries).val.map (·.2)).length ≤ Std.Usize.max
  · obtain ⟨w,is,val⟩ := run.collect small
    rw [show v = w from same (made.symm.trans is),val]
    exact perm
  · exfalso
    simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at made
    rw [run.contents] at made
    simp only [bind_ok,List.reverse_nil,List.nil_append] at made
    split at made
    · exact small ‹_›
    · exact ParseRun.failed made

/-- **Every request that is left gets a number, the one that it asks for if there is one, and nothing else does.** -/
theorem numbers_ok {m : HashMap Name ExportRequest} {gnu out} (ran : assign_ordinals m gnu = ok (.Ok out)) :
    ∃ rs : List ExportRequest, rs.Perm (m.entries.map (·.2)) ∧ List.Forall₂ Made rs out.val := by
  unfold assign_ordinals at ran
  obtain ⟨vs,one,ran⟩ := bound ran
  obtain ⟨v,two,ran⟩ := bound ran
  have all := collected one two
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨⟨b,_⟩,_,ran⟩ := bound ran
  obtain ⟨w,sorted,ran⟩ := bound ran
  have perm : w.val.Perm v.val := by
    cases b with
    | true =>
      obtain ⟨⟨s,back⟩,e,sorted⟩ := bound sorted
      cases same e
      obtain ⟨s',order,sorted⟩ := bound sorted
      cases same sorted
      have follows : Follows (fun a b : ExportRequest => do
          let (o,_) ← assign_ordinals.closure_1.Insts.CoreOpsFunctionFnMutPairShared0ExportRequestShared1ExportRequestOrdering.call_mut () (a,b)
          ok o) fun r => toLex (PeParts.spelled (listed r),PeParts.spelled r.name.bytes.val) := by
        intro a b
        obtain ⟨s,ts,is⟩ := table_name a
        obtain ⟨t,tt,it⟩ := table_name b
        obtain ⟨o,run,less,eq⟩ := ((Follows.shared (one := bstr.bstr.BStr.Insts.CoreCmpOrd) text_order).pair
          (Follows.shared (one := bstr.bstring.BString.Insts.CoreCmpOrd) name_order)) (s,a.name) (t,b.name)
        refine ⟨o,?_,by simpa [is,it] using less,by simpa [is,it] using eq⟩
        simp [assign_ordinals.closure_1.Insts.CoreOpsFunctionFnMutPairShared0ExportRequestShared1ExportRequestOrdering.call_mut,ts,tt,run]
      exact (follows.sorted order).1
    | false =>
      obtain ⟨⟨s,back⟩,e,sorted⟩ := bound sorted
      cases same e
      obtain ⟨s',order,sorted⟩ := bound sorted
      cases same sorted
      have follows : Follows (fun a b : ExportRequest => do
          let (o,_) ← assign_ordinals.closure_2.Insts.CoreOpsFunctionFnMutPairShared0ExportRequestShared1ExportRequestOrdering.call_mut () (a,b)
          ok o) fun r => PeParts.spelled r.name.bytes.val := by
        intro a b
        obtain ⟨o,run,less,eq⟩ := name_order a.name b.name
        refine ⟨o,?_,less,eq⟩
        simp [assign_ordinals.closure_2.Insts.CoreOpsFunctionFnMutPairShared0ExportRequestShared1ExportRequestOrdering.call_mut,run]
      exact (follows.sorted order).1
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  exact ⟨w.val,perm.trans all,counted_ok ran⟩

/-! ## The table -/

/-- What the table lists for a request with a number. -/
structure Lists (r : ExportRequest) (e : bald_pe_export.Entry) : Prop where
  called : e.name.bytes.val = listed r
  target : (e.target.map (·.bytes.val)).getD e.name.bytes.val = r.target.bytes.val
  nameless : e.noname = nameless r
  ordinal : ∀ n, number r = some n → e.ordinal = n
  forward : e.forwarder.map (·.bytes.val) = if ChosenRequest.forward r then some r.target.bytes.val else none

private theorem assigned_name (e : AssignedExport) (r : ExportRequest) (h : Made r e) : ∃ s, e.table_name = ok s ∧ s.val = listed r := by
  unfold bald_pe_export_request.AssignedExport.table_name
  rw [h.renames,h.called]
  rcases is : r.renames with _ | ⟨k,_ | n,i,m,u⟩
  all_goals simp [is,listed,core.option.Option.as_ref,core.option.Option.and_then,core.option.Option.map,
    bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bstr.ext_slice.ByteSlice.as_bstr.default,
    bald_pe_export_request.AssignedExport.table_name.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared3BStringShared4BStr.call_once,
    bald_pe_export_request.AssignedExport.table_name.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared3BStringShared4BStr,
    bald_pe_export_request.AssignedExport.table_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BoxExportRenamesOptionShared2BStr.call_once,
    bald_pe_export_request.AssignedExport.table_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BoxExportRenamesOptionShared2BStr,
    SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,core.option.Option.unwrap_or,PeBytes.viewed]

/-- One entry for each request. -/
theorem entries_ok {es : Slice AssignedExport} {out} (ran : table_entries es = ok out) {rs : List ExportRequest}
    (made : List.Forall₂ Made rs es.val) : List.Forall₂ Lists rs out.val := by
  unfold table_entries at ran
  obtain ⟨it,e,ran⟩ := bound ran
  cases same e
  unfold table_entries_loop at ran
  refine returns (fun s => s.1.slice = es ∧ List.Forall₂ Lists (rs.take s.1.i) s.2.val ∧ s.1.i ≤ rs.length) (fun out => List.Forall₂ Lists rs out.val) ?_ ?_ ran
  case refine_2 => exact ⟨rfl,by simp [alloc.vec.Vec.with_capacity],by simp⟩
  rintro ⟨it,done_⟩ r ⟨whole,so_far,within⟩ ran
  dsimp only at whole so_far within
  unfold table_entries_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    have := (stop rfl).1
    rw [whole,← made.length_eq] at this
    rwa [List.take_of_length_le this] at so_far
  | some e =>
    obtain ⟨here,more⟩ := go e rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have lt' : it.i < rs.length := made.length_eq ▸ lt
    have one : Made rs[it.i] e := is ▸ made.get lt' lt
    generalize asked : rs[it.i] = q at one
    obtain ⟨text,named,val⟩ := assigned_name e q one
    obtain ⟨_,e1,ran⟩ := bound ran
    cases same (named.symm.trans e1)
    obtain ⟨_,e1,ran⟩ := bound ran
    cases same e1
    obtain ⟨a,b,key,copy,key'⟩ := copied text
    obtain ⟨_,e1,ran⟩ := bound ran
    cases same (a.symm.trans e1)
    obtain ⟨_,e1,ran⟩ := bound ran
    cases same (b.symm.trans e1)
    obtain ⟨_,e1,ran⟩ := bound ran
    cases same (copy.symm.trans e1)
    obtain ⟨_,e1,ran⟩ := bound ran
    rw [text_eq] at e1
    cases same e1
    obtain ⟨o,plain,ran⟩ := bound ran
    obtain ⟨_,e1,ran⟩ := bound ran
    have away_ : e.is_forwarder = ok (ChosenRequest.forward q) := by
      rw [← forward_ok]
      unfold bald_pe_export_request.AssignedExport.is_forwarder bald_pe_export_request.ExportRequest.is_forwarder
      rw [one.destination]
    cases same (away_.symm.trans e1)
    obtain ⟨away,leads,ran⟩ := bound ran
    obtain ⟨done',push,ran⟩ := bound ran
    cases same ran
    have entry : Lists q ⟨key,o,e.ordinal,e.noname,away⟩ := by
      refine ⟨key'.trans val,?_,one.nameless,one.ordinal,?_⟩
      · dsimp only
        by_cases eq : e.target.bytes.val = text.val
        · simp only [eq,decide_true,ite_true] at plain
          cases same plain
          simpa [key',one.target] using eq.symm.trans (by rw [one.target])
        · simp only [eq,decide_false,Bool.false_eq_true,ite_false] at plain
          obtain ⟨_,same',plain⟩ := bound plain
          cases same ((name_clone _).symm.trans same')
          cases same plain
          simp [one.target]
      · dsimp only
        cases is : ChosenRequest.forward q with
        | true =>
          simp only [is,ite_true] at leads
          obtain ⟨_,same',leads⟩ := bound leads
          cases same ((name_clone _).symm.trans same')
          cases same leads
          simp [one.target]
        | false =>
          simp only [is,Bool.false_eq_true,ite_false] at leads
          cases same leads
          simp
    refine ⟨same_.trans whole,?_,by dsimp only; rw [more]; exact lt'⟩
    dsimp only
    rw [pushed _ push,more,List.take_succ_eq_append_getElem lt',asked]
    exact List.rel_append so_far (.cons entry .nil)

#print axioms assigned_ok
#print axioms numbers_ok
#print axioms entries_ok
end ChosenNumbers
