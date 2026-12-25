import GlibcFeatures
import ParLaws

/-! The records of `.gnu.version_r`: one for each library that a version comes from, with the name of the library. A loader finds the version of each symbol
by its number. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open bald_layout_types (VersionRequirement VerNeed DynStringOffset)
open PartialLoop (Gives next_element pushed bound)
open LoaderNames (closed)
open core.iter.traits.iterator (Iterator.Yields)
open NumberedVersions (State Grows Has Says passed failed appended)
open VersionText (Plain)
open LinkedVersions (Goes Done Rightly asked ofProvided ofAlias symbols_numbered aliases_numbered last)
open GlibcFeatures (Glibc Marked features_numbered)
namespace ListedNeeds

theorem both {α β : Type} {R : α → β → Prop} {xs xs' : List α} {ys ys' : List β} (one : List.Forall₂ R xs ys) (two : List.Forall₂ R xs' ys') :
    List.Forall₂ R (xs ++ xs') (ys ++ ys') := by
  induction one with
  | nil => exact two
  | cons a _ ih => exact .cons a ih

theorem partners {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    refine ⟨fun x h => ?_,fun y h => ?_⟩ <;> rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_,List.mem_cons_self,a⟩
    · obtain ⟨y,m,r⟩ := ih.1 x h; exact ⟨y,List.mem_cons_of_mem _ m,r⟩
    · exact ⟨_,List.mem_cons_self,a⟩
    · obtain ⟨x,m,r⟩ := ih.2 y h; exact ⟨x,List.mem_cons_of_mem _ m,r⟩

/-- An offset that is found is one of the given ones, and has the name. -/
theorem name_found (table : Slice Std.U8) (offsets : Slice DynStringOffset) (text : Slice Std.U8) :
    Gives (needs.find_name table offsets text) fun o => ∀ x, o = some x → closed text <+: table.val.drop x.val := by
  unfold needs.find_name needs.find_name_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Gives.loops (fun _ => True) ?_ trivial
  rintro it -
  unfold needs.find_name_loop.body
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  cases o with
  | none => exact Gives.ret fun x h => by cases h
  | some at_ =>
    refine Gives.step fun i is_i => Gives.step fun tail cut => Gives.step fun b starts => ?_
    cases b with
    | false => exact Gives.ret trivial
    | true =>
      refine Gives.step fun o1 after => Gives.step fun b1 ends => ?_
      cases b1 with
      | false => exact Gives.ret trivial
      | true =>
        refine Gives.ret fun x h => ?_
        obtain rfl : at_ = x := by simpa using h
        have place : i.val = at_.val := by
          unfold DynStringOffset.index at is_i
          have : UScalar.cast .Usize at_ = i := by simpa [lift] using is_i
          rw [← this]
          simp
        have rest : tail.val = table.val.drop at_.val := by
          rw [← place]
          simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut
          split at cut
          · have := (show _ = tail by simpa using cut)
            rw [← this]; simp
          · simp at cut
        rw [core.slice.Slice.starts_with_u8] at starts
        have starts : text.val <+: tail.val := by
          have : text.val.map UScalar.val <+: tail.val.map UScalar.val := by simpa using starts
          exact (List.prefix_map_iff_of_injective (fun a b h => UScalar.eq_of_val_eq h)).1 this
        have zero : tail.val[text.val.length]? = some 0#u8 := by
          simp only [core.slice.Slice.get,core.slice.index.Usize.get,ok.injEq] at after
          have is : o1 = tail.val[text.val.length]? := by rw [← after]; simp
          rw [← is]
          cases o1 with
          | none => simp [core.option.PartialEqOption.eq] at ends
          | some b => simpa [core.option.PartialEqOption.eq] using ends
        rw [← rest]
        obtain ⟨more,is⟩ := starts
        rw [← is] at zero ⊢
        cases more with
        | nil => simp at zero
        | cons y ys =>
          obtain rfl : y = 0#u8 := by simpa using zero
          exact ⟨ys,by simp [closed]⟩

/-- The same record, with its versions in the other order. -/
def Turned (a b : VerNeed) : Prop := b.soname_off = a.soname_off ∧ b.auxes.val = a.auxes.val.reverse

instance : Inhabited VerNeed := ⟨⟨0#u32,alloc.vec.Vec.new _⟩⟩

theorem turned (records : Slice VerNeed) : Gives (needs.latest_first records) fun out =>
    ∃ l, List.Forall₂ Turned records.val l ∧ out.val.Perm l := by
  let turn (need : VerNeed) : VerNeed := { need with auxes := ⟨core.slice.Slice.reverse need.auxes.slice⟩ }
  have turn_ : ∀ a, Turned a (turn a) := fun a => ⟨rfl,by
    change (Slice.from _ _).val = _
    rw [Slice.from_val]; rfl⟩
  obtain ⟨last,run,size,each⟩ := Straight.result (core.slice.iter.IterMut.loop_updateBody.spec
    (fun need => ok (turn need)) (fun _ a b => b = turn a) (fun i b => needs.latest_first_loop.body i b) ⟨records,0⟩ rfl (by simp) (by
      intro it back
      unfold needs.latest_first_loop.body core.slice.iter.IterMut.updateBody
      fcongr 1
      funext ⟨o,i,b⟩
      cases o with
      | none => rfl
      | some need =>
        simp [turn,alloc.vec.Vec.deref_mut,lift]))
  unfold needs.latest_first needs.latest_first_loop
  simp only [core.slice.Slice.iter_mut,bind_ok]
  refine Gives.step fun last' ran => ?_
  obtain rfl : last = last' := by simpa using run.symm.trans ran
  let key (need : VerNeed) : Nat := 2^16 - match need.auxes.val.getLast? with | none => 0 | some r => r.index.val + 1
  have called (a : VerNeed) : needs.latest_first.closure.Insts.CoreOpsFunctionFnMutTupleShared1VerNeedReverseOptionU16.call_mut () a =
      ok (a.auxes.val.getLast?.map (·.index),()) := by
    unfold needs.latest_first.closure.Insts.CoreOpsFunctionFnMutTupleShared1VerNeedReverseOptionU16.call_mut
    have : (alloc.vec.Vec.deref a.auxes).val = a.auxes.val := by
      unfold alloc.vec.Vec.deref; rw [Slice.from_val]
    simp only [core.slice.Slice.last,this,bind_ok]
    cases a.auxes.val.getLast? <;>
      simp [core.option.Option.map,
        needs.latest_first.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2VersionRequirementU16.call_once]
  have order := ParLaws.order_nat (cmp := fun a b => do
      let (x,_) ← needs.latest_first.closure.Insts.CoreOpsFunctionFnMutTupleShared1VerNeedReverseOptionU16.call_mut () a
      let (y,_) ← needs.latest_first.closure.Insts.CoreOpsFunctionFnMutTupleShared1VerNeedReverseOptionU16.call_mut () b
      core.cmp.Reverse.Insts.CoreCmpOrd.cmp (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdU16) x y) (xs := last.slice.val) key (fun a _ b _ => by
    simp only [called,bind_ok,key]
    cases a.auxes.val.getLast? with
    | none => cases b.auxes.val.getLast? with
      | none => rfl
      | some y =>
        have := y.index.hBounds
        change ok Ordering.gt = _
        rw [show compare _ _ = Ordering.gt from Nat.compare_eq_gt.2 (by dsimp only; omega)]
    | some x => cases b.auxes.val.getLast? with
      | none =>
        have := x.index.hBounds
        change ok Ordering.lt = _
        rw [show compare _ _ = Ordering.lt from Nat.compare_eq_lt.2 (by dsimp only; omega)]
      | some y =>
        have hx : x.index.val < 2^16 := by scalar_tac
        have hy : y.index.val < 2^16 := by scalar_tac
        change ok (compare y.index.val x.index.val) = _
        congr 1
        rcases Nat.lt_trichotomy y.index.val x.index.val with h | h | h
        · rw [Nat.compare_eq_lt.2 h,Nat.compare_eq_lt.2 (by dsimp only; omega)]
        · rw [Nat.compare_eq_eq.2 h,Nat.compare_eq_eq.2 (by dsimp only; omega)]
        · rw [Nat.compare_eq_gt.2 h,Nat.compare_eq_gt.2 (by dsimp only; omega)])
  obtain ⟨out,sorts,is⟩ := ParLaws.stable_ok order
  intro out' ran
  have : out = out' := by
    have := sorts.symm.trans ran
    simpa using this
  subst this
  refine ⟨records.val.map turn,?_,?_⟩
  · generalize records.val = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (turn_ a) ih
  · rw [is]
    refine (List.mergeSort_perm _ _).trans (List.Perm.of_eq ?_)
    apply List.ext_getElem
    · simpa using size
    · intro i h g
      have h' : i < records.val.length := by simpa using g
      have := each i h'
      simp only [getElem!_pos records.val i h',getElem!_pos last.slice.val i h] at this
      simp [this]

theorem just {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

section
variable {N : Type} {σ : Type} [Foreign σ]

/-- The records of the versions of library `d`, in the order of their numbers. -/
def group (l : List (needs.Need N)) (d : Nat) : List VersionRequirement := (l.filter fun e => e.version.1.val = d).map (·.record)

/-- Each library gets the versions that come from it. -/
theorem grouped (list : alloc.vec.Vec (needs.Need N)) (blank : alloc.vec.Vec (alloc.vec.Vec VersionRequirement)) (empty : ∀ v ∈ blank.val, v.val = []) :
    Gives (needs.Needs.records_loop0 list blank) fun r => r.val.length = blank.val.length ∧
      (∀ e ∈ list.val, e.version.1.val < blank.val.length) ∧ ∀ (d : Nat) v, r.val[d]? = some v → v.val = group list.val d := by
  unfold needs.Needs.records_loop0
  refine Gives.loops (fun x => ∃ done rest, list.val = done ++ rest ∧ (core.iter.traits.iterator.IteratorVecIntoIter (needs.Need N)).Yields x.1 rest ∧
    x.2.val.length = blank.val.length ∧ (∀ e ∈ done, e.version.1.val < blank.val.length) ∧ ∀ (d : Nat) v, x.2.val[d]? = some v → v.val = group done d) ?_
    ⟨[],list.val,rfl,.ofVec list,rfl,by simp,fun d v h => by simpa [group] using empty v (List.mem_of_getElem? h)⟩
  rintro ⟨it,by_⟩ ⟨done,rest,whole,yields,long,within,here⟩
  dsimp only at yields long here ⊢
  unfold needs.Needs.records_loop0.body
  cases yields with
  | nil stop =>
    refine Gives.step fun x eq => ?_
    obtain rfl := just (stop.symm.trans eq)
    exact Gives.ret ⟨long,by simpa [whole] using within,by simpa [whole] using here⟩
  | @cons _ it' e rest step more =>
    refine Gives.step fun x eq => ?_
    obtain rfl := just (step.symm.trans eq)
    obtain ⟨⟨d,n⟩,record⟩ := e
    refine Gives.step fun i index_ => Gives.step fun ⟨v,put⟩ change => Gives.step fun v1 push => Gives.ret ?_
    have i_ : i.val = d.val := by
      have : UScalar.cast .Usize d = i := by simpa [DsoId.index,lift] using index_
      rw [← this]; simp
    obtain ⟨at_v,puts⟩ := PartialLoop.got_mut _ change
    dsimp only at at_v puts ⊢
    rw [i_] at at_v puts
    have lt := (List.getElem?_eq_some_iff.1 at_v).1
    refine ⟨done ++ [⟨(d,n),record⟩],rest,by simp [whole],more,by rw [puts]; simpa using long,fun e h => ?_,fun m w h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · exact within e h
      · rw [List.mem_singleton.1 h]; exact long ▸ lt
    · rw [puts] at h
      by_cases y : m = d.val
      · subst y
        rw [List.getElem?_set_self lt] at h
        obtain rfl := Option.some.inj h
        rw [pushed _ push,here _ v at_v]
        simp [group]
      · rw [List.getElem?_set_ne (Ne.symm y)] at h
        rw [here m w h]
        simp [group,Ne.symm y]

/-- The record is that of the library `d`: it has its name and its versions. -/
def Of (table : List Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (l : List (needs.Need N)) (d : Nat) (need : VerNeed) : Prop :=
  (∃ object, dsos[d]? = some object ∧ closed object.soname.slice <+: table.drop need.soname_off.val) ∧ need.auxes.val = group l d ∧ need.auxes.val ≠ []

theorem Of.more {table : List Std.U8} {dsos : List (bald_dynamic.SharedObject (σ := σ))} {l : List (needs.Need N)}
    {d : Nat} {need : VerNeed} (here : Of table dsos l d need) (more : List Std.U8) : Of (table ++ more) dsos l d need := by
  obtain ⟨⟨object,at_,name_⟩,auxes⟩ := here
  refine ⟨⟨object,at_,name_.trans ?_⟩,auxes⟩
  rw [List.drop_append]
  exact List.prefix_append _ _

/-- The records so far: one for each of the libraries `ds` before `i`. -/
structure Listed (start : List Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (l : List (needs.Need N))
    (i : Nat) (table : List Std.U8) (records : List VerNeed) (ds : List Nat) : Prop where
  each : List.Forall₂ (Of table dsos l) ds records
  order : ds.Pairwise (· < ·)
  before : ∀ d ∈ ds, d < i
  all : ∀ d, group l d ≠ [] → d < i → d ∈ ds
  grows : start <+: table

theorem listed (inst : needs.Name N) (has : needs.Needs N) (table : alloc.vec.Vec Std.U8)
    (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (needed : Slice DynStringOffset) :
    Gives (needs.Needs.records inst has table dsos needed) fun r => ∀ records, r.1 = .Ok records →
      (∀ e ∈ has.list.val, e.version.1.val < dsos.val.length) ∧ ∃ ds, Listed table.val dsos.val has.list.val dsos.val.length r.2.val records.val ds := by
  unfold needs.Needs.records
  refine Gives.step fun blank blank_ => ?_
  obtain ⟨size,empty⟩ : blank.val.length = dsos.val.length ∧ ∀ v ∈ blank.val, v.val = [] := by
    obtain ⟨v,run,v_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneallocvecVec bald_layout_types.VersionRequirement.Insts.CoreCloneClone)
      (alloc.vec.Vec.new VersionRequirement) (Slice.len dsos) (by
        change alloc.vec.CloneVec.clone _ _ = _
        unfold alloc.vec.CloneVec.clone
        obtain ⟨s,run,rfl⟩ := Straight.result (Slice.clone_spec (clone := bald_layout_types.VersionRequirement.Insts.CoreCloneClone.clone)
          (s := (alloc.vec.Vec.new VersionRequirement).slice) (fun x h => by
            have : x ∈ (alloc.vec.Vec.new VersionRequirement).val := h
            simp at this))
        exact Straight.pass run _))
    obtain rfl := just (run.symm.trans blank_)
    exact ⟨by simp [v_],fun x h => by rw [v_.1] at h; rw [List.eq_of_mem_replicate h]; simp⟩
  refine Gives.step fun it into => Gives.step fun by_ ran => ?_
  obtain rfl := just (α := alloc.vec.into_iter.IntoIter (needs.Need N)) into
  obtain ⟨long,within,groups⟩ := grouped _ blank empty _ ran
  rw [size] at long within
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,bind_ok]
  refine Gives.step fun z zipped => ?_
  obtain ⟨b,into,zipped⟩ := bound zipped
  obtain rfl := just (α := alloc.vec.into_iter.IntoIter (alloc.vec.Vec VersionRequirement)) into
  obtain rfl := just zipped
  unfold needs.Needs.records_loop1
  refine Gives.loops (fun x => ∃ done rest, by_.val = done ++ rest ∧ x.1.fst = ⟨dsos,done.length⟩ ∧
    (core.iter.traits.iterator.IteratorVecIntoIter (alloc.vec.Vec VersionRequirement)).Yields x.1.snd rest ∧
    ∃ ds, Listed table.val dsos.val has.list.val done.length x.2.1.val x.2.2.val ds) ?_
    ⟨[],by_.val,rfl,rfl,.ofVec by_,[],.nil,.nil,by simp,by simp,List.prefix_rfl⟩
  rintro ⟨⟨first,snd⟩,table',records⟩ ⟨done,rest,whole,rfl,yields,ds,here⟩
  dsimp only at yields here ⊢
  unfold needs.Needs.records_loop1.body
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  obtain ⟨⟨o1,it1⟩,got1,got⟩ := bound got
  obtain ⟨keeps,ends,more⟩ := next_element _ got1
  dsimp only at keeps ends more got
  have sizes : done.length + rest.length = dsos.val.length := by rw [← long,whole,List.length_append]
  cases o1 with
  | none =>
    obtain ⟨rfl,rfl⟩ : none = o ∧ _ = it' := by simpa using got
    refine Gives.ret fun records' eq => ⟨within,ds,?_⟩
    obtain rfl : records = records' := by simpa using eq
    have := (ends rfl).1
    have full : done.length = dsos.val.length := by omega
    rw [full] at here
    exact here
  | some object =>
    obtain ⟨at_,i_⟩ := more object rfl
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    cases yields with
    | nil stop => simp at sizes; omega
    | @cons _ snd' v rest step yields' =>
      obtain ⟨⟨o2,it2⟩,got2,got⟩ := bound got
      obtain ⟨rfl,rfl⟩ : some v = o2 ∧ snd' = it2 := by simpa using step.symm.trans got2
      obtain ⟨rfl,rfl⟩ : some (object,v) = o ∧ _ = it' := by simpa using got
      have v_ : v.val = group has.list.val done.length := groups done.length v (by rw [whole]; simp)
      have it1_ : it1 = ⟨dsos,(done ++ [v]).length⟩ := by
        cases it1; simp at keeps i_ ⊢; exact ⟨keeps,i_⟩
      refine Gives.step fun b check => ?_
      have check : b = decide (v.val = []) := by
        simp only [alloc.vec.Vec.is_empty,ok.injEq] at check
        rw [← check]
        exact decide_eq_decide.2 List.length_eq_zero_iff
      cases b with
      | true =>
        have none_ : v.val = [] := by simpa using check.symm
        refine Gives.ret ⟨done ++ [v],rest,by simp [whole],it1_,yields',ds,here.each,here.order,fun d h => ?_,fun d some_ lt' => ?_,here.grows⟩
        · have := here.before d h; simp; omega
        · refine here.all d some_ ?_
          have : d ≠ done.length := fun h => some_ (by rw [h,← v_,none_])
          simp at lt'; omega
      | false =>
        have some_ : v.val ≠ [] := by simpa using check.symm
        have name_ : (alloc.vec.Vec.deref object.soname) = object.soname.slice := by
          unfold alloc.vec.Vec.deref
          exact Slice.val_from _ _
        refine Gives.step fun text read => ?_
        obtain rfl : object.soname.slice = text := by simpa [alloc.vec.Vec.as_slice,name_] using read
        have add (table'' : List Std.U8) (grown : ∃ rest, table'' = table'.val ++ rest) (off : DynStringOffset) (records' : alloc.vec.Vec VerNeed)
            (push : records'.val = records.val ++ [⟨off,v⟩]) (named : closed object.soname.slice <+: table''.drop off.val) :
            Listed table.val dsos.val has.list.val (done ++ [v]).length table'' records'.val (ds ++ [done.length]) := by
          obtain ⟨extra,rfl⟩ := grown
          refine ⟨?_,?_,fun d h => ?_,fun d some' lt' => ?_,here.grows.trans (List.prefix_append _ _)⟩
          · rw [push]
            exact last (here.each.imp fun _ _ h => h.more extra) ⟨⟨object,at_,named⟩,v_,some_⟩
          · exact List.pairwise_append.2 ⟨here.order,List.pairwise_singleton _ _,fun a h b h' => by rw [List.mem_singleton.1 h']; exact here.before a h⟩
          · rcases List.mem_append.1 h with h | h
            · have := here.before d h; simp; omega
            · rw [List.mem_singleton.1 h]; simp
          · by_cases x : d = done.length
            · simp [x]
            · exact List.mem_append_left _ (here.all d some' (by simp at lt'; omega))
        have deref_ : (alloc.vec.Vec.deref table').val = table'.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
        refine Gives.step fun o2 search => ?_
        cases o2 with
        | some x =>
          have at_x := name_found _ _ _ _ search x rfl
          rw [deref_] at at_x
          exact Gives.step fun records' push => Gives.ret ⟨done ++ [v],rest,by simp [whole],it1_,yields',_,add table'.val ⟨[],by simp⟩ x records' (pushed _ push) at_x⟩
        | none =>
          refine Gives.step fun ⟨r,table''⟩ app => passed (fun x good => ?_) fun e _ => ?_
          · obtain ⟨at_x,table_⟩ := appended _ _ _ app x good
            dsimp only at table_
            exact Gives.step fun records' push => Gives.ret ⟨done ++ [v],rest,by simp [whole],it1_,yields',_,
              add table''.val ⟨_,table_⟩ x records' (pushed _ push) (by rw [table_,at_x,List.drop_left])⟩
          · exact Gives.step fun r1 err => Gives.ret fun records' h => absurd h (failed _ _ err records')
variable [DecidableEq N]

/-- A loader finds the version of `e` by its number `n`: it is in the list of the right library. -/
def Leads (table : List Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (records : List VerNeed) (bytes : N → Slice Std.U8)
    (n : Nat) (e : needs.Need N) : Prop :=
  e.record.index.val = n ∧ Says table e.record (bytes e.version.2) ∧ ∃ need ∈ records, e.record ∈ need.auxes.val ∧
    ∃ object, dsos[e.version.1.val]? = some object ∧ closed object.soname.slice <+: table.drop need.soname_off.val

/-- A symbol asks for the version. -/
def Used (uses : needs.Uses (σ := σ) N) (a : DsoId × N) : Prop := .Ok a ∈ uses.provided.val ∨ some a ∈ uses.aliases.val

/-- Which versions the file needs, and why: a symbol asks for it, or it marks a feature of glibc. -/
def Reason (bytes : N → Slice Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (uses : needs.Uses (σ := σ) N) (a : DsoId × N) : Prop :=
  Used uses a ∨ a.2 ∈ uses.features.val ∧ ∃ b, Used uses b ∧ b.1 = a.1 ∧ Glibc bytes dsos b

/-- What `assign` gives, for the versions `l`: their numbers are those from `base` on. -/
structure Assigned (bytes : N → Slice Std.U8) (base : Nat) (start : List Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (uses : needs.Uses (σ := σ) N)
    (symbols : List Std.U16) (records : List VerNeed) (table : List Std.U8) (l : List (needs.Need N)) : Prop where
  /-- Every symbol gets the right number. First come the empty symbol, then the symbols, and then the other names of copied variables. -/
  numbers : List.Forall₂ (Rightly base l) (.inr 0#u16 :: asked uses ++ uses.aliases.val.map ofAlias) symbols
  leads : ∀ (k : Nat) e, l[k]? = some e → Leads table dsos records bytes (base + k) e
  few : base + l.length ≤ 2^15
  /-- No record is too many, or in the list of another library. -/
  only_ : ∀ need ∈ records, need.auxes.val ≠ [] ∧ ∀ x ∈ need.auxes.val, ∃ (k : Nat) (e : needs.Need N), l[k]? = some e ∧ x = e.record ∧
    ∃ object, dsos[e.version.1.val]? = some object ∧ closed object.soname.slice <+: table.drop need.soname_off.val
  reason : ∀ e ∈ l, Reason bytes dsos uses e.version
  /-- LLD asks every libc for the versions that mark features, GNU ld one of them. -/
  features : ∀ v ∈ uses.features.val, ∀ a, Used uses a → Glibc bytes dsos a → ∃ d n, (uses.lld = true → d = a.1) ∧
    (∃ b, Used uses b ∧ b.1 = d ∧ Glibc bytes dsos b) ∧ Has base l (d,v) true n
  grown : start <+: table
  /-- A version has one number. -/
  once : ∀ (k k' : Nat) (e e' : needs.Need N), l[k]? = some e → l[k']? = some e' → e.version = e'.version → k = k'

theorem assigned {inst : needs.Name N} {bytes : N → Slice Std.U8} (plain : Plain inst bytes) (table : alloc.vec.Vec Std.U8)
    (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (needed : Slice DynStringOffset) (named : Std.U16) (uses : needs.Uses (σ := σ) N)
    (paired : uses.dynsyms.val.length = uses.provided.val.length) (small : 2 + named.val ≤ 2^15) :
    Gives (needs.assign inst table dsos needed named uses) fun r => ∀ symbols records, r.1 = .Ok (symbols,records) →
      ∃ l, Assigned bytes (2 + named.val) table.val dsos.val uses symbols.val records.val r.2.val l := by
  unfold needs.assign
  obtain ⟨z,checked,wrapped,is_z⟩ := VersionText.plus16 2#u16 named (by scalar_tac)
  refine Gives.step fun first plus => ?_
  obtain rfl : z = first := by simpa [checked,wrapped,lift] using plus
  have is_z : z.val = 2 + named.val := by rw [is_z]; rfl
  refine Gives.step fun has make => ?_
  have begin : Goes bytes (2 + named.val) table.val (Used uses) [] has table.val := by
    obtain rfl : (⟨⟨[]⟩,alloc.vec.Vec.new _,z⟩ : needs.Needs N) = has := by
      simpa [needs.Needs.after_definitions,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] using make
    exact ⟨⟨is_z,by simpa using small,fun a i h => by simp [MapLooks.look] at h,fun k e h => by simp at h,List.prefix_rfl⟩,fun k e h => by simp at h,by simp⟩
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun symbols push => ?_
  have zero : symbols.val = [0#u16] := by rw [pushed _ push]; simp [bald_elf_types.VER_NDX_LOCAL,alloc.vec.Vec.with_capacity]
  refine Gives.step fun ⟨r1,t1,h1,s1⟩ ran1 => passed (fun u good1 => ?_) fun e _ => ?_
  · obtain ⟨goes1,new1,is1,right1⟩ := symbols_numbered plain begin uses paired (fun a h => .inl h) symbols _ ran1 good1
    refine Gives.step fun ⟨r2,t2,h2,s2⟩ ran2 => passed (fun u good2 => ?_) fun e _ => ?_
    · obtain ⟨goes2,new2,is2,right2⟩ := aliases_numbered plain (l0 := h1.list.val) ⟨goes1.state,.same _,goes1.among⟩ uses.aliases
        (fun a h => .inr h) s1 _ ran2 good2
      dsimp only at is1 is2 right1 right2 goes1 goes2
      have used : ∀ a, Used uses a → ∃ e ∈ h2.list.val, e.version = a := by
        intro a h
        rcases h with h | h
        · obtain ⟨i,at_r⟩ := List.getElem?_of_mem h
          have lt := (List.getElem?_eq_some_iff.1 at_r).1
          obtain ⟨n,_,k,e,at_,v,_⟩ := (partners right1).1 (.inl (a,_)) (List.mem_of_getElem? (i := i) (by
            rw [asked,List.getElem?_zipWith,at_r,List.getElem?_eq_getElem (show i < uses.dynsyms.val.length by omega)]; rfl))
          obtain ⟨e',at_',v',_⟩ := goes2.grown k e at_
          exact ⟨e',List.mem_of_getElem? at_',v'.trans v⟩
        · obtain ⟨n,_,k,e,at_,v,_⟩ := (partners right2).1 (.inl (a,true)) (List.mem_map.2 ⟨_,h,rfl⟩)
          exact ⟨e,List.mem_of_getElem? at_,v⟩
      refine Gives.step fun ⟨r3,t3,h3⟩ ran3 => passed (fun u good3 => ?_) fun e _ => ?_
      · have marked : ∀ a, Marked bytes dsos.val h2.list.val uses.features.val a → Reason bytes dsos.val uses a :=
          fun a ⟨hv,e,he,same,glibc⟩ => .inr ⟨hv,e.version,goes2.among e he,same,glibc⟩
        obtain ⟨goes3,grows3,feats⟩ := features_numbered plain (l0 := h2.list.val) ⟨goes2.state,.same _,fun e h => .inl (goes2.among e h)⟩ dsos uses marked _ ran3 good3
        refine Gives.step fun ⟨r4,t4⟩ ran4 => passed (fun records good4 => ?_) fun e _ => ?_
        · obtain ⟨within,ds,done⟩ := listed inst h3 t3 dsos needed _ ran4 records good4
          dsimp only at goes3 grows3 feats done
          have state := goes3.state
          obtain ⟨extra,table_⟩ := done.grows
          have numbers : List.Forall₂ (Rightly (2 + named.val) h3.list.val) (.inr 0#u16 :: asked uses ++ uses.aliases.val.map ofAlias) s2.val := by
            rw [is2,is1,zero]
            exact both (.cons rfl (right1.imp fun _ _ h => h.more (goes2.grown.trans grows3))) (right2.imp fun _ _ h => h.more grows3)
          have leads : ∀ (k : Nat) e, h3.list.val[k]? = some e → Leads t4.val dsos.val records.val bytes (2 + named.val + k) e := by
            intro k e at_
            have mem := List.mem_of_getElem? at_
            obtain ⟨_,num,tells⟩ := state.each k e at_
            have inside : e.record ∈ group h3.list.val e.version.1.val := by
              unfold group; exact List.mem_map.2 ⟨e,by simp [mem],rfl⟩
            obtain ⟨need,hn,name_,auxes,_⟩ := (partners done.each).1 _ (done.all _ (List.ne_nil_of_mem inside) (within e mem))
            exact ⟨num,by rw [← table_]; exact tells.more extra,need,hn,by rw [auxes]; exact inside,name_⟩
          have only_ : ∀ need ∈ records.val, need.auxes.val ≠ [] ∧ ∀ x ∈ need.auxes.val, ∃ (k : Nat) (e : needs.Need N), h3.list.val[k]? = some e ∧ x = e.record ∧
              ∃ object, dsos.val[e.version.1.val]? = some object ∧ closed object.soname.slice <+: t4.val.drop need.soname_off.val := by
            intro need hn
            obtain ⟨d,_,name_,auxes,some_⟩ := (partners done.each).2 need hn
            refine ⟨some_,fun x hx => ?_⟩
            rw [auxes] at hx
            obtain ⟨e,he,rfl⟩ := List.mem_map.1 hx
            obtain ⟨he,d_⟩ := List.mem_filter.1 he
            obtain ⟨k,at_⟩ := List.getElem?_of_mem he
            exact ⟨k,e,at_,rfl,by rw [of_decide_eq_true d_]; exact name_⟩
          have features : ∀ v ∈ uses.features.val, ∀ a, Used uses a → Glibc bytes dsos.val a → ∃ d n, (uses.lld = true → d = a.1) ∧
              (∃ b, Used uses b ∧ b.1 = d ∧ Glibc bytes dsos.val b) ∧ Has (2 + named.val) h3.list.val (d,v) true n := by
            intro v hv a ha glibc
            obtain ⟨e,he,rfl⟩ := used a ha
            obtain ⟨d,n,⟨_,e',he',d_,glibc'⟩,same,here⟩ := feats v hv e he glibc
            exact ⟨d,n,same,⟨e'.version,goes2.among e' he',d_,glibc'⟩,here⟩
          have grown : table.val <+: t4.val := state.grown.trans done.grows
          have once : ∀ (k k' : Nat) (e e' : needs.Need N), h3.list.val[k]? = some e → h3.list.val[k']? = some e' → e.version = e'.version → k = k' := by
            intro k k' e e' at_ at_' same
            obtain ⟨⟨i,look_,num⟩,-⟩ := state.each k e at_
            obtain ⟨⟨i',look_',num'⟩,-⟩ := state.each k' e' at_'
            rw [same] at look_
            obtain rfl := Option.some.inj (look_.symm.trans look_')
            omega
          change Gives (if uses.lld = true then _ else _) _
          by_cases lld : uses.lld = true
          · rw [ite_eq_left lld]
            refine Gives.ret fun symbols' records' eq => ⟨h3.list.val,?_⟩
            obtain ⟨rfl,rfl⟩ : s2 = symbols' ∧ records = records' := by simpa using eq
            exact ⟨numbers,leads,state.few,only_,goes3.among,features,grown,once⟩
          · rw [ite_eq_right lld]
            refine Gives.step fun ⟨s,put⟩ lent => ?_
            obtain ⟨rfl,rfl⟩ : records.slice = s ∧ (fun s => (⟨s⟩ : alloc.vec.Vec VerNeed)) = put := by simpa [alloc.vec.Vec.deref_mut,lift] using lent
            refine Gives.step fun out ran5 => Gives.ret fun symbols' records' eq => ⟨h3.list.val,?_⟩
            obtain ⟨rfl,rfl⟩ : s2 = symbols' ∧ (⟨out⟩ : alloc.vec.Vec VerNeed) = records' := by simpa using eq
            obtain ⟨l',turns,perm⟩ := turned _ _ ran5
            refine ⟨numbers,fun k e at_ => ?_,state.few,fun need hn => ?_,goes3.among,features,grown,once⟩
            · obtain ⟨num,tells,need,hn,inside,object,at_o,name_⟩ := leads k e at_
              obtain ⟨need',hn',off,auxes⟩ := (partners turns).1 need hn
              exact ⟨num,tells,need',perm.symm.subset hn',by rw [auxes]; exact List.mem_reverse.2 inside,object,at_o,by rw [off]; exact name_⟩
            · obtain ⟨need',hn',off,auxes⟩ := (partners turns).2 need (perm.subset hn)
              obtain ⟨some_,all_⟩ := only_ need' hn'
              refine ⟨by rw [auxes]; simpa using some_,fun x inside => ?_⟩
              rw [off]
              exact all_ x (by rw [auxes] at inside; exact List.mem_reverse.1 inside)
        · exact Gives.step fun r1 err => Gives.ret fun _ _ h => absurd h (failed _ _ err _)
      · exact Gives.step fun r1 err => Gives.ret fun _ _ h => absurd h (failed _ _ err _)
    · exact Gives.step fun r1 err => Gives.ret fun _ _ h => absurd h (failed _ _ err _)
  · exact Gives.step fun r1 err => Gives.ret fun _ _ h => absurd h (failed _ _ err _)
end
#print axioms grouped
#print axioms listed
#print axioms turned
#print axioms assigned
end ListedNeeds
