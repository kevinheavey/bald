import MachoStartRead

/-! Bald takes the tables of initializers in the order of the inputs, each once. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_init_offsets
open PartialLoop ParFold MachoStartRead
open core.iter.traits.iterator.Iterator (Yields)
namespace MachoStartOrder
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

/-- A question mark goes on only with a value. -/
theorem tried {T E X : Type} {r : core.result.Result T E} {go : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result X} {y : X}
    (h : (core.result.Result.Insts.CoreOpsTry.branch r >>= go) = ok y) : (∃ v, r = .Ok v ∧ go (.Continue v) = ok y) ∨ ∃ e, r = .Err e ∧ go (.Break (.Err e)) = ok y := by
  cases r with
  | Ok v => exact .inl ⟨v,rfl,(Straight.pass (r := core.result.Result.Insts.CoreOpsTry.branch (.Ok v)) (x := .Continue v) rfl go).symm.trans h⟩
  | Err e => exact .inr ⟨e,rfl,(Straight.pass (r := core.result.Result.Insts.CoreOpsTry.branch (.Err e)) (x := .Break (.Err e)) rfl go).symm.trans h⟩

/-- The way out of an error. -/
macro "leaves" h:ident : tactic => `(tactic| (try simp only [uncurry_apply_pair] at $h:ident; obtain ⟨_,one,$h⟩ := bound $h; obtain ⟨_,_,one⟩ := bound one; cases same one))

/-- A table of pointers to initializers. -/
def table (s : bald_macho_input.MachoSection) : Bool := decide (s.flags &&& bald_macho_types.SECTION_TYPE = bald_macho_types.S_MOD_INIT_FUNC_POINTERS)

/-- The places of the tables among the sections. -/
def tablesOf (o : bald_macho_input.MachoObject) : List Nat := (List.range o.sections.val.length).filter fun k => (o.sections.val[k]?).any table

private theorem filter_places {T : Type} {f : T → Bool} {l : List T} : ∀ {xs : List (Std.Usize × T)} {n : Nat}, xs.map (·.1.val) = List.range' n xs.length →
    (∀ k, xs[k]?.map (·.2) = l[n+k]?) → ((xs.filter fun p => f p.2).map (·.1)).map UScalar.val = (List.range' n xs.length).filter fun k => (l[k]?).any f
  | [],_,_,_ => rfl
  | (i,x) :: xs,n,places,items => by
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at places
    have here_ := items 0
    simp only [List.getElem?_cons_zero,Option.map_some,Nat.add_zero] at here_
    have ih := filter_places (f := f) (l := l) (n := n+1) places.2 (fun k => by
      have := items (k+1)
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using this)
    simp only [List.length_cons,List.range'_succ,List.filter_cons,← here_,Option.any_some]
    split
    · simp only [List.map_cons,ih,places.1]
    · exact ih

theorem object_is {oi object live arch ts} (run : object_tables oi object live arch = ok (.Ok ts)) : ts.val.map UScalar.val = tablesOf object := by
  unfold object_tables at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨us,found,run⟩ := bound run
  obtain rfl : us = ts := by
    obtain ⟨b,_,run⟩ := bound run
    cases b with
    | true => cases same run; rfl
    | false =>
      obtain ⟨_,_,run⟩ := bound (show (check_references oi object live arch (alloc.vec.Vec.deref us) >>= _) = ok _ from run)
      replace run := tried run
      rcases run with ⟨_,_,run⟩ | ⟨e,_,run⟩
      · cases same run; rfl
      · obtain ⟨_,_,run⟩ := bound run
        cases same run
  obtain ⟨xs,yields,items,places⟩ := PartialPicks.numbered (alloc.vec.Vec.deref object.sections) 0#usize _ rfl
  have := PartialPicks.pushes_if (pack := Prod.mk) (show loop _ _ = _ from found) (f := Prod.fst)
    (ask := fun p => ok (table p.2)) (by
      intro i s; delta object_tables_loop.body
      refine PartialPicks.forms (fun _ => rfl) fun p j => ?_
      obtain ⟨k,x⟩ := p
      simp only [bald_macho_input.MachoSection.sect_type,bind_ok,uncurry_apply_pair,table]
      refine Eq.trans ?_ (Straight.pass (r := ok _) rfl _).symm
      by_cases h : x.flags &&& bald_macho_types.SECTION_TYPE = bald_macho_types.S_MOD_INIT_FUNC_POINTERS <;> (simp only [h,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true]; try rfl)) yields (fun p => table p.2) fun x b h => same h
  have view : (alloc.vec.Vec.deref object.sections).val = object.sections.val := by unfold alloc.vec.Vec.deref; simp
  rw [view] at items places
  have len : xs.length = object.sections.val.length := by rw [← List.length_map (f := fun p : Std.Usize × _ => p.2),items]; rfl
  rw [this]
  simp only [alloc.vec.Vec.new,List.nil_append]
  have := filter_places (f := table) (l := object.sections.val) (n := 0) (xs := xs) (by rw [places,len]; rfl) (fun k => by
    rw [← List.getElem?_map,items]; simp)
  rw [len] at this
  simpa [tablesOf,List.range_eq_range'] using this
#print axioms object_is

open Classical in
/-- Whether a section stays. -/
noncomputable def lives (live : Option bald_macho_live_state.LiveSections) (o k : Nat) : Bool :=
  decide (∃ (i j : Std.Usize) (a : bald_macho_ids.AtomId), i.val = o ∧ j.val = k ∧ bald_macho_ids.AtomId.from_indices_unchecked i j = ok a ∧ is_live live a = ok true)

open Classical in
theorem lives_is {live} {o k : Std.Usize} {a b} (atom : bald_macho_ids.AtomId.from_indices_unchecked o k = ok a) (run : is_live live a = ok b) :
    lives live o.val k.val = b := by
  cases b with
  | true => unfold lives; exact decide_eq_true ⟨o,k,a,rfl,rfl,atom,run⟩
  | false =>
    unfold lives; refine decide_eq_false ?_
    rintro ⟨i,j,c,ei,ej,h,h'⟩
    obtain rfl := UScalar.eq_of_val_eq ei
    obtain rfl := UScalar.eq_of_val_eq ej
    cases same (h.symm.trans atom)
    rw [run] at h'; cases same h'

/-- What a table comes to. -/
structure Taken (objects : List bald_macho_input.MachoObject) (o k : Nat) (s : bald_macho_init_offsets.Section) : Prop where
  atom : ∃ i j : Std.Usize, i.val = o ∧ j.val = k ∧ bald_macho_ids.AtomId.from_indices_unchecked i j = ok s.atom
  functions : ∃ (j : Std.Usize) (x : bald_macho_input.MachoObject), j.val = k ∧ objects[o]? = some x ∧ Functions x j s.relocations.val

/-- No table is so long that its size overflows. -/
def Short (objects : List bald_macho_input.MachoObject) : Prop := ∀ x ∈ objects, ∀ s ∈ x.sections.val, s.relocs.val.length*8 < Std.Usize.max

theorem read_object_is {objects : Slice bald_macho_input.MachoObject} (short : Short objects.val) {o : Std.Usize} {ts : Slice Std.Usize} {live} {v w}
    (run : read_object objects o ts live v = ok (.Ok (),w)) : ∃ ss, w.val = v.val++ss ∧
      List.Forall₂ (fun k s => Taken objects.val o.val k s) ((ts.val.map UScalar.val).filter (lives live o.val)) ss := by
  unfold read_object at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold read_object_loop at run
  refine PartialPicks.sweeps (pack := Prod.mk) (fun rest (w : alloc.vec.Vec _) => ∃ before, ts.val = before++rest ∧ ∃ ss, w.val = v.val++ss ∧
      List.Forall₂ (fun k s => Taken objects.val o.val k s) ((before.map UScalar.val).filter (lives live o.val)) ss)
    (fun r => r.1 = .Ok () → ∃ ss, r.2.val = v.val++ss ∧ List.Forall₂ (fun k s => Taken objects.val o.val k s) ((ts.val.map UScalar.val).filter (lives live o.val)) ss)
    ?_ ?_ (Yields.ofSlice ts 0) (s := v) ⟨[],rfl,[],by simp,.nil⟩ run rfl
  · rintro i j k rest w r next ⟨before,split_,ss,is,all⟩ h
    have h : read_object_loop.body objects o live i w = ok r := h
    unfold read_object_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨atom,made,h⟩ := bound h
    obtain ⟨b,lives_,h⟩ := bound h
    have alive := lives_is made lives_
    cases b with
    | false => exact .inl ⟨w,(same h).symm,before++[k],by simp [split_],ss,is,by simpa [alive] using all⟩
    | true =>
      obtain ⟨x,object,h⟩ := bound h
      have object : objects.val[o.val]? = some x := by
        simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at object
        split at object
        · simp at object
        · rename_i y at_; cases same object; exact at_
      obtain ⟨_,taken,h⟩ := bound h
      replace h := tried h
      rcases h with ⟨rs,rfl,h⟩ | ⟨e,rfl,h⟩
      · obtain ⟨u,push,h⟩ := bound h
        refine .inl ⟨u,(same h).symm,before++[k],by simp [split_],_,by rw [pushed _ push,is,List.append_assoc],?_⟩
        rw [List.map_append,List.filter_append]
        refine List.rel_append all ?_
        simp only [List.map_cons,List.map_nil,List.filter_cons,alive,ite_true,List.filter_nil,List.forall₂_cons,List.Forall₂.nil,and_true]
        exact ⟨⟨o,k,rfl,rfl,made⟩,k,x,rfl,object,functions_is (fun sec at_ => short x (List.mem_of_getElem? object) sec (List.mem_of_getElem? at_)) taken⟩
      · leaves h
        exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j w r next ⟨before,split_,here_⟩ h
    have h : read_object_loop.body objects o live i w = ok r := h
    unfold read_object_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms read_object_is

/-- All tables that stay, in the order of the inputs. -/
noncomputable def order (live : Option bald_macho_live_state.LiveSections) (tables : List (List Nat)) (first : Nat) : List (Nat × Nat) :=
  (tables.zipIdx first).flatMap fun t => (t.1.filter (lives live t.2)).map (t.2,·)

theorem read_tables_is {objects : Slice bald_macho_input.MachoObject} (short : Short objects.val) {tables : Slice (alloc.vec.Vec Std.Usize)} {live w}
    (run : read_tables objects tables live = ok (.Ok w)) :
    List.Forall₂ (fun p s => Taken objects.val p.1 p.2 s) (order live (tables.val.map fun t => t.val.map UScalar.val) 0) w.val := by
  unfold read_tables at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨xs,yields,items,places⟩ := PartialPicks.numbered tables 0#usize _ rfl
  unfold read_tables_loop at run
  -- What the tables of the first objects come to.
  let Upto (before : List (Std.Usize × alloc.vec.Vec Std.Usize)) (w : List bald_macho_init_offsets.Section) : Prop :=
    List.Forall₂ (fun p s => Taken objects.val p.1 p.2 s) (before.flatMap fun t => ((t.2.val.map UScalar.val).filter (lives live t.1.val)).map (t.1.val,·)) w
  have all := PartialPicks.sweeps (pack := Prod.mk) (fun rest (w : alloc.vec.Vec _) => ∃ before, xs = before++rest ∧ Upto before w.val)
    (fun r => ∀ w, r = .Ok w → Upto xs w.val) ?_ ?_ yields (s := alloc.vec.Vec.new _) ⟨[],rfl,by simp [Upto,alloc.vec.Vec.new]⟩ run w rfl
  · have : (order live (tables.val.map fun t => t.val.map UScalar.val) 0) =
        xs.flatMap fun t => ((t.2.val.map UScalar.val).filter (lives live t.1.val)).map (t.1.val,·) := by
      have is : (tables.val.map fun t => t.val.map UScalar.val).zipIdx 0 = xs.map fun t => (t.2.val.map UScalar.val,t.1.val) := by
        refine List.ext_getElem? fun n => ?_
        have items : xs.map (·.2) = tables.val := items
        have at_ := congrArg (·[n]?) places
        have it := congrArg (·[n]?) items
        simp only [List.getElem?_map] at at_ it
        rw [List.getElem?_zipIdx,List.getElem?_map,List.getElem?_map,← it]
        cases e : xs[n]? with
        | none => rfl
        | some t =>
          rw [e] at at_
          obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
          have len : xs.length = (List.drop (0#usize : Std.Usize).val tables.val).length := by rw [← items]; simp
          rw [List.getElem?_range' (by rw [← len]; exact lt)] at at_
          simp only [Option.map_some,Option.some.injEq] at at_ ⊢
          rw [at_]; simp
      unfold order
      rw [is,List.flatMap_map]
    rw [this]; exact all
  · rintro i j ⟨o,ts⟩ rest w r next ⟨before,split_,all⟩ h
    have h : read_tables_loop.body objects live i w = ok r := h
    unfold read_tables_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨⟨_,u⟩,object,h⟩ := bound h
    replace h := tried h
    rcases h with ⟨_,rfl,h⟩ | ⟨e,rfl,h⟩
    · obtain ⟨ss,is,more⟩ := read_object_is short object
      refine .inl ⟨u,(same h).symm,before++[(o,ts)],by simp [split_],?_⟩
      show Upto _ _
      have view : (alloc.vec.Vec.deref ts).val = ts.val := by unfold alloc.vec.Vec.deref; simp
      rw [view] at more
      simp only [Upto,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,is]
      exact List.rel_append all (List.forall₂_map_left_iff.mpr more)
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j w r next ⟨before,split_,all⟩ h
    have h : read_tables_loop.body objects live i w = ok r := h
    unfold read_tables_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,?_⟩
    rintro w ⟨⟩
    rw [split_,List.append_nil]; exact all
#print axioms read_tables_is

theorem sound_is {rs : alloc.vec.Vec (core.result.Result (alloc.vec.Vec Std.Usize) anyhow.Error)} {ts} (run : sound_tables rs = ok (.Ok ts)) :
    rs.val = ts.val.map .Ok := by
  unfold sound_tables at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold sound_tables_loop at run
  refine PartialPicks.sweeps (pack := Prod.mk) (fun rest (w : alloc.vec.Vec _) => rs.val = w.val.map .Ok++rest) (fun r => ∀ w, r = .Ok w → rs.val = w.val.map .Ok)
    ?_ ?_ (Yields.ofVec rs) (by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]) run ts rfl
  · intro i j x rest w r next split_ h
    have h : sound_tables_loop.body i w = ok r := h
    unfold sound_tables_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    replace h := tried h
    rcases h with ⟨_,rfl,h⟩ | ⟨e,rfl,h⟩
    · obtain ⟨u,push,h⟩ := bound h
      exact .inl ⟨u,(same h).symm,by rw [pushed _ push,split_]; simp⟩
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
  · intro i j w r next split_ h
    have h : sound_tables_loop.body i w = ok r := h
    unfold sound_tables_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,?_⟩
    rintro w ⟨⟩
    simpa using split_
#print axioms sound_is

/-- **Bald takes every table of initializers that stays once, in the order of the inputs, and each function in it once, in the order of the table.** -/
theorem convert_is {dyld} {par : bald_par.Par} {objects objects' : Slice bald_macho_input.MachoObject} {live arch plan} (short : Short objects.val)
    (wide : arch ≠ .Arm) (run : convert dyld par objects live arch = ok (.Ok plan,objects')) :
    List.Forall₂ (fun p s => Taken objects.val p.1 p.2 s) (order live (objects.val.map tablesOf) 0) plan.sections.val := by
  unfold convert at run
  -- The two machines differ only in the calls that stand for the functions.
  cases arch with
  | Arm => exact absurd rfl wide
  | _ =>
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨rs,every,run⟩ := bound run
    obtain ⟨ts,sound,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨ts,rfl,run⟩ | ⟨e,rfl,run⟩
    swap
    · obtain ⟨_,one,run⟩ := bound run
      obtain ⟨_,_,one⟩ := bound one
      cases same one; cases same run
    obtain ⟨_,_,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨_,_,run⟩ | ⟨e,_,run⟩
    swap
    · obtain ⟨_,one,run⟩ := bound run
      obtain ⟨_,_,one⟩ := bound one
      cases same one; cases same run
    obtain ⟨ss,reads,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨ss,rfl,run⟩ | ⟨e,rfl,run⟩
    swap
    · obtain ⟨_,one,run⟩ := bound run
      obtain ⟨_,_,one⟩ := bound one
      cases same one; cases same run
    obtain ⟨_,_,run⟩ := bound run
    cases same run
    have read := read_tables_is short reads
    have room := objects.property
    obtain ⟨ys,num,at_,places⟩ := ParLaws.numbered_ok objects.val 0 (by omega)
    have each_ := each_back (ParLaws.collect_map (ParLaws.gives_enumerate (ParLaws.gives_iter par objects) num) _ _ every)
    rw [sound_is sound,List.forall₂_map_right_iff] at each_
    have view : (alloc.vec.Vec.deref ts).val = ts.val := by unfold alloc.vec.Vec.deref; simp
    have tables : ts.val.map (fun t => t.val.map UScalar.val) = objects.val.map tablesOf := by
      rw [← at_,List.map_map]
      clear * - each_
      generalize ts.val = l at each_ ⊢
      induction each_ with
      | nil => rfl
      | cons one _ ih => rw [List.map_cons,List.map_cons,ih]; exact congrArg (·::_) (object_is one)
    rw [view,tables] at read
    exact read
#print axioms convert_is
end MachoStartOrder
