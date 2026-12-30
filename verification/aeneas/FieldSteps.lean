import StepCache
import FieldWrite

/-! **The caller of the loop over a section.** `find` gives each relocation the step of its symbol and type, and `apply` writes the field from that step.
Then `fields_each` says that each field of the section is written once, from its own step. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
open WriteRun (bound ok_inj)
namespace FieldSteps
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The step at this number is what `Decide::step` says for a symbol and a type, and its short form is that of the plan or none. -/
def Stored (d : relocations.Decide) (s : relocations.Slots) (at_ : Nat) (pair : Std.U32 × Std.U16) : Prop :=
  ∃ step f, s.steps.val[at_]? = some step ∧ s.fasts.val[at_]? = some f ∧
    (f = .No ∨ ∃ plan, step = .Apply plan ∧ f = plan.fast) ∧
    ∀ r : bald_coff_types.Reloc, r.symbol = pair.1 → r.rtype = pair.2 → relocations.Decide.step d r = ok (.Ok step)

/-- Everything that the tables hold for this section is right. -/
structure Good (d : relocations.Decide) (g : Std.U32) (s : relocations.State) : Prop where
  pairs : ∀ (i : Nat) (p : relocations.Pairs), s.slots.pairs.val[i]? = some p → Sound p ∧ ∀ e ∈ known p g, ∀ symbol : Std.U32, symbol.val = i → Stored d s.slots e.2.val (symbol,e.1)
  memo : ∀ e ∈ s.memo.entries, Stored d s.slots e.2.val e.1
  same : s.slots.steps.val.length = s.slots.fasts.val.length

/-- A new section starts without steps, whatever the tables held before. -/
theorem start_good (d : relocations.Decide) {old new : relocations.Slots} {symbols : Std.Usize} {g : Std.U32} (fresh : Fresh old)
    (run : relocations.Slots.start old symbols = ok (g,new)) {s : relocations.State} (slots : s.slots = new) (memo : s.memo.entries = []) : Good d g s := by
  obtain ⟨g',t,did,_,_,sound,steps,fasts,_,none_⟩ := start_exact old symbols fresh
  cases ok_inj (did.symm.trans run)
  subst slots
  refine ⟨fun i p at_ => ?_,by simp [memo],by rw [steps,fasts]; rfl⟩
  have here := List.mem_of_getElem? at_
  exact ⟨(sound p here).1,by simp [none_ p here]⟩

/-- A step depends on nothing else of the relocation. -/
theorem step_pair (d : relocations.Decide) {r r' : bald_coff_types.Reloc} (symbol : r'.symbol = r.symbol) (kind : r'.rtype = r.rtype) :
    relocations.Decide.step d r' = relocations.Decide.step d r := by
  obtain ⟨v,s,k⟩ := r
  obtain ⟨v',s',k'⟩ := r'
  cases symbol
  cases kind
  rfl

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

theorem Stored.later {d : relocations.Decide} {s t : relocations.Slots} {n pair} (h : Stored d s n pair) {x y}
    (steps : t.steps.val = s.steps.val ++ x) (fasts : t.fasts.val = s.fasts.val ++ y) : Stored d t n pair := by
  obtain ⟨step,f,a,b,rest⟩ := h
  exact ⟨step,f,by rw [steps,List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a,by rw [fasts,List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b,rest⟩

theorem search_in {V : Type} {q : Std.U32 × Std.U16} {v : V} : ∀ {l : List ((Std.U32 × Std.U16) × V)},
    std.collections.hash.map.search (core.borrow.Borrow.Blanket (Std.U32 × Std.U16)) (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU16) q l = ok (some v) → (q,v) ∈ l
  | [], h => by cases ok_inj h
  | (k,w) :: l, h => by
    unfold std.collections.hash.map.search at h
    obtain ⟨k',e,h⟩ := bound h
    cases ok_inj e
    obtain ⟨b,equal,h⟩ := bound h
    obtain ⟨rfl,h⟩ | ⟨_,h⟩ := tested h
    · cases ok_inj h
      have : k = q := by
        obtain ⟨a,b⟩ := k
        obtain ⟨c,d⟩ := q
        obtain ⟨x,first,equal⟩ := bound equal
        obtain ⟨rfl,second⟩ | ⟨_,none_⟩ := tested equal
        · exact (Prod.ext (of_decide_eq_true (ok_inj first)) (of_decide_eq_true (ok_inj second)) : (c,d) = (a,b)).symm
        · cases ok_inj none_
      rw [this]; simp
    · exact List.mem_cons_of_mem _ (search_in h)

/-- The step that an earlier relocation of the section got. -/
theorem known_right {d : relocations.Decide} {g : Std.U32} {s : relocations.State} (good : Good d g s) {r : bald_coff_types.Reloc} {o : Option Std.U32}
    (run : relocations.known (alloc.vec.Vec.deref s.slots.pairs) s.memo g r = ok o) : ∀ at_, o = some at_ → Stored d s.slots at_.val (r.symbol,r.rtype) := by
  rintro at_ rfl
  unfold relocations.known at run
  obtain ⟨i,is,run⟩ := bound run
  cases ok_inj (show ok (UScalar.cast .Usize r.symbol) = ok i from is)
  obtain ⟨p,got,run⟩ := bound run
  obtain ⟨q,looked,run⟩ := bound run
  have got : s.slots.pairs.val[r.symbol.val]? = p := by
    have := ok_inj got
    rw [← this]
    simp [alloc.vec.Vec.deref]
  cases q with
  | some n =>
    cases ok_inj run
    cases p with
    | none => cases ok_inj looked
    | some p =>
      obtain ⟨sound,all⟩ := good.pairs _ _ got
      have looked := (find_exact p sound g r.rtype).symm.trans looked
      have looked := ok_inj looked
      obtain ⟨⟨k,n⟩,found,rfl⟩ := Option.map_eq_some_iff.mp looked
      have kind := List.find?_some found
      simp only [decide_eq_true_eq] at kind
      cases kind
      exact all _ (List.mem_of_find?_eq_some found) _ rfl
  | none =>
    obtain ⟨_,e,run⟩ := bound run
    cases ok_inj (show ok r.symbol = ok _ from e)
    obtain ⟨m,found,run⟩ := bound run
    cases ok_inj (show ok m = ok _ from run)
    exact good.memo _ (search_in found)

theorem set_none {α : Type} : ∀ (l : List α) (i : Nat), l.set_opt i none = l
  | [], _ => rfl
  | a :: l, i => by unfold List.set_opt; split <;> simp [set_none l]

theorem set_some {α : Type} (x : α) : ∀ (l : List α) (i : Nat), l.set_opt i (some x) = l.set i x
  | [], _ => rfl
  | a :: l, 0 => by simp [List.set_opt]
  | a :: l, i+1 => by simp [List.set_opt,set_some x l]

theorem opt_val {α : Type} (s : Slice α) (i : Std.Usize) (x : Option α) : (s.set_opt i x).val = s.val.set_opt i.val x := by simp [Slice.set_opt]

theorem cell {α : Type} {v : alloc.vec.Vec α} {a : Std.Usize} {x y : α} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v a = ok y)
    (held : v.val[a.val]? = some x) : y = x := by
  have : v.slice[a]? = some x := held
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize,this] at h
  exact (ok_inj h).symm

/-- What `context` leaves alone. -/
theorem context_ok {T E C : Type} {i1 i2} {r : core.result.Result T E} {c : C} {x : T}
    (h : core.result.Result.Insts.AnyhowContext.context i1 i2 r c = ok (.Ok x)) : r = .Ok x := by
  unfold core.result.Result.Insts.AnyhowContext.context at h
  cases r with
  | Ok y => cases ok_inj h; rfl
  | Err e => obtain ⟨_,_,h⟩ := bound h; cases ok_inj h

/-- **A new step**, for a pair that the section didn't have before. -/
theorem keep_right {d : relocations.Decide} {g : Std.U32} {s : relocations.State} (good : Good d g s) {r : bald_coff_types.Reloc} {step : relocations.Step}
    (is : relocations.Decide.step d r = ok (.Ok step)) {just : Bool} {at_ : Std.U32} {t} {m}
    (run : relocations.keep s.slots s.memo g r step just = ok (.Ok at_,t,m)) :
    Good d g {s with slots := t, memo := m} ∧ Stored d t at_.val (r.symbol,r.rtype) := by
  unfold relocations.keep at run
  obtain ⟨n,number_,run1⟩ := bound run
  clear run
  obtain ⟨n1,named,run2⟩ := bound run1
  clear run1
  obtain ⟨cf,tried,run3⟩ := bound run2
  clear run2
  cases n1 with
  | Err e =>
    cases ok_inj tried
    obtain ⟨x,left_,run4⟩ := bound run3
    obtain ⟨_,_,left_⟩ := bound left_
    cases ok_inj left_
    cases ok_inj run4
  | Ok n1 =>
  cases ok_inj tried
  cases context_ok named
  have count : n1.val = s.slots.steps.val.length := by
    obtain ⟨x,made,fits,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (alloc.vec.Vec.len s.slots.steps))
    cases ok_inj (made.symm.trans number_)
    by_cases small : (alloc.vec.Vec.len s.slots.steps).val ≤ U32.max
    · obtain ⟨y,e,v⟩ := fits small
      cases e
      simpa using v
    · cases wide (by omega)
  obtain ⟨⟨sl,back⟩,e1,run4⟩ := bound run3
  cases ok_inj (show ok _ = ok _ from e1)
  obtain ⟨i,e2,run5⟩ := bound run4
  cases ok_inj (show ok (UScalar.cast .Usize r.symbol) = ok i from e2)
  obtain ⟨⟨o,back2⟩,e3,run6⟩ := bound run5
  cases ok_inj (show ok _ = ok _ from e3)
  obtain ⟨⟨fits,s1⟩,inserted,run7⟩ := bound run6
  obtain ⟨⟨v,memo1⟩,mapped,run8⟩ := bound run7
  obtain ⟨v1,push1,run9⟩ := bound run8
  obtain ⟨f,form,run10⟩ := bound run9
  obtain ⟨v2,push2,run11⟩ := bound run10
  clear run3 run4 run5 run6 run7 run8 run9 run10
  cases ok_inj run11
  have push1 := pushed push1
  have push2 := pushed push2
  have index_ : (UScalar.cast .Usize r.symbol : Std.Usize).val = r.symbol.val := by simp
  have fresh : Stored d {s.slots with pairs := v, steps := v1, fasts := v2} at_.val (r.symbol,r.rtype) := by
    refine ⟨step,f,by rw [push1,count]; simp,by rw [push2,count,good.same]; simp,?_,fun r' symbol kind => (step_pair d symbol kind).trans is⟩
    split at form
    · exact .inl (ok_inj form).symm
    · exact .inl (ok_inj form).symm
    · obtain ⟨_,form⟩ | ⟨_,form⟩ := tested form
      · obtain ⟨_,form⟩ | ⟨_,form⟩ := tested form
        · exact .inl (ok_inj form).symm
        · obtain ⟨_,form⟩ | ⟨_,form⟩ := tested form
          · exact .inr ⟨_,rfl,(ok_inj form).symm⟩
          · exact .inl (ok_inj form).symm
      · exact .inl (ok_inj form).symm
  have old : ∀ {n pair}, Stored d s.slots n pair → Stored d {s.slots with pairs := v, steps := v1, fasts := v2} n pair :=
    fun h => h.later push1 push2
  have table : v.val = s1.val ∧ ∀ e ∈ m.entries, e ∈ s.memo.entries ∨ e = ((r.symbol,r.rtype),at_) := by
    obtain ⟨_,mapped⟩ | ⟨_,mapped⟩ := tested mapped
    · cases ok_inj mapped
      exact ⟨rfl,fun e h => .inl h⟩
    · obtain ⟨i2,e4,mapped⟩ := bound mapped
      cases ok_inj (show ok r.symbol = ok _ from e4)
      obtain ⟨⟨_,memo2⟩,put,mapped⟩ := bound mapped
      cases ok_inj mapped
      unfold std.collections.hash.map.HashMap.insert at put
      obtain ⟨_,_,put⟩ := bound put
      cases ok_inj put
      exact ⟨rfl,fun e h => (List.mem_cons.mp h).symm⟩
  have cells : ∀ (j : Nat) p', s1.val[j]? = some p' → s.slots.pairs.val[j]? = some p' ∨
      (j = r.symbol.val ∧ ∃ p, s.slots.pairs.val[j]? = some p ∧ ∃ b, relocations.Pairs.insert p g r.rtype at_ = ok (b,p')) := by
    intro j p' here
    have reads : (s.slots.pairs.slice : Slice relocations.Pairs)[(UScalar.cast .Usize r.symbol : Std.Usize)]? = s.slots.pairs.val[r.symbol.val]? := by
      rw [Slice.getElem?_Usize_eq,index_]; rfl
    dsimp only at inserted
    rw [reads] at inserted
    cases was : s.slots.pairs.val[r.symbol.val]? with
    | none =>
      rw [was] at inserted
      cases ok_inj inserted
      left
      rw [← here]
      rw [opt_val,set_none]
      rfl
    | some p =>
      rw [was] at inserted
      obtain ⟨⟨b,q⟩,put,inserted⟩ := bound inserted
      cases ok_inj inserted
      rw [opt_val,index_,set_some] at here
      replace here : (s.slots.pairs.val.set r.symbol.val q)[j]? = some p' := here
      by_cases e : r.symbol.val = j
      · subst e
        right
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at here
        cases here
        exact ⟨rfl,p,was,_,put⟩
      · left
        rwa [List.getElem?_set_ne e] at here
  refine ⟨⟨?_,?_,by simp [push1,push2,good.same]⟩,fresh⟩
  · intro j p' here
    rw [show (_ : List relocations.Pairs) = _ from table.1] at here
    obtain here | ⟨rfl,p,here,b,put⟩ := cells j p' here
    · obtain ⟨sound,all⟩ := good.pairs _ _ here
      exact ⟨sound,fun e h symbol is => old (all e h symbol is)⟩
    · obtain ⟨sound,all⟩ := good.pairs _ _ here
      obtain ⟨q,did,sound',_,holds⟩ := insert_exact p sound g r.rtype at_
      cases ok_inj (did.symm.trans put)
      refine ⟨sound',fun e h symbol is => ?_⟩
      rw [holds] at h
      obtain h | h := List.mem_append.mp (List.mem_of_mem_take h)
      · exact old (all e h symbol is)
      · cases List.mem_singleton.mp h
        cases UScalar.eq_of_val_eq is
        exact fresh
  · intro e h
    obtain h | rfl := table.2 e h
    · exact old (good.memo e h)
    · exact fresh

/-- **`find`**, for the loop. -/
theorem find_right {f : relocations.Fields} {s s' : relocations.State} (good : Good f.decide f.generation s) {r : bald_coff_types.Reloc} {a : Std.Usize}
    (run : relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError.find f s r = ok (.Ok a,s')) :
    Good f.decide f.generation s' ∧ Stored f.decide s'.slots a.val (r.symbol,r.rtype) := by
  unfold relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError.find at run
  obtain ⟨o,seen,run1⟩ := bound run
  clear run
  cases o with
  | some at_ =>
    obtain ⟨i,wide,run2⟩ := bound run1
    cases ok_inj run2
    cases ok_inj wide
    refine ⟨good,?_⟩
    rw [show (UScalar.cast .Usize at_ : Std.Usize).val = at_.val by simp]
    exact known_right good seen _ rfl
  | none =>
    obtain ⟨step,is,run2⟩ := bound run1
    obtain ⟨cf,tried,run3⟩ := bound run2
    clear run1 run2
    cases step with
    | Err e =>
      cases ok_inj tried
      obtain ⟨x,left_,run4⟩ := bound run3
      obtain ⟨_,_,left_⟩ := bound left_
      cases ok_inj left_
      cases ok_inj run4
    | Ok step =>
    cases ok_inj tried
    obtain ⟨⟨r1,t,m⟩,kept,run4⟩ := bound run3
    obtain ⟨cf,tried,run5⟩ := bound run4
    clear run3 run4
    cases r1 with
    | Err e =>
      cases ok_inj tried
      obtain ⟨x,left_,run4⟩ := bound run5
      obtain ⟨_,_,left_⟩ := bound left_
      cases ok_inj left_
      cases ok_inj run4
    | Ok at_ =>
    cases ok_inj tried
    obtain ⟨i,wide,run6⟩ := bound run5
    cases ok_inj run6
    cases ok_inj wide
    rw [show (UScalar.cast .Usize at_ : Std.Usize).val = at_.val by simp]
    exact keep_right good is kept

/-- What one relocation did: nothing, what a discarded target asks for, or a field written from its plan. -/
inductive Did (f : relocations.Fields) (n : Nat) (r : bald_coff_types.Reloc) (site : Std.U64) : FieldLoop.State → FieldLoop.State → Prop
  | skip {a} (is : relocations.Decide.step f.decide r = ok (.Ok .Skip)) : Did f n r site a a
  | discarded {unloaded gnu file moves file' moves'} (is : relocations.Decide.step f.decide r = ok (.Ok (.Discarded unloaded)))
      (did : bald_pe_relocation_routing.discarded.field file r f.machine gnu unloaded site moves = ok (.Ok (),file',moves')) : Did f n r site (file,moves) (file',moves')
  | quick {plan} {k : Std.Usize} {file : Slice Std.U8} {moves out} (is : relocations.Decide.step f.decide r = ok (.Ok (.Apply plan))) (at_ : k.val = r.virtual_address.val)
      (did : bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast plan.fast file k site moves = ok (true,out)) : Did f n r site (file,moves) out
  | field {plan} {index : Std.Usize} {file : Slice Std.U8} {moves file' moves'} (is : relocations.Decide.step f.decide r = ok (.Ok (.Apply plan))) (count : index.val = n)
      (did : relocations.write {f.output with borrow := ()} f.inputs f.object f.machine file ⟨f.job.input,index,r,site⟩ plan moves = ok (.Ok (),file',moves')) :
      Did f n r site (file,moves) (file',moves')

/-- **`short`**, for the loop. -/
theorem short_right {f : relocations.Fields} {s : relocations.State} {r : bald_coff_types.Reloc} {a : Std.Usize} {q}
    (ready : Stored f.decide s.slots a.val (r.symbol,r.rtype))
    (run : relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError.short f s a = ok q) (n : Nat) (site : Std.U64) (k : Std.Usize) (file : Slice Std.U8) (moves) (out)
    (at_ : k.val = r.virtual_address.val) (did : bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast q file k site moves = ok (true,out)) :
    Did f n r site (file,moves) out := by
  obtain ⟨step,p,_,held,form,is⟩ := ready
  have : q = p := cell run held
  subst this
  obtain rfl | ⟨plan,rfl,rfl⟩ := form
  · cases ok_inj did
  · exact .quick (is r rfl rfl) at_ did

/-- **`apply`**, for the loop. -/
theorem apply_right {f : relocations.Fields} {s s' : relocations.State} {r : bald_coff_types.Reloc} {a index : Std.Usize} {site : Std.U64} {file file' moves moves'}
    (good : Good f.decide f.generation s) (ready : Stored f.decide s.slots a.val (r.symbol,r.rtype))
    (run : relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError.apply f s file index r site a moves = ok (.Ok (),s',file',moves')) :
    Good f.decide f.generation s' ∧ s'.slots = s.slots ∧ Did f index.val r site (file,moves) (file',moves') := by
  obtain ⟨step,p,held,_,_,is⟩ := ready
  unfold relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError.apply at run
  obtain ⟨step',got,run1⟩ := bound run
  clear run
  have : step' = step := cell got held
  subst this
  have is := is r rfl rfl
  cases step' with
  | Skip => cases ok_inj run1; exact ⟨good,rfl,.skip is⟩
  | Discarded unloaded =>
    obtain ⟨gnu,_,run2⟩ := bound run1
    obtain ⟨⟨r1,f1,m1⟩,did,run3⟩ := bound run2
    cases ok_inj run3
    exact ⟨good,rfl,.discarded is did⟩
  | Apply plan =>
    obtain ⟨_,_,run2⟩ := bound run1
    obtain ⟨_,_,run3⟩ := bound run2
    obtain ⟨⟨v,r1⟩,same,run4⟩ := bound run3
    have : r1 = r := by
      obtain ⟨_,same⟩ | ⟨_,same⟩ := tested same
      · obtain ⟨_,_,same⟩ := bound same
        obtain ⟨_,_,same⟩ := bound same
        obtain ⟨_,_,same⟩ := bound same
        cases ok_inj same; rfl
      · cases ok_inj same; rfl
    subst this
    obtain ⟨⟨r1,f1,m1⟩,did,run5⟩ := bound run4
    cases ok_inj run5
    exact ⟨⟨good.pairs,good.memo,good.same⟩,rfl,.field is rfl did⟩

/-! The loop, as its own entry has it. -/

universe u
theorem both {A B : Type} {x y : Result A} {f g : A → Result B} (h : x = y) (k : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  subst h; rw [funext k]

theorem through {A B C : Type} (x : Result A) (k : A → B) (g : B → Result C) : ((x >>= fun a => ok (k a)) >>= g) = (x >>= fun a => g (k a)) := by
  simp [bind_assoc]

abbrev Theirs := bald_pe_image_relocations.bald_pe_fast_reloc.fields.Steps
abbrev Ours := _root_.bald_pe_fast_reloc.fields.Steps

def carried {T : Type u} {S : Type} {E : Type} (i : Theirs T S E) : Ours T S E where
  find := i.find
  short := fun t s a => do let q ← i.short t s a; ok (FieldWrite.short q)
  apply := i.apply
  overflow := i.overflow

theorem number_same {T : Type u} {S : Type} {E : Type} (i : Theirs T S E) (t : T) (s : S) (last) (r) :
    bald_pe_image_relocations.bald_pe_fast_reloc.fields.number i t s last r = _root_.bald_pe_fast_reloc.fields.number (carried i) t s last r := by
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.fields.number _root_.bald_pe_fast_reloc.fields.number
  rfl

theorem body_same {T : Type u} {S : Type} {E R : Type} (i : Theirs T S E) (it) (t : T) (rva : Std.U64) (iter : core.iter.adapters.enumerate.Enumerate R) (s : S) (file) (moves) (last) :
    bald_pe_image_relocations.bald_pe_fast_reloc.fields.apply_fields_loop.body i it t rva iter s file moves last =
      _root_.bald_pe_fast_reloc.fields.apply_fields_loop.body (carried i) it t rva iter s file moves last := by
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.fields.apply_fields_loop.body _root_.bald_pe_fast_reloc.fields.apply_fields_loop.body
  simp only [number_same,FieldWrite.same_fast]
  refine both rfl ?_
  rintro ⟨o,iter1⟩
  cases o with
  | none => dsimp only [uncurry]
  | some p =>
  obtain ⟨index,r⟩ := p
  dsimp only [uncurry]
  refine both rfl ?_
  rintro ⟨n,s1,last1⟩
  dsimp only [uncurry]
  refine both rfl ?_
  intro cf
  cases cf with
  | Break e => dsimp only [uncurry]
  | Continue a =>
  dsimp only [uncurry]
  refine both rfl ?_
  intro i1
  refine both rfl ?_
  intro o1
  cases o1 with
  | none => rfl
  | some site =>
  dsimp only [uncurry]
  dsimp only [carried]
  symm
  refine Eq.trans (through (i.short t s1 a) FieldWrite.short _) ?_
  rfl

theorem fields_same {T : Type u} {S : Type} {E R : Type} (i : Theirs T S E) (it) (t : T) (s : S) (file) (rs : R) (rva) (moves) :
    bald_pe_image_relocations.bald_pe_fast_reloc.fields.apply_fields i it t s file rs rva moves =
      _root_.bald_pe_fast_reloc.fields.apply_fields (carried i) it t s file rs rva moves := by
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.fields.apply_fields _root_.bald_pe_fast_reloc.fields.apply_fields
  refine both rfl fun iter => ?_
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.fields.apply_fields_loop _root_.bald_pe_fast_reloc.fields.apply_fields_loop
  congr 1
  funext ⟨a,b,c,d,e⟩
  exact body_same i it t rva a b c d e

abbrev inst : Theirs relocations.Fields relocations.State anyhow.Error := relocations.Fields.Insts.Bald_pe_fast_relocFieldsStepsStateError

/-- **What the loop asks of its caller** holds for a section. -/
theorem owes (f : relocations.Fields) : FieldLoop.Owes (carried inst) f (Did f) (Good f.decide f.generation)
    (fun s r a => Stored f.decide s.slots a.val (r.symbol,r.rtype)) where
  finds := fun s r s' a good run => find_right good run
  pairs := fun s r r' a symbol kind ready => by rw [symbol,kind]; exact ready
  shorts := fun s r a q good ready run n site k file moves out at_ did => by
    obtain ⟨q',first,e⟩ := bound run
    cases ok_inj e
    rw [← FieldWrite.same_fast] at did
    exact short_right ready first n site k file moves out at_ did
  applies := fun s r s' a n site file moves file' moves' good ready run => by
    obtain ⟨good',slots,did⟩ := apply_right good ready run
    exact ⟨good',fun r' a' h => by rw [slots]; exact h,did⟩

/-- **A whole section**: each of its relocations is done once and in order, from its own step. -/
theorem section_did {R : Type} {it : core.iter.traits.iterator.Iterator R bald_coff_types.Reloc} (counts : ∀ i, it.enumerate i = ok ⟨i,0#usize⟩)
    {f : relocations.Fields} {i : R} {rs : List bald_coff_types.Reloc} (reads : IteratorStream.Reads it.next i rs)
    {s s' : relocations.State} (good : Good f.decide f.generation s) {file file' : Slice Std.U8} {rva : Std.U64} {moves moves' : alloc.vec.Vec (Std.U64 × Std.U16)}
    (run : relocations.section_fields it f s file i rva moves = ok (.Ok (),s',file',moves')) :
    FieldLoop.Each (Did f) rva 0 rs (file,moves) (file',moves') := by
  unfold relocations.section_fields at run
  rw [fields_same] at run
  have := FieldLoop.fields_each (carried inst) _ it counts (owes _) reads good run
  exact this

#print axioms start_good
#print axioms section_did
end FieldSteps
