import ResolveExtractSeeds
import PartialLoop
import Straight
import LoopRounds

/-! The table of names that files behind an archive define, as `hides` reads it (ShadowHides). For each name it has the first such file, the first
such object, and all libraries with `--as-needed`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_seeds
open bald_resolve_extract_seeds.bald_resolve_extract_seed_inputs (FileSeed)
open bald_resolve_extract_seeds.bald_resolve_extract_shadows (DsoShadows ConditionalProvider)
open bald_resolve_extract_seeds.bald_resolve_lazy_table (EntryRef LazyTable)
namespace SeedShadows
open PartialLoop (Gives bound)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The number that names the entry in the table. -/
def label (e : EntryRef) : Nat := e.ordinal.inner.val.val / 4

theorem key_exact (e : EntryRef) : ∃ k, e.key = ok k ∧ k.val = label e := by
  obtain ⟨⟨⟨x,hx⟩⟩,u⟩ := e
  refine ⟨⟨x.bv >>> 2⟩,?_,?_⟩
  · unfold EntryRef.key bald_resolve_lazy_buffers.NameOrdinal.key
    simp only [core.num.nonzero.NonZero.get,bind_ok]
    have wide : 2 < UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    first
    | exact Straight.shr x 2#i32 ⟨by decide,wide⟩
    | refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
      exact congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt wide)
  · change (x.bv >>> 2).toNat = x.val / 4
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

/-- What the map has for a name. -/
def held {V : Type} (m : std.collections.hash.map.HashMap Std.Usize V) (k : Std.Usize) : Option V := (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

/-- The entries have the name `k`. -/
def has (k : Nat) (es : List EntryRef) : Bool := es.any fun e => label e == k

/-- `entry` and `or_insert`: the first file stays. -/
theorem insert_exact (m : std.collections.hash.map.HashMap Std.Usize Std.Usize) (k i : Std.Usize) : ∃ e put v back, m.entry core.cmp.EqUsize k = ok (e,put) ∧
    e.or_insert i = ok (v,back) ∧ ∀ j, held (put (back v)) j = if j = k then some ((held m k).getD i) else held m j := by
  obtain ⟨e,back,one,two,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize m k i
    (fun x => by simp [core.cmp.EqUsize,core.cmp.PartialEqUsize])
  exact ⟨e,_,_,back,one,two,fun j => after _ j⟩

/-- What the table has after file `i` with these names. -/
def Noted (old new : std.collections.hash.map.HashMap Std.Usize Std.Usize) (es : List EntryRef) (i : Std.Usize) : Prop :=
  ∀ j, held new j = (held old j).or (if has j.val es then some i else none)

theorem Noted.nil {m : std.collections.hash.map.HashMap Std.Usize Std.Usize} {i} : Noted m m [] i := fun j => by simp [has]
theorem Noted.cons {m m1 m2 : std.collections.hash.map.HashMap Std.Usize Std.Usize} {e : EntryRef} {es i} {k : Std.Usize} (key : k.val = label e)
    (one : ∀ j, held m1 j = if j = k then some ((held m k).getD i) else held m j) (rest : Noted m1 m2 es i) : Noted m m2 (e :: es) i := by
  intro j
  rw [rest j,one j]
  by_cases h : j = k
  · subst h
    simp only [ite_true,has,List.any_cons,← key,beq_self_eq_true,Bool.true_or]
    cases held m j <;> simp
  · have : (label e == j.val) = false := by simpa [← key] using fun x => h (UScalar.eq_of_val_eq x.symm)
    simp [h,has,this]

private theorem once {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (run : loop body x = ok y) :
    ∃ r, body x = ok r ∧ match r with | .cont z => loop body z = ok y | .done z => z = y := by
  rw [loop.eq_1] at run
  obtain ⟨r,one,two⟩ := bound (show (body x >>= fun r => match r with | .cont z => loop body z | .done z => ok z) = ok y from run)
  refine ⟨r,one,?_⟩
  cases r with
  | cont z => exact two
  | done z => exact ok_inj two

/-- A slice iterator before one of its items, and at its end. -/
private theorem next_exact {T : Type} (s : Slice T) (n : Nat) (rest : List T) (here : s.val.drop n = rest) :
    core.slice.iter.IteratorSliceIter.next ⟨s,n⟩ = ok (rest.head?,⟨s,if rest = [] then n else n+1⟩) ∧ s.val.drop (if rest = [] then n else n+1) = rest.tail := by
  cases rest with
  | nil => exact ⟨LoopRounds.noItem s n here,here⟩
  | cons x xs => obtain ⟨a,b,_⟩ := LoopRounds.item s n x xs here; exact ⟨a,b⟩

/-- The names that one file defines behind an archive. -/
theorem names_exact (s : Slice EntryRef) (i : Std.Usize) (b : Bool) : ∀ (rest : List EntryRef) (n : Nat) (t t' : DsoShadows), s.val.drop n = rest →
    shadows.dso_shadows_loop0_loop0 ⟨s,n⟩ t i b = ok t' → ∃ f r, t' = {t with first := f, regular := r} ∧ Noted t.first f rest i ∧
      if b then r = t.regular else Noted t.regular r rest i := by
  intro rest
  induction rest with
  | nil =>
    intro n t t' here run
    obtain ⟨r,one,run⟩ := once run
    dsimp only at one
    unfold shadows.dso_shadows_loop0_loop0.body at one
    have one := (Straight.pass (next_exact s n [] here).1 _).symm.trans one
    cases ok_inj one
    cases run
    exact ⟨t.first,t.regular,rfl,.nil,by split <;> first | rfl | exact .nil⟩
  | cons e es ih =>
    intro n t t' here run
    obtain ⟨r,one,run⟩ := once run
    dsimp only at one
    unfold shadows.dso_shadows_loop0_loop0.body at one
    have one := (Straight.pass (next_exact s n _ here).1 _).symm.trans one
    dsimp only [List.head?_cons] at one
    obtain ⟨k,key,label_⟩ := key_exact e
    have one := (Straight.pass key _).symm.trans one
    obtain ⟨x,put,v,back,h1,h2,h3⟩ := insert_exact t.first k i
    have one := (Straight.pass h1 _).symm.trans one
    have one := (Straight.pass h2 _).symm.trans one
    cases b with
    | true =>
      cases ok_inj one
      obtain ⟨f,r,rfl,first_,rfl⟩ := ih _ _ _ (next_exact s n _ here).2 run
      exact ⟨f,_,rfl,.cons label_ h3 first_,rfl⟩
    | false =>
      obtain ⟨y,put',w,back',g1,g2,g3⟩ := insert_exact t.regular k i
      have one := (Straight.pass g1 _).symm.trans one
      have one := (Straight.pass g2 _).symm.trans one
      cases ok_inj one
      obtain ⟨f,r,rfl,first_,regular⟩ := ih _ _ _ (next_exact s n _ here).2 run
      exact ⟨f,r,rfl,.cons label_ h3 first_,.cons label_ g3 regular⟩

/-- The libraries that the table has for a name. -/
def libs (m : std.collections.hash.map.HashMap Std.Usize ConditionalProvider) (j : Std.Usize) : List Std.Usize := ((held m j).map (·.libraries.val)).getD []

/-- `entry` and `or_insert_with`: the value that is there or a new one, and what a later write does. -/
theorem insert_with {V F : Type} (inst : core.ops.function.FnOnce F Unit V) (f : F) (m : std.collections.hash.map.HashMap Std.Usize V) (k : Std.Usize) {e put v back}
    (one : m.entry core.cmp.EqUsize k = ok (e,put)) (two : std.collections.hash.map.Entry.or_insert_with inst e f = ok (v,back)) :
    (held m k = some v ∨ held m k = none ∧ inst.call_once f () = ok v) ∧ ∀ w j, held (put (back w)) j = if j = k then some w else held m j := by
  have compare : ∀ x, core.cmp.EqUsize.partialEqInst.eq k x = ok (decide (k = x)) := fun x => by simp [core.cmp.EqUsize,core.cmp.PartialEqUsize]
  obtain ⟨_,back0,h1,h2,h3⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize m k v compare
  cases ok_inj (one.symm.trans h1)
  have there : ∀ x, e = .Occupied x → held m k ≠ none := by
    rintro x rfl none_
    unfold std.collections.hash.map.HashMap.entry at one
    rw [std.collections.hash.map.place.spec core.cmp.EqUsize k m.entries compare] at one
    have none_ : m.entries.find? (fun e => decide (k = e.1)) = none := by simpa [held] using none_
    have : m.entries.findIdx? (fun e => decide (k = e.1)) = none := by simpa using none_
    rw [this] at one
    simp at one
  have same : back = back0 ∧ (held m k = some v ∨ held m k = none ∧ inst.call_once f () = ok v) := by
    cases e with
    | Vacant x =>
      obtain ⟨w,call,two⟩ := bound (show (inst.call_once f () >>= fun v => ok (v,fun v => .Occupied ⟨(x.key,v) :: x.entries,0⟩)) = ok (v,back) from two)
      cases ok_inj two
      have h2 := Prod.mk.inj (ok_inj h2)
      refine ⟨h2.2,?_⟩
      cases h : held m k with
      | none => exact .inr ⟨rfl,call⟩
      | some w =>
        have h : (m.entries.find? fun e => decide (k = e.1)).map Prod.snd = some w := h
        rw [h] at h2
        exact .inl (congrArg some h2.1.symm)
    | Occupied x =>
      unfold std.collections.hash.map.Entry.or_insert_with at two
      unfold std.collections.hash.map.Entry.or_insert at h2
      dsimp only at two h2
      cases slot : x.entries[x.place]? with
      | none => rw [slot] at h2; simp at h2
      | some p =>
        rw [slot] at h2 two
        have two := Prod.mk.inj (ok_inj two)
        have h2 := Prod.mk.inj (ok_inj h2)
        refine ⟨two.2.symm.trans h2.2,.inl ?_⟩
        cases h : held m k with
        | none => exact (there x rfl h).elim
        | some w =>
          have h : (m.entries.find? fun e => decide (k = e.1)).map Prod.snd = some w := h
          rw [h] at h2
          exact congrArg some (h2.1.symm.trans two.1)
  obtain ⟨rfl,which⟩ := same
  exact ⟨which,fun w j => h3 w j⟩

theorem conditional_exact {t t' : DsoShadows} {lazy : LazyTable} {e : EntryRef} {i : Std.Usize} {u : Bool} (run : t.conditional lazy e i u = ok t') :
    ∃ m, t' = {t with needed := m} ∧ ∀ j, libs m j = if label e = j.val then libs t.needed j ++ [i] else libs t.needed j := by
  unfold DsoShadows.conditional at run
  obtain ⟨unique,_,run⟩ := bound run
  obtain ⟨k,key,label_⟩ := key_exact e
  have run := (Straight.pass key _).symm.trans run
  obtain ⟨⟨x,put⟩,h1,run⟩ := bound run
  obtain ⟨⟨p,back⟩,h2,run⟩ := bound run
  obtain ⟨p1,h3,run⟩ := bound run
  obtain ⟨v,h4,run⟩ := bound run
  cases ok_inj run
  obtain ⟨old,after⟩ := insert_with _ _ _ _ h1 h2
  have same : p1.libraries = p.libraries := by split at h3 <;> cases ok_inj h3 <;> rfl
  have pushed := PartialLoop.pushed _ h4
  refine ⟨_,rfl,fun j => ?_⟩
  unfold libs
  rw [after]
  by_cases h : j = k
  · subst h
    simp only [ite_true,label_,Option.map_some,Option.getD_some,pushed,same]
    rcases old with old | ⟨old,made⟩
    · rw [old]; rfl
    · rw [old]
      obtain ⟨_,_,made⟩ := bound made
      cases ok_inj made
      rfl
  · have : ¬label e = j.val := fun x => h (UScalar.eq_of_val_eq (by rw [← x,label_]))
    simp [h,this]

/-- The libraries that one file adds. -/
theorem needed_exact {T R : Type} (ext : bald_resolve_extract_types.ExtractionInput T) (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
    (s : Slice (EntryRef × Bool)) (lazy : LazyTable) (files : Slice T) (i : Std.Usize) : ∀ (rest : List (EntryRef × Bool)) (n : Nat) (t : DsoShadows) (al : alloc.vec.Vec (Option Bool)) (y), s.val.drop n = rest →
    shadows.dso_shadows_loop0_loop1 ext names ⟨s,n⟩ lazy files t al i = ok y → ∃ m, y.1 = {t with needed := m} ∧
      ∀ j, libs m j = libs t.needed j ++ (rest.filter fun p => label p.1 == j.val).map fun _ => i := by
  intro rest
  induction rest with
  | nil =>
    intro n t al y here run
    obtain ⟨r,one,run⟩ := once run
    dsimp only at one
    unfold shadows.dso_shadows_loop0_loop1.body at one
    have one := (Straight.pass (next_exact s n [] here).1 _).symm.trans one
    cases ok_inj one
    cases run
    exact ⟨t.needed,rfl,by simp⟩
  | cons e es ih =>
    intro n t al y here run
    obtain ⟨r,one,run⟩ := once run
    dsimp only at one
    unfold shadows.dso_shadows_loop0_loop1.body at one
    have one := (Straight.pass (next_exact s n _ here).1 _).symm.trans one
    dsimp only [List.head?_cons] at one
    obtain ⟨b,_,one⟩ := bound one
    obtain ⟨⟨al',it,u⟩,first_,one⟩ := bound one
    obtain ⟨t1,cond,one⟩ := bound one
    cases ok_inj one
    have is : it = ⟨s,n+1⟩ := by
      split at first_
      · cases ok_inj first_; rfl
      · obtain ⟨_,_,first_⟩ := bound first_
        split at first_
        · cases ok_inj first_; rfl
        · iterate 6 obtain ⟨_,_,first_⟩ := bound first_
          cases ok_inj first_; rfl
    subst is
    obtain ⟨m,rfl,more⟩ := conditional_exact cond
    obtain ⟨m',same,all⟩ := ih _ _ _ _ (next_exact s n _ here).2 run
    refine ⟨m',same,fun j => ?_⟩
    rw [all j]
    dsimp only
    rw [more j,List.filter_cons]
    by_cases h : label e.1 = j.val <;> simp [h]

/-! ## All files -/

private theorem slot_read {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (read : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    rw [ok_inj (read.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · have : s.val[i.val]? = none := List.getElem?_eq_none (by omega)
    simp [Slice.index_usize,this] at read


/-- **The table of these files.** -/
structure Table (t : DsoShadows) (files : List (FileSeed (σ := σ))) : Prop where
  first : ∀ j, (held t.first j).map (·.val) = files.findIdx? fun f => has j.val f.shadows.val
  regular : ∀ j, (held t.regular j).map (·.val) = files.findIdx? fun f => !f.dso && has j.val f.shadows.val
  needed : ∀ j, (libs t.needed j).map (·.val) = files.zipIdx.flatMap fun f => (f.1.codegen_shadows.val.filter fun p => label p.1 == j.val).map fun _ => f.2
  group : t.after_group.entries = []
  plugin : t.plugin_inputs.keys = []

theorem Table.nil {t : DsoShadows} (h1 : t.first.entries = []) (h2 : t.regular.entries = []) (h3 : t.needed.entries = []) (h4 : t.after_group.entries = [])
    (h5 : t.plugin_inputs.keys = []) : Table t [] :=
  ⟨fun j => by simp [held,h1],fun j => by simp [held,h2],fun j => by simp [libs,held,h3],h4,h5⟩

private theorem noted_snoc {old new : std.collections.hash.map.HashMap Std.Usize Std.Usize} {es : List EntryRef} {i : Std.Usize} (n : Noted old new es i)
    {files : List (FileSeed (σ := σ))} {p : Nat → FileSeed (σ := σ) → Bool} (before : ∀ j, (held old j).map (·.val) = files.findIdx? (p j.val)) (size : i.val = files.length)
    {f : FileSeed (σ := σ)} (own : ∀ j, p j f = has j es) (j : Std.Usize) : (held new j).map (·.val) = (files ++ [f]).findIdx? (p j.val) := by
  rw [n j,List.findIdx?_append,← before j]
  cases held old j with
  | some x => simp
  | none =>
    simp only [Option.none_or,Option.map_none,List.findIdx?_cons,List.findIdx?_nil,own]
    cases has j.val es <;> simp [size]

private theorem derefs {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val.drop 0 = v.val := by
  rw [List.drop_zero]; exact Slice.from_val _ _

theorem files_exact {T R : Type} (ext : bald_resolve_extract_types.ExtractionInput T) (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
    (keys : bald_input_name.NameHashKeys) (lazy : LazyTable) (inputs : Slice T) (rename : R) (lto : core.ops.range.Range Std.Usize) (s : Slice (FileSeed (σ := σ)))
    (plain : ∀ f ∈ inputs.val, ext.is_plugin_input f = ok false) {o} (order : lazy.order = ok o) (gnu : o.lld = false) :
    ∀ (rest done_ : List (FileSeed (σ := σ))) (c : Std.Usize) (t : DsoShadows) (al : alloc.vec.Vec (Option Bool)) (t'), s.val = done_ ++ rest → c.val = done_.length → Table t done_ →
      shadows.dso_shadows_loop0 ext names ⟨⟨s,done_.length⟩,c⟩ keys lazy inputs rename lto t true al = ok t' → Table t' s.val := by
  intro rest
  induction rest with
  | nil =>
    intro done_ c t al t' whole count table run
    obtain ⟨r,one,run⟩ := once run
    dsimp only at one
    unfold shadows.dso_shadows_loop0.body at one
    obtain ⟨⟨x,it⟩,next_,one⟩ := bound one
    have here : s.val.drop done_.length = [] := by rw [whole]; simp
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next_
    have next_ := (Straight.pass (next_exact s _ [] here).1 _).symm.trans next_
    cases ok_inj next_
    cases ok_inj one
    cases run
    rw [whole,List.append_nil]; exact table
  | cons f fs ih =>
    intro done_ c t al t' whole count table run
    obtain ⟨r,one,run⟩ := once run
    dsimp only at one
    unfold shadows.dso_shadows_loop0.body at one
    obtain ⟨⟨x,it⟩,next_,one⟩ := bound one
    have here : s.val.drop done_.length = f :: fs := by rw [whole]; simp
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next_
    have next_ := (Straight.pass (next_exact s _ _ here).1 _).symm.trans next_
    have small : c.val + 1 ≤ Std.Usize.max := by
      have := s.property
      rw [whole] at this
      simp at this
      omega
    obtain ⟨d,add,_,ed⟩ := Straight.plusSize c 1#usize (by scalar_tac)
    have next_ := (Straight.pass add _).symm.trans next_
    cases ok_inj next_
    dsimp only at one
    obtain ⟨⟨t1,it⟩,none_,one⟩ := bound one
    have same : t1 = t ∧ it = ⟨⟨s,done_.length+1⟩,d⟩ := by
      have none_ := (ite_eq_left rfl).symm.trans none_
      obtain ⟨x,get,none_⟩ := bound none_
      have mem : x ∈ inputs.val := by
        have := slot_read get
        exact List.mem_of_getElem? this
      have none_ := (Straight.pass (plain x mem) _).symm.trans none_
      simp only [Bool.false_eq_true,ite_false,bind_ok] at none_
      have := Prod.mk.inj (ok_inj none_)
      exact ⟨this.1.symm,this.2.symm⟩
    obtain ⟨rfl,rfl⟩ := same
    obtain ⟨it2,h1,one⟩ := bound one
    cases ok_inj ((show alloc.vec.IntoIteratorSharedVec.into_iter f.shadows = ok (⟨alloc.vec.Vec.deref f.shadows,0⟩ : core.slice.iter.Iter EntryRef) from rfl).symm.trans h1)
    obtain ⟨t2,h2,one⟩ := bound one
    obtain ⟨first_,regular_,rfl,n1,n2⟩ := names_exact (alloc.vec.Vec.deref f.shadows) _ _ f.shadows.val 0 _ _ (derefs _) h2
    obtain ⟨b,_,one⟩ := bound one
    obtain ⟨t3,h3,one⟩ := bound one
    have same : t3 = {t1 with first := first_, regular := regular_} := by
      split at h3
      · exact (ok_inj h3).symm
      · obtain ⟨_,_,h3⟩ := bound h3
        obtain ⟨m,h4,h3⟩ := bound h3
        have : m = t1.needed := by
          split at h4
          · exact (ok_inj h4).symm
          · exact (ok_inj h4).symm
        subst this
        exact (ok_inj h3).symm
    subst same
    obtain ⟨it3,h4,one⟩ := bound one
    cases ok_inj ((show alloc.vec.IntoIteratorSharedVec.into_iter f.codegen_shadows = ok (⟨alloc.vec.Vec.deref f.codegen_shadows,0⟩ : core.slice.iter.Iter (EntryRef × Bool)) from rfl).symm.trans h4)
    obtain ⟨⟨t4,al4⟩,h5,one⟩ := bound one
    obtain ⟨m,same,adds⟩ := needed_exact ext names (alloc.vec.Vec.deref f.codegen_shadows) _ _ _ f.codegen_shadows.val 0 _ _ _ (derefs _) h5
    dsimp only at same adds
    subst same
    have one := (Straight.pass order _).symm.trans one
    have one := (Straight.pass (show o.is_lld = ok false from congrArg ok gnu) _).symm.trans one
    cases ok_inj one
    have after : Table {t1 with first := first_, regular := regular_, needed := m} (done_ ++ [f]) := by
      refine ⟨noted_snoc n1 (p := fun j f => has j f.shadows.val) table.first count (fun _ => rfl),?_,fun j => ?_,table.group,table.plugin⟩
      · cases library : f.dso with
        | false =>
          rw [library] at n2
          exact noted_snoc n2 (p := fun j f => !f.dso && has j f.shadows.val) table.regular count (fun _ => by simp [library])
        | true =>
          rw [library] at n2
          intro j
          have n2 : regular_ = t1.regular := n2
          rw [List.findIdx?_append]
          dsimp only
          rw [n2,table.regular j]
          simp [library,List.findIdx?_cons]
      · dsimp only
        rw [adds j,List.map_append,table.needed j,List.zipIdx_append,List.flatMap_append]
        simp [count]
    have next := ih (done_ ++ [f]) d _ al4 t' (by rw [whole]; simp) (by rw [ed,count]; simp) after
    rw [List.length_append] at next
    exact next run

private theorem no_items (s : std.collections.hash.set.HashSet Std.Usize) (r : core.ops.range.Range Std.Usize) (empty : ¬r.start.val < r.end.val) {s'}
    (run : std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend core.cmp.EqUsize Usize.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)) s r = ok s') : s' = s := by
  unfold std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectExtend.extend at run
  obtain ⟨it,h,run⟩ := bound run
  cases ok_inj (show ok r = ok it from h)
  obtain ⟨r1,one,run⟩ := once run
  have one := (Straight.pass (x := (none,r)) (LoopRounds.noNumber r.start r.end empty) _).symm.trans one
  cases ok_inj one
  exact run.symm

private theorem no_map (K V : Type) {S : Type} (i : core.default.Default S) :
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V i = ok ⟨[]⟩ := rfl
private theorem no_set (T : Type) {S : Type} (i : core.default.Default S) :
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default T i = ok ⟨[]⟩ := rfl

/-- **What `dso_shadows` returns**: the names of the files behind an archive, for a link like GNU ld's without the plugin for link-time optimization. -/
theorem shadows_exact {T R : Type} (ext : bald_resolve_extract_types.ExtractionInput T) (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
    (keys : bald_input_name.NameHashKeys) (lazy : LazyTable) (inputs : Slice T) (seeds : Slice (FileSeed (σ := σ))) (lto : core.ops.range.Range Std.Usize) (refs : Slice String) (rename : R)
    (plain : ∀ f ∈ inputs.val, ext.is_plugin_input f = ok false) {o} (order : lazy.order = ok o) (gnu : o.lld = false) (alone : ¬lto.start.val < lto.end.val) {t : DsoShadows}
    (run : shadows.dso_shadows ext names keys lazy inputs seeds (lto,refs) rename = ok t) : Table t seeds.val ∧ t.lto_objects = lto := by
  unfold shadows.dso_shadows at run
  replace run := bound run
  obtain ⟨t0,h0,run⟩ := run
  have start : Table t0 ([] : List (FileSeed (σ := σ))) := by
    unfold bald_resolve_extract_shadows.DsoShadows.Insts.CoreDefaultDefault.default at h0
    obtain ⟨_,a,h0⟩ := bound h0
    cases ok_inj (Eq.trans (by first | exact (no_map _ _ _).symm | exact (no_set _ _).symm) a)
    obtain ⟨_,a,h0⟩ := bound h0
    cases ok_inj (Eq.trans (by first | exact (no_map _ _ _).symm | exact (no_set _ _).symm) a)
    obtain ⟨_,a,h0⟩ := bound h0
    cases ok_inj (Eq.trans (by first | exact (no_map _ _ _).symm | exact (no_set _ _).symm) a)
    obtain ⟨_,a,h0⟩ := bound h0
    cases ok_inj (Eq.trans (by first | exact (no_map _ _ _).symm | exact (no_set _ _).symm) a)
    obtain ⟨_,_,h0⟩ := bound h0
    obtain ⟨_,_,h0⟩ := bound h0
    obtain ⟨_,a,h0⟩ := bound h0
    cases ok_inj (Eq.trans (by first | exact (no_map _ _ _).symm | exact (no_set _ _).symm) a)
    cases ok_inj h0
    exact .nil rfl rfl rfl rfl rfl
  replace run := (Straight.pass order _).symm.trans run
  replace run := (Straight.pass (show o.is_lld = ok false from congrArg ok gnu) _).symm.trans run
  replace run := bound run
  obtain ⟨t1,h1,run⟩ := run
  have same : t1 = t0 := by
    have h1 := (ite_eq_left (by simp)).symm.trans h1
    obtain ⟨r,copy,h1⟩ := bound h1
    cases ok_inj ((show core.ops.range.CloneRange.clone core.clone.CloneUsize lto = ok lto by simp [core.ops.range.CloneRange.clone]).symm.trans copy)
    obtain ⟨hs,more,h1⟩ := bound h1
    cases no_items _ _ alone more
    exact (ok_inj h1).symm
  subst same
  replace run := (Straight.pass (x := (⟨seeds,0⟩ : core.slice.iter.Iter (FileSeed (σ := σ)))) rfl _).symm.trans run
  replace run := (Straight.pass (x := (⟨⟨seeds,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (FileSeed (σ := σ))))) rfl _).symm.trans run
  replace run := bound run
  obtain ⟨t2,h2,run⟩ := run
  have table := files_exact ext names keys lazy inputs rename lto seeds plain order gnu seeds.val [] 0#usize _ _ _ (by simp) rfl start h2
  have quiet : core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize lto = ok true := by
    unfold core.ops.range.Range.is_empty
    refine (Straight.pass (show core.cmp.PartialOrdUsize.lt lto.start lto.end = ok false from congrArg ok (decide_eq_false alone)) _).trans rfl
  replace run := (Straight.pass (x := true) (by unfold std.collections.hash.set.HashSet.is_empty; rw [table.plugin]; rfl) _).symm.trans run
  have done_ : t = {t2 with lto_objects := lto} := by
    simp only [ite_true,quiet,bind_ok,std.collections.hash.map.HashMap.is_empty] at run
    split at run <;> [split at run; skip] <;> exact (ok_inj run).symm
  subst done_
  exact ⟨⟨table.first,table.regular,table.needed,table.group,table.plugin⟩,rfl⟩

#print axioms shadows_exact
end SeedShadows
