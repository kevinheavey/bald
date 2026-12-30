import PeWeakThin
import PeWeakRule

/-! The table of all files' weak names, for links that aren't called `ld`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_weak
open core.iter.traits.iterator
open PartialLoop (bound)
open PeLink (WeakRule)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

open Classical in
/-- The aliases that aren't left out. -/
noncomputable def heard (objects : Objects (σ := σ)) (msvc : Bool) (code : Code) (l : List Alias) : List Alias := l.filter fun a => !decide (Skips objects msvc code a)

/-- What names keep once all of `l` have come, one after another. -/
noncomputable def chosen (objects : Objects (σ := σ)) (last msvc prefer : Bool) (l : List Alias) : Bytes → Option Alias :=
  l.foldl (after objects last msvc prefer) fun _ => none

open Classical in
/-- One name. -/
noncomputable def turn (objects : Objects (σ := σ)) (last msvc prefer : Bool) : Option Alias → Alias → Option Alias
  | none, a => some a
  | some d, a => some (if Wins objects last msvc prefer d a then a else d)

theorem fold_named {objects : Objects (σ := σ)} {last msvc prefer : Bool} (n : Bytes) : ∀ (l : List Alias) (c : Bytes → Option Alias),
    l.foldl (after objects last msvc prefer) c n = (named n l).foldl (turn objects last msvc prefer) (c n)
  | [], _ => rfl
  | a::l, c => by
    rw [List.foldl_cons,fold_named n l]
    unfold named
    rw [List.filter_cons]
    by_cases e : a.name = n
    · subst e
      simp only [decide_true,ite_true,List.foldl_cons]
      congr 1
      unfold after turn
      rw [ite_eq_left rfl]
      cases c a.name <;> rfl
    · have ne : ¬n = a.name := fun w => e w.symm
      simp only [e,decide_false,Bool.false_eq_true,ite_false]
      congr 1
      simp [after,ne]

open Classical in
theorem turns_mem {objects : Objects (σ := σ)} {last msvc prefer : Bool} : ∀ (l : List Alias) (d : Alias),
    ∃ r ∈ d::l, l.foldl (turn objects last msvc prefer) (some d) = some r
  | [], d => ⟨d,List.mem_cons_self,rfl⟩
  | a::l, d => by
    rw [List.foldl_cons]
    change ∃ r ∈ d::a::l, l.foldl (turn objects last msvc prefer) (some (if Wins objects last msvc prefer d a then a else d)) = some r
    by_cases w : Wins objects last msvc prefer d a
    · rw [ite_eq_left w]
      obtain ⟨r,mem,run⟩ := turns_mem l a
      exact ⟨r,List.mem_cons_of_mem _ mem,run⟩
    · rw [ite_eq_right w]
      obtain ⟨r,mem,run⟩ := turns_mem l d
      exact ⟨r,(List.mem_cons.mp mem).elim (fun e => e ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),run⟩

theorem named_heard {objects : Objects (σ := σ)} {msvc code n l} : named n (heard objects msvc code l) = heard objects msvc code (named n l) := by
  simp only [named,heard,List.filter_filter,Bool.and_comm]

theorem own_same {objects : Objects (σ := σ)} {a b : Alias} (one : Open objects a) (rep : Repeats objects a b) (same_ : b.name = a.name) :
    is_own_slot objects b = is_own_slot objects a := by
  obtain ⟨f,s,t,at_,ext⟩ := rep
  obtain ⟨t',at',ext'⟩ := one
  unfold is_own_slot
  rw [f,s,same_]
  simp only [at_,at',bind_ok,ext,ext']

theorem skips_same {objects : Objects (σ := σ)} {msvc code} {a b : Alias} (one : Open objects a) (rep : Repeats objects a b) (same_ : b.name = a.name) :
    Skips objects msvc code b ↔ Skips objects msvc code a := by
  unfold Skips
  rw [own_same one rep same_,same_,rep.2.1]

/-- What a name's alias says of it. -/
def gist (o : Option Alias) : Option (Bytes × Std.U32) := o.map fun a => (a.fallback,a.search)

open Classical in
/-- **The aliases that only repeat others change nothing.** -/
theorem thin_same {objects : Objects (σ := σ)} {last msvc prefer code} {all out} (thin : Thin objects all out) (n : Bytes) :
    gist (chosen objects last msvc prefer (heard objects msvc code (out.map (·.1))) n) = gist (chosen objects last msvc prefer (heard objects msvc code all) n) ∧
      (chosen objects last msvc prefer (heard objects msvc code (out.map (·.1))) n = chosen objects last msvc prefer (heard objects msvc code all) n ∨
        ∀ a, chosen objects last msvc prefer (heard objects msvc code (out.map (·.1))) n = some a ∨ chosen objects last msvc prefer (heard objects msvc code all) n = some a → Open objects a) := by
  unfold chosen
  rw [fold_named,fold_named,named_heard,named_heard]
  have out_ : named n (out.map (·.1)) = (out.filter fun p => decide (p.1.name = n)).map (·.1) := by unfold named; rw [List.filter_map]; rfl
  rw [out_]
  rcases thin n with e | ⟨a,mem,e,rep⟩
  · have : ((named n all).map (·,true)).map (·.1) = named n all := by rw [List.map_map]; exact List.map_id _
    rw [e,this]
    exact ⟨rfl,.inl rfl⟩
  · rw [e]
    have name_ : ∀ b ∈ named n all, b.name = n := fun b m => by simpa using (List.mem_filter.mp m).2
    have one := (rep a mem).2.2
    have skip : ∀ b ∈ named n all, (Skips objects msvc code b ↔ Skips objects msvc code a) := fun b m =>
      skips_same one (rep b m) ((name_ b m).trans (name_ a mem).symm)
    generalize named n all = l at *
    unfold heard
    by_cases w : Skips objects msvc code a
    · have : (l.filter fun b => !decide (Skips objects msvc code b)) = [] := List.filter_eq_nil_iff.mpr fun b m => by simp [(skip b m).mpr w]
      rw [this]
      simp [w]
    · have : (l.filter fun b => !decide (Skips objects msvc code b)) = l := List.filter_eq_self.mpr fun b m => by simpa using fun x => w ((skip b m).mp x)
      rw [this]
      cases l with
      | nil => cases mem
      | cons x l =>
        obtain ⟨r,mr,run⟩ := turns_mem (objects := objects) (last := last) (msvc := msvc) (prefer := prefer) l x
        have : (x::l).foldl (turn objects last msvc prefer) none = some r := run
        rw [this]
        obtain ⟨f,s,o⟩ := rep r mr
        refine ⟨by simp [w,turn,gist,f,s],.inr fun b h => ?_⟩
        rcases h with h | h
        · have : a = b := by simpa [w,turn] using h
          rw [← this]; exact one
        · rw [← Option.some.inj h]; exact o

/-! ## The loop -/

/-- None of the names went into the table past the others. -/
def Slow (pre : List ((Alias × Bool) × Bool)) (n : Bytes) : Prop := ∀ z ∈ pre, z.1.1.name = n → z.2 = false

/-- An alias is put into the table at once only if it is the only one of its name, and no import record defines that. -/
def Quick (objects : Objects (σ := σ)) (code : Code) (l : List (Alias × Bool)) (z : (Alias × Bool) × Bool) : Prop := z.2 = true →
  z.1.1.search ≠ anti ∧ ¬Coded code z.1.1.name ∧ Open objects z.1.1 ∧ (l.filter fun p => decide (p.1.name = z.1.1.name)) = [z.1]

theorem alone {l pre rest : List (Alias × Bool)} {p q : Alias × Bool} (e : l = pre ++ p::rest) (one : (l.filter fun x => decide (x.1.name = p.1.name)) = [q]) :
    ∀ x ∈ pre, x.1.name ≠ p.1.name := by
  intro x mem w
  rw [e,List.filter_append,List.filter_cons] at one
  have : x ∈ pre.filter fun x => decide (x.1.name = p.1.name) := List.mem_filter.mpr ⟨mem,by simpa using w⟩
  have := List.length_pos_of_mem this
  have := congrArg List.length one
  simp at this
  omega

theorem Kept.fewer {objects : Objects (σ := σ)} {prefer : Bool} {on on' : Bytes → Prop} {s : Selection} {c} (kept : Kept objects prefer on s c) (h : ∀ n, on' n → on n) :
    Kept objects prefer on' s c := ⟨kept.names,kept.anti,kept.zero,fun n d w => kept.due n d (h n w),kept.cache,kept.once,kept.listed,kept.places⟩

open Classical in
theorem chosen_snoc {objects : Objects (σ := σ)} {last msvc prefer code l a} : chosen objects last msvc prefer (heard objects msvc code (l ++ [a])) =
    if Skips objects msvc code a then chosen objects last msvc prefer (heard objects msvc code l) else
      after objects last msvc prefer (chosen objects last msvc prefer (heard objects msvc code l)) a := by
  unfold heard chosen
  rw [List.filter_append]
  by_cases w : Skips objects msvc code a <;> simp [w]

theorem chosen_none {objects : Objects (σ := σ)} {last msvc prefer code} {l : List Alias} {n : Bytes} (h : ∀ a ∈ l, a.name ≠ n) :
    chosen objects last msvc prefer (heard objects msvc code l) n = none := by
  unfold chosen
  rw [fold_named,named_heard,show named n l = [] from List.filter_eq_nil_iff.mpr fun a m => by simpa using h a m]
  rfl

theorem not_own {objects : Objects (σ := σ)} {a : Alias} (h : Open objects a) : ¬Own objects a := fun ⟨t,at_,no,_⟩ => by
  obtain ⟨t',at',ext⟩ := h
  cases ok_injective (at_.symm.trans at')
  exact no ext

/-- An alias that goes into the table at once. -/
theorem quick_ok {objects : Objects (σ := σ)} {s : Selection} {prefer : Bool} {on : Bytes → Prop} {c : Bytes → Option Alias} {a : Alias} {S H : Type} {eq hash}
    {hasher : core.hash.BuildHasher S H} {old hm}
    (lawful : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (kept : Kept objects prefer on s c) (new : c a.name = none) (search : a.search ≠ anti) (public_ : ¬Own objects a)
    (h : std.collections.hash.map.HashMap.insert (S := S) eq hash hasher s.names a.name a.fallback = ok (old,hm)) :
    Kept objects prefer (fun n => on n ∧ n ≠ a.name) {s with names := hm} (after objects s.last s.msvc prefer c a) := by
  have names_ := insert_ok lawful h
  have others : ∀ k, k ≠ a.name → after objects s.last s.msvc prefer c a k = c k := fun k ne => by simp [after,ne]
  have mine : after objects s.last s.msvc prefer c a a.name = some a := by simp [after,new]
  refine ⟨fun k => ?_,fun k => ?_,fun k x get => ?_,fun k d w is => ?_,kept.cache,insert_once lawful h kept.once,fun k => ?_,kept.places⟩
  · rw [names_]
    by_cases e : k = a.name
    · subst e; simp [mine]
    · rw [others k e,ite_eq_right e]; exact kept.names k
  · by_cases e : k = a.name
    · subst e
      rw [mine]
      have := kept.anti a.name
      rw [new] at this
      dsimp only
      rw [this]
      simp [Option.filter,search]
    · rw [others k e]; exact kept.anti k
  · have ne : k ≠ a.name := fun e => by
      subst e
      have := (kept.zero _ x get).1
      rw [new] at this; cases this
    rw [others k ne]; exact kept.zero k x get
  · rw [others k w.2] at is; exact kept.due k d w.1 is
  · have list := kept.listed k
    by_cases e : k = a.name
    · subst e
      rw [new] at list
      rw [mine]
      exact .inr ⟨list,public_⟩
    · rw [others k e]; exact list

/-- `next` on two lists together. -/
theorem next_two {A B : Type} {it : core.iter.adapters.zip.Zip (alloc.vec.into_iter.IntoIter A) (alloc.vec.into_iter.IntoIter B)} {zs : List (A × B)} {o it'}
    (one : (IteratorVecIntoIter A).Yields it.fst (zs.map (·.1))) (two : (IteratorVecIntoIter B).Yields it.snd (zs.map (·.2)))
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (IteratorVecIntoIter A) (IteratorVecIntoIter B) it = ok (o,it')) :
    (o = none ∧ zs = []) ∨ ∃ z rest, o = some z ∧ zs = z::rest ∧ (IteratorVecIntoIter A).Yields it'.fst (rest.map (·.1)) ∧ (IteratorVecIntoIter B).Yields it'.snd (rest.map (·.2)) := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
  cases zs with
  | nil =>
    cases one with
    | nil stop =>
      obtain ⟨⟨x1,x2⟩,first,h⟩ := bound h
      cases ok_injective (first.symm.trans stop)
      cases ok_injective h
      exact .inl ⟨rfl,rfl⟩
  | cons z rest =>
    rw [List.map_cons] at one two
    cases one with
    | cons s1 r1 =>
      cases two with
      | cons s2 r2 =>
        obtain ⟨⟨x1,x2⟩,first,h⟩ := bound h
        cases ok_injective (first.symm.trans s1)
        obtain ⟨⟨x3,x4⟩,second,h⟩ := bound h
        cases ok_injective (second.symm.trans s2)
        cases ok_injective h
        exact .inr ⟨z,rest,rfl,rfl,r1,r2⟩

abbrev Going := core.iter.adapters.zip.Zip (alloc.vec.into_iter.IntoIter (Alias × Bool)) (alloc.vec.into_iter.IntoIter Bool) × Table Bytes × alloc.vec.Vec Alias ×
  alloc.vec.Vec (Bytes × Bytes) × Table (Alias × Std.Usize × Std.Usize) × Table (Alias × Std.Usize × Std.Usize) × Option (std.collections.hash.set.HashSet Bytes) × Bool × Bool ×
  Bool × Bool × core.cell.once.OnceCell Code × core.cell.once.OnceCell (std.collections.hash.set.HashSet Bytes)

/-- **The loop of `insert_groups`.** -/
theorem loop_ok {order : Bool} {objects : Objects (σ := σ)} {prefer : Bool} {imports} {code : Code} {s : Selection} {it} {zs : List ((Alias × Bool) × Bool)} {r}
    (gnu : s.gnu_ld = false) (ready : Ready s imports code) (empty : Kept objects prefer (fun _ => True) s fun _ => none)
    (plain : ∀ z ∈ zs, Plain (σ := σ) z.1.1) (quick : ∀ z ∈ zs, Quick objects code (zs.map (·.1)) z)
    (one : (IteratorVecIntoIter (Alias × Bool)).Yields it.fst (zs.map (·.1))) (two : (IteratorVecIntoIter Bool).Yields it.snd (zs.map (·.2)))
    (h : Selection.insert_groups_loop1 order it s.names s.local s.ordered s.zero s.anti s.nonzero s.last s.msvc s.gnu_ld s.auto_imports_loaded s.imports s.strong
      objects prefer imports = ok r) : ∃ on, ∀ s' : Selection, s'.names = r.1 → s'.local = r.2.1 → s'.zero = r.2.2.2.1 → s'.anti = r.2.2.2.2.1 → s'.nonzero = r.2.2.2.2.2.1 → s'.last = s.last →
        Kept objects prefer on s' (chosen objects s.last s.msvc prefer (heard objects s.msvc code (zs.map (·.1.1)))) := by
  unfold Selection.insert_groups_loop1 at h
  refine PartialLoop.returns (fun x : Going => ∃ pre rest, zs = pre ++ rest ∧ (IteratorVecIntoIter (Alias × Bool)).Yields x.1.fst (rest.map (·.1)) ∧
    (IteratorVecIntoIter Bool).Yields x.1.snd (rest.map (·.2)) ∧ ∃ t : Selection,
      x.2 = (t.names,t.local,t.ordered,t.zero,t.anti,t.nonzero,t.last,t.msvc,t.gnu_ld,t.auto_imports_loaded,t.imports,t.strong) ∧
      t.last = s.last ∧ t.msvc = s.msvc ∧ t.gnu_ld = false ∧ t.imports = s.imports ∧
      Kept objects prefer (Slow pre) t (chosen objects s.last s.msvc prefer (heard objects s.msvc code (pre.map (·.1.1)))))
    (fun r => ∃ on, ∀ s' : Selection, s'.names = r.1 → s'.local = r.2.1 → s'.zero = r.2.2.2.1 → s'.anti = r.2.2.2.2.1 → s'.nonzero = r.2.2.2.2.2.1 → s'.last = s.last →
        Kept objects prefer on s' (chosen objects s.last s.msvc prefer (heard objects s.msvc code (zs.map (·.1.1))))) ?_ ?_ h
  swap
  · exact ⟨[],zs,rfl,one,two,s,rfl,rfl,rfl,gnu,rfl,empty.fewer fun _ _ => trivial⟩
  rintro ⟨i,x⟩ y ⟨pre,rest,e,y1,y2,t,rfl,l_,m_,g_,i_,kept⟩ step
  dsimp only at y1 y2
  change Selection.insert_groups_loop1.body order objects prefer imports i t.names t.local t.ordered t.zero t.anti t.nonzero t.last t.msvc t.gnu_ld t.auto_imports_loaded t.imports t.strong = ok y at step
  unfold Selection.insert_groups_loop1.body at step
  obtain ⟨⟨o,i'⟩,nxt,step⟩ := bound step
  rcases next_two y1 y2 nxt with ⟨rfl,rfl⟩ | ⟨⟨⟨a,several⟩,quickly⟩,rest',rfl,rfl,y1',y2'⟩
  · cases ok_injective step
    refine ⟨Slow pre,fun s' n lo z a c l => ?_⟩
    rw [List.append_nil] at e
    subst e
    exact ⟨by rw [n]; exact kept.names,by rw [a]; exact kept.anti,by rw [z,l.trans l_.symm]; exact kept.zero,by rw [z,l.trans l_.symm]; exact kept.due,by rw [c]; exact kept.cache,by rw [n]; exact kept.once,by rw [lo]; exact kept.listed,by rw [z,a,lo]; exact kept.places⟩
  · have mem : ((a,several),quickly) ∈ zs := by rw [e]; simp
    have quicks := quick
    have quick := quick _ mem
    have again : zs.map (·.1) = pre.map (·.1) ++ (a,several)::rest'.map (·.1) := by rw [e,List.map_append,List.map_cons]
    have e' : zs = (pre ++ [((a,several),quickly)]) ++ rest' := by rw [e,List.append_assoc]; rfl
    have snoc : (pre ++ [((a,several),quickly)]).map (·.1.1) = pre.map (·.1.1) ++ [a] := by rw [List.map_append]; rfl
    have step : (if quickly = true then _ else _) = ok y := step
    cases quickly with
    | true =>
      rw [ite_eq_left rfl] at step
      obtain ⟨⟨old,hm⟩,inserted,step⟩ := bound step
      obtain ⟨search,no,public_,one_⟩ := quick rfl
      have before := alone again one_
      have new : chosen objects s.last s.msvc prefer (heard objects s.msvc code (pre.map (·.1.1))) a.name = none := chosen_none fun b m => by
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
        exact before z.1 (List.mem_map_of_mem mz)
      have ks := quick_ok (fun a b => compares a b) kept new search (not_own public_) inserted
      have skip : ¬Skips objects s.msvc code a := by
        rintro (⟨_,w⟩ | w | ⟨_,w,_⟩)
        · unfold is_own_slot at w
          rw [ite_eq_right (show ¬a.search = bald_coff_types.IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY from search)] at w
          cases ok_injective w
        · exact no w
        · exact search w
      have ks : ∀ ord, Kept objects prefer (Slow (pre ++ [((a,several),true)])) {t with names := hm, ordered := ord}
          (chosen objects s.last s.msvc prefer (heard objects s.msvc code ((pre ++ [((a,several),true)]).map (·.1.1)))) := fun ord => by
        rw [snoc,chosen_snoc,ite_eq_right skip]
        rw [show after objects t.last t.msvc prefer = after objects s.last s.msvc prefer by rw [l_,m_]] at ks
        have := ks.fewer (on' := Slow (pre ++ [((a,several),true)])) fun n w =>
          ⟨fun z mz => w z (List.mem_append_left _ mz),fun x => by have := w _ (List.mem_append_right _ List.mem_cons_self) x.symm; cases this⟩
        exact ⟨this.names,this.anti,this.zero,this.due,this.cache,this.once,this.listed,this.places⟩
      have step : (if order = true then _ else _) = ok y := step
      cases order with
      | true =>
        rw [ite_eq_left rfl] at step
        obtain ⟨v2,_,step⟩ := bound step
        cases ok_injective step
        exact ⟨_,rest',e',y1',y2',{t with names := hm, ordered := v2},rfl,l_,m_,g_,i_,ks _⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at step
        cases ok_injective step
        exact ⟨_,rest',e',y1',y2',{t with names := hm},rfl,l_,m_,g_,i_,ks _⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at step
      obtain ⟨t',inserted,step⟩ := bound step
      cases ok_injective step
      refine ⟨_,rest',e',y1',y2',t',rfl,?_⟩
      have fewer : ∀ n, Slow (pre ++ [((a,several),false)]) n → Slow pre n := fun n w z mz => w z (List.mem_append_left _ mz)
      rw [snoc,chosen_snoc]
      rcases insert_imported_ok (s := t) g_ ⟨ready.1,by rw [i_]; exact ready.2⟩ inserted with ⟨w,rfl⟩ | ⟨w,ran⟩
      · rw [m_] at w
        rw [ite_eq_left w]
        exact ⟨l_,m_,g_,i_,kept.fewer fewer⟩
      · rw [m_] at w
        rw [ite_eq_right w]
        have slow : Slow pre a.name := by
          intro z mz name_
          cases q : z.2 with
          | false => rfl
          | true =>
            obtain ⟨_,_,_,one_⟩ := quicks z (by rw [e]; exact List.mem_append_left _ mz) q
            rw [name_] at one_
            exact (alone again one_ z.1 (List.mem_map_of_mem mz) name_).elim
        obtain ⟨⟨l',m',g',i''⟩,kept'⟩ := insert_keeps (s := t) g_ (plain _ mem) slow kept ran
        rw [l_,m_] at kept'
        exact ⟨l'.trans l_,m'.trans m_,g',i''.trans i_,kept'.fewer fewer⟩

/-- What Bald finds out about each alias at the same time. -/
def is_choice (objects : Objects (σ := σ)) (fresh : Bool) (code : Code) (p : Alias × Bool) : Result Bool := do
  let t ← target objects p.1
  if fresh = true then do
    if (!p.2) = true then do
      if (p.1.search != anti) = true then do
        if t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL then do
          let b ← std.collections.hash.map.HashMap.contains_key (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global) (Slice.Insts.CoreCmpEq core.cmp.EqU8) code p.1.name
          ok (!b)
        else ok false
      else ok false
    else ok false
  else ok false

theorem choice_is (order : Bool) (objects : Objects (σ := σ)) (fresh : Bool) (code : Code) (p : Alias × Bool) :
    (Selection.insert_groups.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairAliasBoolBool order).call (objects,fresh,code) p = is_choice objects fresh code p := by
  change Selection.insert_groups.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairAliasBoolBool.call order (objects,fresh,code) p = _
  obtain ⟨a,several⟩ := p
  unfold Selection.insert_groups.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairAliasBoolBool.call is_choice target
  cases several <;> cases fresh <;> simp [Shared0Bool.Insts.CoreOpsBitNotBool.not]

#print axioms choice_is

theorem choice_ok {objects : Objects (σ := σ)} {fresh : Bool} {code : Code} {p : Alias × Bool} (h : is_choice objects fresh code p = ok true) :
    p.2 = false ∧ p.1.search ≠ anti ∧ ¬Coded code p.1.name ∧ Open objects p.1 := by
  unfold is_choice at h
  obtain ⟨t,at_,h⟩ := bound h
  split at h
  · split at h
    · rename_i sv
      split at h
      · rename_i search
        split at h
        · rename_i ext
          obtain ⟨b2,has,h⟩ := bound h
          obtain ⟨o,get,has⟩ := bound has
          have get := coded_get get
          have has := ok_injective has
          have h := ok_injective h
          refine ⟨by simpa using sv,by simpa using search,fun w => ?_,t,at_,ext⟩
          have := get.mpr w
          rw [← has,this] at h
          simp at h
        · cases ok_injective h
      · cases ok_injective h
    · cases ok_injective h
  · cases ok_injective h

/-- **What `distinct` has to do:** leave out only aliases that repeat another one. It isn't translated, since its closure for `NameMap::from_groups` gets `&mut`. -/
def Thins (par : bald_par.Par) (objects : Objects (σ := σ)) : Prop :=
  ∀ groups out, distinct.distinct par objects groups = ok out → Thin objects (groups.val.map (·.val)).flatten out.val

open Classical in
/-- **`insert_groups`: Bald gives each name the fallback of the alias that one gets by going through the aliases of all files in order** and leaving out those that import
records replace. `thins` is what the shortcut for large links has to do. -/
theorem insert_groups_ok {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {prefer : Bool} {imports} {code : Code}
    {s s' : Selection} (gnu : s.gnu_ld = false) (ready : Ready s imports code) (empty : Kept objects prefer (fun _ => True) s fun _ => none)
    (thins : Thins par objects) (plain : ∀ a ∈ (groups.val.map (·.val)).flatten, Plain (σ := σ) a)
    (h : Selection.insert_groups order s par objects groups prefer imports = ok s') :
    Once s'.names ∧ ∀ n, let kept := chosen objects s.last s.msvc prefer (heard objects s.msvc code (groups.val.map (·.val)).flatten) n
      find s'.names n = kept.map (·.fallback) ∧ ((find s'.anti n).isSome = true ↔ ∃ a, kept = some a ∧ a.search = anti) ∧
        (named n s'.local.val).filter (fun a => decide (Own objects a)) = kept.toList.filter fun a => decide (Own objects a) := by
  unfold Selection.insert_groups at h
  rw [ite_eq_right (by rw [gnu]; exact Bool.false_ne_true)] at h
  obtain ⟨out,thinned,h⟩ := bound h
  have thin := thins _ _ thinned
  obtain ⟨fresh,_,h⟩ := bound h
  obtain ⟨c,made,h⟩ := bound h
  cases code_ok ready made
  obtain ⟨i,iter_,h⟩ := bound h
  cases ok_injective iter_
  obtain ⟨ml,len_,h⟩ := bound h
  cases ok_injective len_
  obtain ⟨m,map_,h⟩ := bound h
  cases ok_injective map_
  obtain ⟨quickly,asked,h⟩ := bound h
  have calls := ParLaws.collect_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Alias × Bool)))
    (xs := out.val) (ParLaws.gives_iter par out.slice) _ _ asked
  obtain ⟨len,calls⟩ := each_zip calls
  obtain ⟨names,room,h⟩ := bound h
  cases ok_injective room
  obtain ⟨ord,_,h⟩ := bound h
  obtain ⟨ii,into,h⟩ := bound h
  cases ok_injective into
  obtain ⟨it,zipped,h⟩ := bound h
  obtain ⟨r,ran,h⟩ := bound h
  cases ok_injective h
  have it_ : it = ⟨out,quickly⟩ := by
    unfold Iterator.zip.trait_default Iterator.zip.default at zipped
    obtain ⟨b,into,zipped⟩ := bound zipped
    cases ok_injective into
    exact (ok_injective zipped).symm
  have firsts_ : (out.val.zip quickly.val).map (·.1) = out.val := List.map_fst_zip (by omega)
  have seconds_ : (out.val.zip quickly.val).map (·.2) = quickly.val := List.map_snd_zip (by omega)
  have flagged : ∀ p ∈ out.val, p.1 ∈ (groups.val.map (·.val)).flatten ∧ (p.2 = false → (out.val.filter fun q => decide (q.1.name = p.1.name)) = [p]) := fun p mem => by
    have here : p ∈ out.val.filter fun q => decide (q.1.name = p.1.name) := List.mem_filter.mpr ⟨mem,by simp⟩
    rcases thin p.1.name with e | ⟨a,ma,e,_⟩
    · rw [e] at here
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp here
      exact ⟨(List.mem_filter.mp ma).1,fun w => by cases w⟩
    · rw [e] at here
      cases List.mem_singleton.mp here
      exact ⟨(List.mem_filter.mp ma).1,fun _ => e⟩
  obtain ⟨on,done⟩ := loop_ok (s := {s with ordered := ord}) (zs := out.val.zip quickly.val) gnu ready ⟨empty.names,empty.anti,empty.zero,empty.due,empty.cache,empty.once,empty.listed,empty.places⟩
    (fun z mem => plain _ (flagged z.1 (List.of_mem_zip mem).1).1)
    (fun z mem w => by
      obtain ⟨sv,search,no,public_⟩ := choice_ok (fresh := fresh) (p := z.1) ((choice_is order _ _ _ _).symm.trans ((calls z mem).trans (congrArg ok w)))
      rw [firsts_]
      exact ⟨search,no,public_,(flagged z.1 (List.of_mem_zip mem).1).2 sv⟩)
    (by rw [it_,firsts_]; exact .ofVec out) (by rw [it_,seconds_]; exact .ofVec quickly) ran
  have kept := done {s with names := r.1, «local» := r.2.1, zero := r.2.2.2.1, anti := r.2.2.2.2.1, nonzero := r.2.2.2.2.2.1} rfl rfl rfl rfl rfl rfl
  refine ⟨kept.once,fun n => ?_⟩
  have same_ := thin_same (last := s.last) (msvc := s.msvc) (prefer := prefer) (code := code) thin n
  have list_ : (out.val.zip quickly.val).map (·.1.1) = out.val.map (·.1) := by
    have := congrArg (List.map Prod.fst) firsts_
    rwa [List.map_map] at this
  rw [list_] at kept
  have n_ := kept.names n
  have a_ := kept.anti n
  have l_ := kept.listed n
  obtain ⟨same_,alike⟩ := same_
  dsimp only at n_ a_ l_ same_ ⊢
  generalize chosen objects s.last s.msvc prefer (heard objects s.msvc code (out.val.map (·.1))) n = x at *
  generalize chosen objects s.last s.msvc prefer (heard objects s.msvc code (groups.val.map (·.val)).flatten) n = y at *
  simp only [← and_assoc]
  refine ⟨?_,?_⟩
  swap
  · have first : (named n r.2.1.val).filter (fun a => decide (Own objects a)) = x.toList.filter fun a => decide (Own objects a) := by
      cases x with
      | none => rw [show named n r.2.1.val = [] from l_]; rfl
      | some d =>
        rcases l_ with e | ⟨e,no⟩
        · rw [e]; rfl
        · rw [e]; simp [no]
    rw [first]
    rcases alike with e | all
    · rw [e]
    · have none_ : ∀ o : Option Alias, (∀ a, o = some a → Open objects a) → (o.toList.filter fun a => decide (Own objects a)) = [] := fun o h => by
        cases o with
        | none => rfl
        | some a => simp [not_own (h a rfl)]
      rw [none_ x fun a h => all a (.inl h),none_ y fun a h => all a (.inr h)]
  cases x with
  | none =>
    cases y with
    | none => exact ⟨n_,by rw [← Option.isSome_map (f := (·.1)),a_]; simp⟩
    | some y => cases same_
  | some x =>
    cases y with
    | none => cases same_
    | some y =>
      obtain ⟨f,w⟩ := Prod.mk.inj (Option.some.inj same_)
      refine ⟨by rw [n_]; exact congrArg some f,?_⟩
      rw [← Option.isSome_map (f := (·.1)),a_]
      by_cases z : x.search = anti <;> simp [Option.filter,z,← w]
#print axioms insert_groups_ok

/-- A new selection has nothing yet. -/
theorem empty_kept {objects : Objects (σ := σ)} {prefer : Bool} {s : Selection} (n : s.names.entries = []) (z : s.zero.entries = []) (a : s.anti.entries = []) (c : s.nonzero = none) (l : s.local.val = []) :
    Kept objects prefer (fun _ => True) s fun _ => none :=
  ⟨fun _ => by simp [find,n],fun _ => by simp [find,a,Option.filter],fun k x get => by simp [find,z] at get,fun _ _ _ w => (by cases w),fun hs w => (by rw [c] at w; cases w),by simp [Once,n],fun _ => by simp [Listed,named,l],fun k x get => by simp [find,z,a] at get⟩

/-- **The table has what the Lean linker chooses**, unless that refuses the aliases of the name: `c` and then `l` are those that aren't left out, in the order of the files. -/
theorem names_chosen {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {prefer : Bool} {imports} {code : Code}
    {s s' : Selection} (gnu : s.gnu_ld = false) (ready : Ready s imports code) (empty : Kept objects prefer (fun _ => True) s fun _ => none)
    (thins : Thins par objects) (plain : ∀ a ∈ (groups.val.map (·.val)).flatten, Plain (σ := σ) a)
    (h : Selection.insert_groups order s par objects groups prefer imports = ok s') {rule : WeakRule} (is : ruled s.last s.msvc prefer rule) {seen : Alias → Option String}
    (spelt : ∀ a b, seen a = seen b → (seen a).isSome = true → a.fallback = b.fallback) {n : Bytes} {c : Alias} {l : List Alias}
    (all : named n (heard objects s.msvc code (groups.val.map (·.val)).flatten) = c::l) (native : rule = .defined → ∀ a ∈ c::l, a.search ≠ anti ∧ ¬Strong objects a)
    {m : String} {r : Alias} (run : chooses rule m (claimed objects seen) c l = .ok r) : find s'.names n = some r.fallback := by
  have here := ((insert_groups_ok gnu ready empty thins plain h).2 n).1
  have folds : ∀ (l : List Alias) (d : Alias), l.foldl (turn objects s.last s.msvc prefer) (some d) = some (takes objects s.last s.msvc prefer d l) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih => intro d; exact ih _
  rw [here,chosen,fold_named,all]
  change Option.map _ (l.foldl (turn objects s.last s.msvc prefer) (some c)) = _
  rw [folds,chooses_same is spelt run native rfl (fun _ w => w) fun _ => rfl]
  rfl
#print axioms names_chosen

end PeWeakRust
