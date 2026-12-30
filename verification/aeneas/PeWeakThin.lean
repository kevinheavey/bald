import PeWeakLists
import ParLaws

/-! A large link has the same alias in many files. Bald first leaves out those that only repeat the first of their name. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open core.iter.traits.iterator core.iter.adapters.flatten
open PartialLoop (bound)
namespace PeWeakRust

section
variable {T : Type}

private abbrev each_ (T : Type) := IteratorFlatMap (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T) (Flatten.identity (alloc.vec.Vec T))

private theorem inner {o : Option (alloc.vec.into_iter.IntoIter (alloc.vec.Vec T))} {ys : List T} (rest : (each_ T).Yields ⟨o,(),none⟩ ys)
    {j : alloc.vec.into_iter.IntoIter T} {xs : List T} (h : (IteratorVecIntoIter T).Yields j xs) : (each_ T).Yields ⟨o,(),some j⟩ (xs ++ ys) := by
  induction h with
  | @nil j k stop => exact rest.same (FlatMap.skipEmpty _ _ _ _ _ j k stop)
  | @cons j k x xs step _ ih => exact .cons (FlatMap.yieldItem _ _ _ _ _ j k x step) ih

private theorem outer {i : alloc.vec.into_iter.IntoIter (alloc.vec.Vec T)} {vs : List (alloc.vec.Vec T)} (h : (IteratorVecIntoIter (alloc.vec.Vec T)).Yields i vs) :
    (each_ T).Yields ⟨some i,(),none⟩ (vs.map (·.val)).flatten := by
  induction h with
  | @nil s t stop => exact .nil (FlatMap.finish _ _ _ s t () stop)
  | @cons s t x xs step _ ih =>
    rw [List.map_cons,List.flatten_cons]
    exact (inner ih (.ofVec x)).same (FlatMap.mapNext _ _ _ s t () () x x x step rfl rfl)

/-- `flatten` goes through all lists, one after another. -/
theorem flattened (v : alloc.vec.Vec (alloc.vec.Vec T)) : (IteratorFlatten (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T)
    (IteratorVecIntoIter T)).Yields ⟨some v,none⟩ (v.val.map (·.val)).flatten := by
  have go : ∀ {s ys}, (each_ T).Yields s ys → (IteratorFlatten (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T)
      (IteratorVecIntoIter T)).Yields ⟨s.outer,s.inner⟩ ys := by
    intro s ys h
    induction h with
    | @nil s t stop => exact .nil (t := ⟨t.outer,t.inner⟩) (by change Flatten.next _ _ _ _ = _; unfold Flatten.next; exact (congrArg (· >>= _) stop).trans (by simp))
    | @cons s t x xs step _ ih => exact .cons (by change Flatten.next _ _ _ _ = _; unfold Flatten.next; exact (congrArg (· >>= _) step).trans (by simp)) ih
  exact go (outer (.ofVec v))
end

/-- Each result is that of its call. -/
theorem each_zip {A B : Type} {f : A → Result B} : ∀ {xs : List A} {ys}, bald_par.each f xs = ok ys → xs.length = ys.length ∧ ∀ z ∈ xs.zip ys, f z.1 = ok z.2
  | [], ys, h => by cases ok_injective h; exact ⟨rfl,fun _ m => by cases m⟩
  | x::xs, ys, h => by
    obtain ⟨y,one,h⟩ := bound h
    obtain ⟨ys,rest,h⟩ := bound h
    cases ok_injective h
    obtain ⟨len,all⟩ := each_zip rest
    exact ⟨by simp [len],List.forall_mem_cons.mpr ⟨one,all⟩⟩

/-- What is collected is what an iterator yields. -/
theorem collected {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) {v}
    (run : Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) i = ok v) : v.val = xs := by
  simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok,h.contents,
    List.reverse_nil,List.nil_append] at run
  split at run
  · cases ok_injective run; simp
  · simp at run

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Other files see the symbol that the alias falls back to. -/
def Open (objects : Objects (σ := σ)) (a : Alias) : Prop := ∃ t, target objects a = ok t ∧ t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL

/-- `b` is the alias `a` in another file. -/
def Repeats (objects : Objects (σ := σ)) (a b : Alias) : Prop := b.fallback = a.fallback ∧ b.search = a.search ∧ Open objects b

/-- What the table of first aliases says of a name whose aliases it calls the same: they are, and it has the place of the first one. -/
def Firsts (objects : Objects (σ := σ)) (all : List Alias) (t : bald_pe_names.names.NameMap (σ := σ) distinct.First) : Prop :=
  ∀ n f, bald_pe_names.names.NameMap.get distinct.First.Insts.CoreMarkerCopy t n = ok (some f) → f.same = true →
    ∃ a, all[f.at.val]? = some a ∧ a.name = n ∧ ∀ b ∈ all, b.name = n → Repeats objects a b

/-- **`out` is `all`, less some aliases that only repeat the one that stays.** That one is marked `false`. -/
def Thin (objects : Objects (σ := σ)) (all : List Alias) (out : List (Alias × Bool)) : Prop := ∀ n,
  (out.filter fun p => decide (p.1.name = n)) = (named n all).map (·,true) ∨
    ∃ a ∈ named n all, (out.filter fun p => decide (p.1.name = n)) = [(a,false)] ∧ ∀ b ∈ named n all, Repeats objects a b

omit [Foreign σ] [Calls σ] in
theorem one_place {A : Type} {xs : List (Std.Usize × Alias)} {k : Std.Usize} {a : Alias} (h : Alias → A) (apart : (xs.map (·.1)).Nodup) (mem : (k,a) ∈ xs) :
    xs.filterMap (fun x => if x.1 = k then some (h x.2) else none) = [h a] := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at apart
    by_cases e : x.1 = k
    · have x_ : x = (k,a) := by
        rcases List.mem_cons.mp mem with m | m
        · exact m.symm
        · exact (apart.1 (e ▸ List.mem_map_of_mem m)).elim
      subst x_
      have none_ : xs.filterMap (fun x => if x.1 = k then some (h x.2) else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro y my
        exact ite_eq_right fun w => apart.1 (by rw [← w]; exact List.mem_map_of_mem (f := (·.1)) my)
      simp [none_]
    · have m : (k,a) ∈ xs := (List.mem_cons.mp mem).resolve_left fun w => e (by rw [← w])
      rw [List.filterMap_cons,ite_eq_right e]
      exact ih apart.2 m

/-- What Bald does with one alias, if the table has `o` for its name. -/
theorem kept_one {t : bald_pe_names.names.NameMap (σ := σ) distinct.First} {i : Std.Usize} {a : Alias} {o r}
    (get : bald_pe_names.names.NameMap.get distinct.First.Insts.CoreMarkerCopy t a.name = ok o)
    (h : distinct.unless_repeated t i a = ok r) :
    ((∀ f, o = some f → f.same = false) → r = some (a,true)) ∧ ∀ f, o = some f → f.same = true → r = if i.val = f.at.val then some (a,false) else none := by
  unfold distinct.unless_repeated at h
  obtain ⟨o',get',h⟩ := bound h
  cases ok_injective (get.symm.trans get')
  cases o with
  | none => cases ok_injective h; exact ⟨fun _ => rfl,fun _ w => by cases w⟩
  | some f =>
    have h : (if f.same = true then _ else _) = ok r := h
    by_cases w : f.same = true
    · rw [ite_eq_left w] at h
      refine ⟨fun x => ?_,fun _ is _ => ?_⟩
      · have := x f rfl; rw [w] at this; cases this
      · cases is
        have cast : (UScalar.cast .Usize f.at).val = f.at.val := by simp
        have same_ : (UScalar.cast .Usize f.at = i) ↔ i.val = f.at.val :=
          ⟨fun w => by rw [← w,cast],fun w => UScalar.eq_of_val_eq (cast.trans w.symm)⟩
        obtain ⟨c,casts,h⟩ := bound h
        cases ok_injective casts
        by_cases e : i.val = f.at.val
        · rw [ite_eq_left e]
          rw [decide_eq_true (same_.mpr e)] at h
          exact (ok_injective h).symm
        · rw [ite_eq_right e]
          rw [decide_eq_false fun x => e (same_.mp x)] at h
          exact (ok_injective h).symm
    · rw [ite_eq_right w] at h
      cases ok_injective h
      exact ⟨fun _ => rfl,fun _ is x => by cases is; exact (w x).elim⟩

#print axioms kept_one

/-- `filterMap` on the aliases of one name. -/
theorem picks_named {A : Type} {g : A → Option (Alias × Bool)} {key : A → Alias} (n : Bytes) : ∀ {xs : List A}, (∀ x ∈ xs, ∀ y, g x = some y → y.1 = key x) →
    (xs.filterMap g).filter (fun p => decide (p.1.name = n)) = (xs.filter fun x => decide ((key x).name = n)).filterMap g
  | [], _ => rfl
  | x::xs, h => by
    have ih := picks_named (xs := xs) n fun y m => h y (List.mem_cons_of_mem _ m)
    cases e : g x with
    | none =>
      rw [List.filterMap_cons,e,ih,List.filter_cons]
      split <;> simp [e]
    | some y =>
      have k := h x List.mem_cons_self y e
      rw [List.filterMap_cons,e]
      simp only [List.filter_cons,k,ih]
      split <;> simp [e]

/-- A list with nothing left out, each alias marked `true`. -/
theorem all_thin {I : Type} {it : Iterator I Alias} {i : I} {objects : Objects (σ := σ)} {all : List Alias} (yields : it.Yields i all)
    {fn : core.ops.function.FnMut Unit Alias (Alias × Bool)} (marks : ∀ x, fn.call_mut () x = ok ((x,true),())) {m v} (two : Iterator.map.default it fn i () = ok m)
    (three : Iterator.collect.default (IteratorMap it fn) (core.iter.traits.collect.FromIteratorVec (Alias × Bool)) m = ok v) : Thin objects all v.val := by
  cases ok_injective two
  rw [collected (yields.map fn () (·,true) fun x _ => marks x) three]
  refine fun n => .inl ?_
  rw [List.filter_map]
  rfl

abbrev asks (t : bald_pe_names.names.NameMap (σ := σ) distinct.First) (x : Std.Usize × Alias) := distinct.unless_repeated t x.1 x.2

/-- What a call gives. -/
noncomputable def got {A B : Type} (f : A → Result (Option B)) (x : A) : Option B := open Classical in if h : ∃ r, f x = ok r then h.choose else none

theorem each_got {A B : Type} {f : A → Result (Option B)} : ∀ {xs : List A} {rs}, bald_par.each f xs = ok rs → rs = xs.map (got f) ∧ ∀ x ∈ xs, f x = ok (got f x)
  | [], rs, h => by cases ok_injective h; exact ⟨rfl,fun _ m => by cases m⟩
  | x::xs, rs, h => by
    obtain ⟨y,one,h⟩ := bound h
    obtain ⟨ys,rest,h⟩ := bound h
    cases ok_injective h
    obtain ⟨rfl,all⟩ := each_got rest
    have y_ : got f x = y := by
      have h : ∃ r, f x = ok r := ⟨y,one⟩
      unfold got
      rw [dite_eq_left h]
      exact ok_injective (h.choose_spec.symm.trans one)
    exact ⟨by rw [List.map_cons,y_],List.forall_mem_cons.mpr ⟨by rw [y_]; exact one,all⟩⟩

/-- The aliases with their places `ys`, less those that the table leaves out. -/
theorem many_ok {objects : Objects (σ := σ)} {all : List Alias} {t} (first : Firsts objects all t) {ys : List (Std.Usize × Alias)} {out}
    (items : ys.map (·.2) = all) (places : ys.map (·.1.val) = List.range' 0 all.length) (h : bald_par.kept (asks t) ys = ok out) : Thin objects all out := by
  obtain ⟨rs,ran,h⟩ := bound h
  cases ok_injective h
  obtain ⟨rfl,calls⟩ := each_got ran
  rw [List.filterMap_map]
  change Thin objects all (ys.filterMap (got (asks t)))
  intro n
  have asked : ∀ {x}, x ∈ ys → ∃ o, bald_pe_names.names.NameMap.get distinct.First.Insts.CoreMarkerCopy t x.2.name = ok o := fun {x} mem => by
    obtain ⟨o,get,_⟩ := bound (calls x mem)
    exact ⟨o,get⟩
  rw [picks_named (key := Prod.snd) n (fun x mem y e => by
    obtain ⟨o,get⟩ := asked mem
    obtain ⟨one,two⟩ := kept_one get (calls x mem)
    by_cases w : ∀ f, o = some f → f.same = false
    · rw [one w] at e; cases e; rfl
    · push Not at w
      obtain ⟨f,is,same_⟩ := w
      rw [two f is (by simpa using same_)] at e
      split at e
      · cases e; rfl
      · cases e)]
  have named_ : named n all = (ys.filter fun x => decide (x.2.name = n)).map (·.2) := by rw [← items,named,List.filter_map]; rfl
  rw [named_]
  generalize zs_ : (ys.filter fun x => decide (x.2.name = n)) = zs
  have mz : ∀ x ∈ zs, x ∈ ys ∧ x.2.name = n := fun x mem => by
    rw [← zs_,List.mem_filter] at mem; simpa using mem
  cases zs with
  | nil => exact .inl rfl
  | cons z zs =>
    obtain ⟨my,zn⟩ := mz z List.mem_cons_self
    obtain ⟨o,get⟩ := asked my
    rw [zn] at get
    by_cases w : ∀ f, o = some f → f.same = false
    · refine .inl ?_
      rw [show ((z::zs).map (·.2)).map (·,true) = (z::zs).filterMap fun x => some (x.2,true) by rw [List.map_map]; exact List.filterMap_eq_map.symm ▸ rfl]
      refine List.filterMap_congr fun x mem => ?_
      obtain ⟨mx,xn⟩ := mz x mem
      exact (kept_one (by rw [xn]; exact get) (calls x mx)).1 w
    · push Not at w
      obtain ⟨f,is,same_⟩ := w
      have same_ : f.same = true := by simpa using same_
      subst is
      obtain ⟨a,at_,an,repeats⟩ := first n f get same_
      -- The first one is there, once.
      have len : ys.length = all.length := by rw [← items,List.length_map]
      obtain ⟨la,ga⟩ := List.getElem?_eq_some_iff.mp at_
      have ly : f.at.val < ys.length := by omega
      have y2 : ys[f.at.val].2 = a := by rw [← ga]; simp only [← items,List.getElem_map]
      have y1 : ys[f.at.val].1.val = f.at.val := by
        have := congrArg (·[f.at.val]?) places
        simpa [ly,la] using this
      have there : (ys[f.at.val].1,a) ∈ z::zs := by
        rw [← zs_,List.mem_filter]
        exact ⟨by rw [← y2]; exact List.getElem_mem ly,by simpa using an⟩
      have apart : ((z::zs).map (·.1)).Nodup := by
        have : (ys.map (·.1.val)).Nodup := by rw [places]; exact List.nodup_range'
        have : (ys.map (·.1)).Nodup := List.Nodup.of_map (·.val) (by rw [List.map_map]; exact this)
        exact this.sublist (by rw [← zs_]; exact List.filter_sublist.map _)
      refine .inr ⟨a,List.mem_map.mpr ⟨_,there,rfl⟩,?_,fun b mem => ?_⟩
      · rw [← one_place (·,false) apart there]
        refine List.filterMap_congr fun x mem => ?_
        obtain ⟨mx,xn⟩ := mz x mem
        rw [(kept_one (by rw [xn]; exact get) (calls x mx)).2 f rfl same_]
        have : x.1 = ys[f.at.val].1 ↔ x.1.val = f.at.val := ⟨fun w => by rw [w,y1],fun w => UScalar.eq_of_val_eq (w.trans y1.symm)⟩
        simp only [this]
      · obtain ⟨x,mem',rfl⟩ := List.mem_map.mp mem
        obtain ⟨mx,xn⟩ := mz x mem'
        exact repeats _ (by rw [← items]; exact List.mem_map_of_mem (f := Prod.snd) mx) xn

theorem par_ok {par : bald_par.Par} {objects : Objects (σ := σ)} {all : alloc.vec.Vec Alias} {t} (first : Firsts objects all.slice.val t) {v fm}
    {fn : core.ops.function.Fn (bald_pe_names.names.NameMap (σ := σ) distinct.First) (Std.Usize × Alias) (Option (Alias × Bool))} (is : ∀ x, fn.call t x = asks t x)
    (made : fm = ⟨⟨⟨par,all.slice⟩⟩,t⟩)
    (h : rayon.iter.ParallelIterator.collect.default (rayon.iter.filter_map.FilterMap.Insts.RayonIterParallelIterator
        (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
          (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Alias))
        fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator (Alias × Bool)) fm = ok v) : Thin objects all.val v.val := by
  subst made
  have room : all.slice.val.length ≤ Std.Usize.max := by simp
  obtain ⟨ys,num,items,places⟩ := ParLaws.numbered_ok all.slice.val 0 (by omega)
  have run := ParLaws.collect_filter_map (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Alias)
    (ParLaws.gives_iter par all.slice) num) _ _ h
  have eq : all.slice.val = all.val := rfl
  rw [eq] at first items places
  rw [show fn.call t = asks t from funext is] at run
  exact many_ok first items places run

end PeWeakRust
