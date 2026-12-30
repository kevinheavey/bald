import MachoLinkIdle
import MachoLoadWalk
import MachoNameTable

/-! The order of the files in an image of the Lean linker, by `World.loads`, for a command line on which no object follows an archive. -/
open CoreLink MachoLink
namespace MachoLoadRun
open MachoLoading (World mark go_step go_append)
open MachoLoadWalk
open MachoNameTable (firsts firsts_nodup)

/-! ## The numbers of names -/

theorem idx_split {l r : List String} {n : String} (new : n ∉ l) : (l ++ n::r).idxOf? n = some l.length := by
  induction l with
  | nil => simp [List.idxOf?_cons]
  | cons a l ih =>
    rw [List.mem_cons,not_or] at new
    rw [List.cons_append,List.idxOf?_cons,ih new.2]
    simp [Ne.symm new.1]

theorem idx_get {l : List String} : ∀ {n : String} {i : Nat}, l.idxOf? n = some i → l[i]? = some n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro n i h
    rw [List.idxOf?_cons] at h
    by_cases e : a = n
    · simp only [e,beq_self_eq_true,ite_true,Option.some.injEq] at h; subst h; simp [e]
    · have : (a == n) = false := by simpa using e
      simp only [this,Bool.false_eq_true,ite_false,Option.map_eq_some_iff] at h
      obtain ⟨j,hj,rfl⟩ := h
      simpa using ih hj

/-! ## The world of a command line -/

/-- What the archive members define, as the archives' indexes list it: a name, the member, and the archive's place. -/
def offers (z : List Candidate) : List (String × Nat × Nat) := z.zipIdx.flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)

def names (z : List Candidate) : List String := firsts [] ((offers z).map (·.1))

/-- Archive members come first, and then the other files. -/
def file (e z : List Candidate) (m : Nat) : Candidate := (z ++ e)[m]?.getD (.new "" (.error "") false 0)

/-- Whether a library that comes earlier has the name, as `Choosing.provided` says it. -/
def provided (r : Resolved) (name : String) (position : Nat) : Bool := (r.offered[name]?).any fun x => !x.provider.weak && decide (x.position < position)

def setting (r : Resolved) (e z : List Candidate) : Setting :=
  let number := fun n => (names z).idxOf? n
  let asked := fun (d : Demand) => if d.pulls then number d.name else none
  { number, provided := provided r, file := file e z
    w := {
      definer := fun i => (names z)[i]?.bind fun n => ((offers z).find? (·.1 == n)).bind fun x => if provided r n x.2.2 then none else some x.2.1
      defines := fun m => (file e z m).summary.offers.toList.filterMap fun o => number o.name
      refers := fun m => (file e z m).summary.demands.toList.filterMap asked } }

variable {r : Resolved} {e z : List Candidate}

theorem fine : (setting r e z).Fine where
  apart {a b i} x y := by
    have := idx_get (l := names z) x
    rw [idx_get (l := names z) y] at this
    exact (Option.some.inj this).symm
  defines m n i is := by
    simp only [setting,List.mem_filterMap,Array.mem_toList_iff]
    constructor
    · rintro ⟨o,ho,h⟩
      refine ⟨o,ho,?_⟩
      have := idx_get h
      rw [idx_get (l := names z) is] at this
      exact (Option.some.inj this).symm
    · rintro ⟨o,ho,rfl⟩; exact ⟨o,ho,is⟩
  refers m := rfl

/-- Members of a later archive have no better claim to a name that a library has. -/
theorem provided_later {n : String} {p q : Nat} (h : provided r n p = true) (le : p ≤ q) : provided r n q = true := by
  unfold provided at *
  cases x : r.offered[n]? with
  | none => simp [x] at h
  | some y =>
    simp only [x,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨h.1,by omega⟩

/-- Reading the archives' indexes registers the names in the order of their numbers. -/
theorem offers_same (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2) {es : List Task} {fs : List MachoLoading.Task} {reading : List Nat} :
    ∀ (todo before : List (String × Nat × Nat)) (seen : List String), offers z = before ++ todo → (∀ x ∈ before, x.1 ∈ seen) → (∀ n ∈ seen, n ∈ before.map (·.1)) →
    names z = seen ++ firsts seen (todo.map (·.1)) → Same (setting r e z) (fun i => decide (i < (names z).length)) reading es fs →
    Same (setting r e z) (fun i => decide (i < seen.length)) reading (todo.map (fun x => .offer x.1 x.2.1 x.2.2) ++ es)
      ((List.range' seen.length ((names z).length - seen.length)).map .register ++ fs) := by
  intro todo
  induction todo with
  | nil =>
    intro before seen _ _ _ all rest
    simp only [List.map_nil,firsts,List.append_nil] at all
    rw [all] at rest ⊢
    simpa using rest
  | cons x todo ih =>
    intro before seen split old back all rest
    have split' : offers z = (before ++ [x]) ++ todo := by rw [split]; simp
    simp only [List.map_cons,firsts] at all
    by_cases there : x.1 ∈ seen
    · rw [ite_eq_left there] at all
      obtain ⟨l,r',eq⟩ := List.append_of_mem there
      -- The name is known, so a member before this one had it.
      have nodup : (names z).Nodup := by have := firsts_nodup ((offers z).map (·.1)) [] .nil; rw [List.nil_append] at this; exact this
      have new : x.1 ∉ l := by
        rw [all,eq] at nodup
        simp only [List.append_assoc,List.nodup_append,List.cons_append] at nodup
        exact fun h => nodup.2.2 _ h _ (List.mem_cons_self) rfl
      have num : (setting r e z).number x.1 = some l.length := by
        change (names z).idxOf? x.1 = _
        rw [all,eq,List.append_assoc,List.cons_append]; exact idx_split new
      have lt : l.length < seen.length := by rw [eq]; simp
      refine .again num (by simpa using lt) ?_ (ih (before ++ [x]) seen split' (fun y hy => ?_) (fun n hn => by
        have := back n hn; simp only [List.map_append,List.mem_append]; exact .inl this) all rest)
      · obtain ⟨y,hy,name⟩ := List.mem_map.mp (back _ there)
        obtain ⟨f,found⟩ : ∃ f, (offers z).find? (·.1 == x.1) = some f := by
          apply Option.isSome_iff_exists.mp
          rw [List.find?_isSome]
          exact ⟨y,by rw [split]; simp [hy],by simpa using name⟩
        have at_ : (names z)[l.length]? = some x.1 := idx_get num
        by_cases p : provided r x.1 x.2.2 = true
        · exact .inl p
        · refine .inr ?_
          simp only [setting,at_,Option.bind_some,found]
          have first : f.2.2 ≤ x.2.2 := by
            have mem : f ∈ before := by
              have : before.find? (·.1 == x.1) = some f := by
                have some_ : (before.find? (·.1 == x.1)).isSome := by rw [List.find?_isSome]; exact ⟨y,hy,by simpa using name⟩
                rw [split,List.find?_append] at found
                obtain ⟨f',hf'⟩ := Option.isSome_iff_exists.mp some_
                rw [hf'] at found ⊢; simpa using found
              exact List.mem_of_find?_eq_some this
            rw [split] at sorted
            exact (List.pairwise_append.mp sorted).2.2 f mem x (by simp)
          have : ¬ provided r x.1 f.2.2 = true := fun h => p (provided_later h first)
          simp [this]
      · rw [List.mem_append,List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact old y hy
        · exact there
    · rw [ite_eq_right there] at all
      have all' : names z = (seen ++ [x.1]) ++ firsts (seen ++ [x.1]) (todo.map (·.1)) := by rw [all]; simp
      have num : (setting r e z).number x.1 = some seen.length := by
        change (names z).idxOf? x.1 = _
        rw [all]; exact idx_split there
      have more : (names z).length - seen.length = ((names z).length - (seen.length+1)) + 1 := by
        have : seen.length + 1 ≤ (names z).length := by rw [all]; simp
        omega
      rw [more,List.range'_succ,List.map_cons,List.map_cons,List.cons_append,List.cons_append]
      refine .register num (by simp) ?_ ?_
      · have found : (offers z).find? (·.1 == x.1) = some x := by
          rw [split,List.find?_append,List.find?_eq_none.mpr (fun y hy h => there (by simpa using (beq_iff_eq.mp h) ▸ old y hy))]
          simp
        have at_ : (names z)[seen.length]? = some x.1 := idx_get num
        simp only [setting,at_,Option.bind_some,found]
      · have := ih (before ++ [x]) (seen ++ [x.1]) split' (fun y hy => by
            rw [List.mem_append,List.mem_singleton] at hy
            rcases hy with hy | rfl
            · simp [old y hy]
            · simp) (fun n hn => by
            rw [List.mem_append,List.mem_singleton] at hn
            rcases hn with hn | rfl
            · simp only [List.map_append,List.mem_append]; exact .inl (back n hn)
            · simp) all' rest
        rw [List.length_append,List.length_singleton] at this
        have same : mark (fun i => decide (i < seen.length)) seen.length = fun i => decide (i < seen.length+1) := by
          funext i
          unfold mark
          by_cases a : i = seen.length <;> by_cases b : i < seen.length <;> simp [a,b] <;> omega
        rw [same]; exact this

/-! ## The Lean linker's list of work -/

/-- What `Resolved.run` does with one file. -/
def gather (acc : Pool Task × List (List Task)) (c : Candidate) : Pool Task × List (List Task) :=
  if c.always then (acc.1,c.tasks :: acc.2)
  else (acc.1.push (some c.tasks),(c.summary.offers.toList.map fun o => .offer o.name acc.1.size c.position) :: acc.2)

theorem gather_files : ∀ (e : List Candidate) (acc : Pool Task × List (List Task)), (∀ c ∈ e, c.always = true) →
    e.foldl gather acc = (acc.1,(e.map (·.tasks)).reverse ++ acc.2) := by
  intro e
  induction e with
  | nil => intro acc _; rfl
  | cons c e ih =>
    intro acc h
    rw [List.foldl_cons,ih _ fun x hx => h x (by simp [hx])]
    simp [gather,h c (by simp)]

theorem gather_members : ∀ (z : List Candidate) (acc : Pool Task × List (List Task)), (∀ c ∈ z, c.always = false) →
    z.foldl gather acc = (acc.1 ++ (z.map fun c => some c.tasks).toArray,
      ((z.zipIdx acc.1.size).map fun (c,m) => c.summary.offers.toList.map fun o => .offer o.name m c.position).reverse ++ acc.2) := by
  intro z
  induction z with
  | nil => intro acc _; simp
  | cons c z ih =>
    intro acc h
    rw [List.foldl_cons,ih _ fun x hx => h x (by simp [hx])]
    simp [gather,h c (by simp),List.zipIdx_cons]

theorem gathered (e z last : List Candidate) (he : ∀ c ∈ e, c.always = true) (hz : ∀ c ∈ z, c.always = false) (hl : ∀ c ∈ last, c.always = true) :
    ((e ++ z ++ last).foldl gather (#[],[])).1 = (z.map fun c => some c.tasks).toArray ∧
    ((e ++ z ++ last).foldl gather (#[],[])).2.reverse.flatten = e.flatMap (·.tasks) ++ ((offers z).map (fun x => .offer x.1 x.2.1 x.2.2) ++ last.flatMap (·.tasks)) := by
  rw [List.foldl_append,List.foldl_append,gather_files e _ he,gather_members z _ hz,gather_files last _ hl]
  refine ⟨by simp,?_⟩
  simp only [List.append_nil,List.reverse_append,List.reverse_reverse,List.flatten_append,List.append_assoc]
  rw [← List.flatMap_def]
  congr 1
  rw [← List.flatMap_def,← List.flatMap_def,offers,List.map_flatMap]
  simp [Function.comp_def]

/-! ## The same work in numbers -/

theorem file_member {m : Nat} {c : Candidate} (h : z[m]? = some c) : file e z m = c := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  simp [file,List.getElem?_append_left lt,h]

theorem file_other (k : Nat) : file e z (z.length+k) = (e[k]?).getD (.new "" (.error "") false 0) := by
  simp [file,List.getElem?_append_right]

theorem others_same {known : Nat → Bool} {reading : List Nat} {es : List Task} {fs : List MachoLoading.Task}
    (rest : Same (setting r e z) known reading es fs) : ∀ (todo tail : List Candidate) (k : Nat), e.drop k = todo ++ tail →
    Same (setting r e z) known reading (todo.flatMap (·.tasks) ++ es) ((List.range' (z.length+k) todo.length).flatMap (setting r e z).w.work ++ fs) := by
  intro todo
  induction todo with
  | nil => intro tail k _; simpa using rest
  | cons c todo ih =>
    intro tail k from_
    have at_ : e[k]? = some c := by
      have := congrArg (·[0]?) from_
      simpa using this
    have next : e.drop (k+1) = todo ++ tail := by rw [← List.drop_drop,from_]; rfl
    have is : (setting r e z).file (z.length+k) = c := by
      change file e z _ = _
      rw [file_other,at_]; rfl
    have := (ih tail (k+1) next).file fine (z.length+k)
    rw [is] at this
    simpa [List.range'_succ,Nat.add_assoc] using this

/-- Before anything is read, both have the same. -/
theorem start_like {start : Resolved} {lax : Bool} (new : start.table = {}) (none_ : start.files = #[]) :
    Like (setting start e z) lax [] [] [] { resolved := start, lax } (z.map fun c => some c.tasks).toArray {} ((setting start e z).w.pool z.length) := by
  refine ⟨rfl,⟨by rw [new]; exact Table.empty_settled,by simp,by simp⟩,fun n => ?_,fun _ _ => rfl,fun m => ?_,by simp,by simp [none_],by simp,rfl,rfl,rfl⟩
  · cases (setting start e z).number n <;> simp
  · unfold World.pool Pool.work?
    by_cases lt : m < z.length
    · refine .inr ⟨?_,by simp [lt]⟩
      rw [show (setting start e z).file m = file e z m from rfl,file_member (List.getElem?_eq_getElem lt)]
      simp [lt]
    · exact .inl ⟨by simp [Nat.not_lt.mp lt],by simp [lt]⟩

theorem files_read {files : Array ObjectFile} {ms : List Nat} {g : Nat → Candidate} (size : files.size = ms.length) (are : ∀ (k m : Nat), ms[k]? = some m → ∃ f, (g m).file = .ok f ∧ files[k]? = some f) :
    files.toList.map some = ms.map fun m => (g m).file.toOption := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map,List.getElem?_map,Array.getElem?_toList]
  cases at_ : ms[k]? with
  | some m => obtain ⟨f,is,h⟩ := are k m at_; rw [h]; simp [is,Except.toOption]
  | none => rw [Array.getElem?_eq_none (by rw [size]; exact List.getElem?_eq_none_iff.mp at_)]; rfl

/-- What the linker's choice has of a walk. Its numbers of files are those in the order of reading. -/
structure Kept (c : Choosing) (t : MachoLoading.State) (g : Nat → Candidate) : Prop where
  size : c.resolved.files.size = t.loaded.length
  files : c.resolved.files.toList.map some = t.loaded.map fun m => (g m).file.toOption
  /-- Those that ended, in this order. -/
  done : c.done.toList.map (fun k : Nat => t.loaded[k]?) = t.placed.map some
  places : c.places.toList = t.loaded.map fun m => (g m).place

/-- **The Lean linker loads and places the files as the walk on numbers does**, if no object follows an archive but those in `last`, which the linker makes itself. -/
theorem run_is {start : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} {last : List Candidate} (few : rules.overrides = false) (line : rules.byPlace = false)
    (split : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = e ++ z ++ last) (he : ∀ c ∈ e, c.always = true) (hz : ∀ c ∈ z, c.always = false) (hl : ∀ c ∈ last, c.always = true)
    (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2) (new : start.table = {}) (none_ : start.files = #[]) (ok : Resolved.run start pools roots rules = .ok r) :
    ∃ t left, (setting start (e ++ last) z).w.walk.go {} ((setting start (e ++ last) z).w.pool z.length)
        ((roots.filterMap (setting start (e ++ last) z).number).map .refer ++ ((List.range' z.length e.length).flatMap (setting start (e ++ last) z).w.work ++
          (List.range (names z).length).map .register) ++ (List.range' (z.length+e.length) last.length).flatMap (setting start (e ++ last) z).w.work) [] = .ok (t,left) ∧
      (∀ c pool, start.walked pools roots rules.lax = .ok (c,pool) → Kept c t (file (e ++ last) z)) ∧
      r.files.toList.map some = t.placed.map fun m => (file (e ++ last) z m).file.toOption := by
  have numbers : ∀ m, (setting start (e ++ last) z).file m = file (e ++ last) z m := fun _ => rfl
  rw [Resolved.run_walked] at ok
  obtain ⟨⟨c,rest⟩,walked,ok⟩ := bind_ok.mp ok
  have go := walked
  unfold Resolved.walked at go
  simp only [split] at go
  rw [show (e ++ z ++ last).foldl (init := ((#[],[]) : Pool Task × List (List Task))) (fun (pool,work) c =>
      if c.always then (pool,c.tasks :: work)
      else (pool.push (some c.tasks),(c.summary.offers.toList.map fun o => .offer o.name pool.size c.position) :: work)) = (e ++ z ++ last).foldl gather (#[],[]) from rfl] at go
  obtain ⟨pool_is,work_is⟩ := gathered e z last he hz hl
  simp only [pool_is,work_is] at go
  have finish : c.finish rules rest = .ok c := by unfold Choosing.finish; simp only [few]; rfl
  simp only [finish] at ok
  cases ok
  have front : Same (setting start (e ++ last) z) (fun _ => false) []
      ((roots.map fun name => .need ⟨name,0,true,true⟩) ++ (e.flatMap (·.tasks) ++ ((offers z).map (fun x => .offer x.1 x.2.1 x.2.2) ++ last.flatMap (·.tasks))))
      ((roots.filterMap (setting start (e ++ last) z).number).map .refer ++ ((List.range' z.length e.length).flatMap (setting start (e ++ last) z).w.work ++
        (List.range (names z).length).map .register) ++ (List.range' (z.length+e.length) last.length).flatMap (setting start (e ++ last) z).w.work) := by
    have after := others_same (r := start) (e := e ++ last) (z := z) (known := fun i => decide (i < (names z).length)) (reading := []) .nil last [] e.length (by simp)
    simp only [List.append_nil] at after
    have there := offers_same (r := start) (e := e ++ last) (reading := []) sorted (offers z) [] [] rfl (by simp) (by simp) rfl after
    simp only [List.length_nil,Nat.sub_zero,Nat.not_lt_zero,decide_false] at there
    have := (others_same there e last 0 rfl).needs (roots.map fun name => ⟨name,0,true,true⟩)
    rw [List.map_map,List.filterMap_map] at this
    rw [List.range_eq_range']
    simp only [List.append_assoc]
    exact this
  obtain ⟨ss,ds,reading,t,left,run,like'⟩ := go_is fine (start_like new none_) front go
  refine ⟨t,left,run,fun c' pool' h => ?_,?_⟩
  · rw [walked] at h
    cases h
    exact ⟨like'.size,files_read like'.size like'.files,like'.done,like'.places⟩
  simp only [Resolved.reorder,Choosing.order,line,Bool.false_eq_true,ite_false,Array.toList_filterMap]
  have done := like'.done
  -- Each number in `done` leads to a file of `placed`.
  generalize c.done.toList = ks at done
  generalize t.placed = ms at done
  induction ks generalizing ms with
  | nil => cases ms with | nil => rfl | cons => simp at done
  | cons k ks ih =>
    cases ms with
    | nil => simp at done
    | cons m ms =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at done
      obtain ⟨f,is,at_⟩ := like'.files k m done.1
      rw [List.filterMap_cons_some at_,List.map_cons,List.map_cons,ih ms done.2]
      rw [numbers] at is; rw [is]; rfl

/-! ## Objects first -/

variable {w : World} {left : Pool MachoLoading.Task}

theorem refers_first (ids : List Nat) (rest : List MachoLoading.Task) : ∀ (s : MachoLoading.State), s.registered = (fun _ => false) →
    w.walk.go s left (ids.map .refer ++ rest) [] = w.walk.go { s with wanted := fun n => decide (n ∈ ids) || s.wanted n } left rest [] := by
  induction ids with
  | nil => intro s _; simp
  | cons i ids ih =>
    intro s none_
    rw [List.map_cons,List.cons_append,go_step]
    have quiet : (w.step s (.refer i)).2 = [] := by simp [World.step,none_]
    rw [quiet]
    refine (ih (w.step s (.refer i)).1 none_).trans ?_
    have : (fun n => decide (n ∈ ids) || (w.step s (.refer i)).1.wanted n) = fun n => decide (n ∈ i::ids) || s.wanted n := by
      funext n; simp only [World.step,mark,List.mem_cons]
      by_cases a : n = i <;> by_cases b : n ∈ ids <;> simp [a,b]
    rw [this]; rfl

theorem works_first (ms : List Nat) (rest : List MachoLoading.Task) : ∀ (s : MachoLoading.State), s.registered = (fun _ => false) →
    w.walk.go s left (ms.flatMap w.work ++ rest) [] = w.walk.go { s with
      defined := fun n => decide (n ∈ ms.flatMap w.defines) || s.defined n, wanted := fun n => decide (n ∈ ms.flatMap w.refers) || s.wanted n,
      loaded := s.loaded ++ ms, placed := s.placed ++ ms } left rest [] := by
  induction ms with
  | nil => intro s _; simp
  | cons m ms ih =>
    intro s none_
    simp only [List.flatMap_cons,World.work,List.cons_append,List.append_assoc,List.nil_append]
    rw [go_step]
    change w.walk.go (w.step s (.start m)).1 left ((w.refers m).map .refer ++ (.finish m :: (ms.flatMap w.work ++ rest))) [] = _
    rw [refers_first _ _ (w.step s (.start m)).1 none_,go_step]
    let s1 : MachoLoading.State := ⟨fun n => decide (n ∈ w.defines m) || s.defined n,fun n => decide (n ∈ w.refers m) || s.wanted n,s.registered,s.loaded ++ [m],s.placed ++ [m]⟩
    change w.walk.go s1 left (ms.flatMap w.work ++ rest) [] = _
    refine (ih s1 none_).trans ?_
    congr 1
    simp only [s1,MachoLoading.State.mk.injEq,List.append_assoc,List.singleton_append,and_true]
    refine ⟨funext fun n => ?_,funext fun n => ?_⟩
    · by_cases a : n ∈ w.defines m <;> by_cases b : n ∈ ms.flatMap w.defines <;> simp [a,b,List.mem_append]
    · by_cases a : n ∈ w.refers m <;> by_cases b : n ∈ ms.flatMap w.refers <;> simp [a,b,List.mem_append]

/-- What was loaded before makes no difference. -/
theorem go_after (a : List Nat) (s : MachoLoading.State) (left : Pool MachoLoading.Task) (fs : List MachoLoading.Task) {t rest}
    (ok : w.walk.go s left fs [] = .ok (t,rest)) :
    w.walk.go { s with loaded := a ++ s.loaded, placed := a ++ s.placed } left fs [] = .ok ({ t with loaded := a ++ t.loaded, placed := a ++ t.placed },rest) := by
  match fs with
  | [] => rw [Walk.go] at ok ⊢; cases ok; rfl
  | f::fs =>
    rw [go_step] at ok ⊢
    have same : w.step { s with loaded := a ++ s.loaded, placed := a ++ s.placed } f =
        ({ (w.step s f).1 with loaded := a ++ (w.step s f).1.loaded, placed := a ++ (w.step s f).1.placed },(w.step s f).2) := by
      cases f <;> simp [World.step,World.asks]
    rw [same]
    exact go_after a _ _ _ ok
termination_by (left.left,fs.length)
decreasing_by
  rcases Pool.take_left (p := left) (is := (w.step s f).2) with lt | eq
  · exact .left _ _ lt
  · simp only [eq,List.nil_append]; exact .right _ (by simp)

/-- The numbers of the other files. -/
def others (e z : List Candidate) : List Nat := List.range' z.length e.length

/-- The walk that begins with what the objects define and want does the work for the objects too. -/
theorem loads_go {start : Resolved} {ids eager wanted : List Nat} (eager_ : ∀ i, i ∈ eager ↔ i ∈ (others e z).flatMap (setting start e z).w.defines)
    (wanted_ : ∀ i, i ∈ wanted ↔ i ∈ ids ∨ i ∈ (others e z).flatMap (setting start e z).w.refers)
    {t : MachoLoading.State} (loads : (setting start e z).w.loads (names z).length z.length eager wanted [] = .ok t) :
    ∃ left, (setting start e z).w.walk.go {} ((setting start e z).w.pool z.length) (ids.map .refer ++ ((others e z).flatMap (setting start e z).w.work ++ (List.range (names z).length).map .register)) [] =
      .ok ({ t with loaded := others e z ++ t.loaded, placed := others e z ++ t.placed },left) := by
  rw [refers_first _ _ _ rfl,works_first _ _ _ rfl]
  unfold World.loads at loads
  simp only [Pool.take,Walk.run] at loads
  rw [show ∀ s p, (setting start e z).w.walk.go s p [] [] = .ok (s,p) from fun s p => by rw [Walk.go]] at loads
  obtain ⟨⟨t0,left0⟩,go0,loads⟩ := bind_ok.mp loads
  cases go0
  obtain ⟨⟨t2,left2⟩,go2,ok2⟩ := bind_ok.mp loads
  cases ok2
  have := go_after (others e z) _ _ _ go2
  let left_ : MachoLoading.State := ⟨fun n => decide (n ∈ (others e z).flatMap (setting start e z).w.defines) || false,
    fun n => decide (n ∈ (others e z).flatMap (setting start e z).w.refers) || (decide (n ∈ ids) || false),
    fun _ => false,[] ++ others e z,[] ++ others e z⟩
  have states : left_ = ⟨fun n => decide (n ∈ eager),fun n => decide (n ∈ wanted),fun _ => false,others e z ++ [],others e z ++ []⟩ := by
    simp only [left_]
    simp only [MachoLoading.State.mk.injEq,List.nil_append,List.append_nil,and_true]
    refine ⟨funext fun n => ?_,funext fun n => ?_⟩
    · rw [Bool.or_false]; exact decide_eq_decide.mpr (eager_ n).symm
    · rw [Bool.or_false,← Bool.decide_or]; exact decide_eq_decide.mpr ((or_comm).trans (wanted_ n).symm)
  refine ⟨left2,?_⟩
  change (setting start e z).w.walk.go left_ ((setting start e z).w.pool z.length) ((List.range (names z).length).map .register) [] = _
  rw [states]
  exact this

theorem others_are : (others e z).map (file e z) = e := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map,others]
  by_cases lt : k < e.length
  · rw [List.getElem?_range' lt,Nat.one_mul,Option.map_some,file_other,List.getElem?_eq_getElem lt]; rfl
  · rw [List.getElem?_eq_none (by simpa using lt),List.getElem?_eq_none (by simpa using lt)]; rfl

theorem definer_able {start : Resolved} {i m : Nat} (h : (setting start e z).w.definer i = some m) : m < z.length := by
  simp only [setting,Option.bind_eq_some_iff] at h
  obtain ⟨n,_,x,found,h⟩ := h
  split at h
  · cases h
  · cases h
    have mem := List.mem_of_find?_eq_some found
    simp only [offers,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨⟨c,k⟩,hc,o,_,rfl⟩ := mem
    have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hc)).1
    exact this

#print axioms loads_go
end MachoLoadRun
