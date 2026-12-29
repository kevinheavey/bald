import MachoLoading
import MachoLinkResolve
import CoreLinkClaims

/-! The walk on numbers (`MachoLoading`) is the one by which the Lean linker chooses files (`MachoLink.Choosing.walk`). -/
open CoreLink MachoLink
namespace MachoLoadWalk
open MachoLoading (World mark)

/-- What the numbers stand for. -/
structure Setting where
  w : World
  /-- Only names that some archive member defines need a number. -/
  number : String → Option Nat
  file : Nat → Candidate
  /-- Whether a library before this place on the command line has the name. -/
  provided : String → Nat → Bool

/-- The number of a name that a reference can load a member for. -/
def Setting.asked (g : Setting) (d : Demand) : Option Nat := if d.pulls then g.number d.name else none

structure Setting.Fine (g : Setting) : Prop where
  apart : ∀ {a b i}, g.number a = some i → g.number b = some i → a = b
  defines : ∀ m n i, g.number n = some i → (i ∈ g.w.defines m ↔ ∃ o ∈ (g.file m).summary.offers, o.name = n)
  refers : ∀ m, g.w.refers m = (g.file m).summary.demands.toList.filterMap g.asked

/-- The same work, while the names `known` are registered and the files `reading` are open. -/
inductive Same (g : Setting) : (Nat → Bool) → List Nat → List Task → List MachoLoading.Task → Prop
  | nil {known reading} : Same g known reading [] []
  | start {known reading m es fs} (rest : Same g known (m::reading) es fs) : Same g known reading (.start (g.file m)::es) (.start m::fs)
  | refer {known reading d i es fs} (is : g.asked d = some i) (rest : Same g known reading es fs) :
      Same g known reading (.need d::es) (.refer i::fs)
  | quiet {known reading d es fs} (is : g.asked d = none) (rest : Same g known reading es fs) : Same g known reading (.need d::es) fs
  | finish {known reading m es fs} (rest : Same g known reading es fs) : Same g known (m::reading) (.finish::es) (.finish m::fs)
  | register {known reading n m p i es fs} (is : g.number n = some i) (new : known i = false)
      (first : g.w.definer i = if g.provided n p then none else some m) (rest : Same g (mark known i) reading es fs) :
      Same g known reading (.offer n m p::es) (.register i::fs)
  | again {known reading n m p i es fs} (is : g.number n = some i) (old : known i = true) (later : g.provided n p = true ∨ g.w.definer i ≠ none)
      (rest : Same g known reading es fs) : Same g known reading (.offer n m p::es) fs
  /-- A library has the name. -/
  | given {known reading n m p es fs} (is : g.provided n p = true) (rest : Same g known reading es fs) : Same g known reading (.offer n m p::es) fs
  /-- A member can list a name twice. -/
  | twice {known reading n m p i es fs} (is : g.number n = some i) (old : known i = true) (there : g.w.definer i ≠ none)
      (rest : Same g known reading es fs) : Same g known reading (.offer n m p::es) (.register i::fs)

theorem Same.needs {g : Setting} {known reading es fs} (h : Same g known reading es fs) (ds : List Demand) :
    Same g known reading (ds.map .need ++ es) ((ds.filterMap g.asked).map .refer ++ fs) := by
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    cases is : g.asked d with
    | none => rw [List.filterMap_cons_none is]; exact .quiet is ih
    | some i => rw [List.filterMap_cons_some is]; exact .refer is ih

/-- All the work of a file. -/
theorem Same.file {g : Setting} (fine : g.Fine) {known reading es fs} (h : Same g known reading es fs) (m : Nat) :
    Same g known reading ((g.file m).tasks ++ es) (g.w.work m ++ fs) := by
  unfold Candidate.tasks World.work
  rw [fine.refers]
  simp only [List.cons_append,List.append_assoc]
  exact .start (.needs (.finish h) _)

def join (lax : Bool) : Join Claim := if lax then Claim.first else Claim.join

/-- What both know of the names. -/
structure Knows (g : Setting) (J : Join Claim) (ss : List (Summary Claim)) (ds : List Demand) (t : Table Claim) (s : MachoLoading.State) : Prop where
  table : t.Settled J ss ds
  defined : ∀ n i, g.number n = some i → (s.defined i = true ↔ ∃ x ∈ ss, ∃ o ∈ x.offers, o.name = n)
  wanted : ∀ n i, g.number n = some i → (s.wanted i = true ↔ ∃ d ∈ ds, d.name = n ∧ d.pulls = true)

/-- What the two walks have in common at each point. -/
structure Like (g : Setting) (lax : Bool) (ss : List (Summary Claim)) (ds : List Demand) (reading : List Nat) (c : Choosing) (pool : Pool Task)
    (s : MachoLoading.State) (left : Pool MachoLoading.Task) : Prop where
  mode : c.lax = lax
  names : Knows g (join lax) ss ds c.resolved.table s
  suppliers : ∀ n : String, c.suppliers[n]? = (g.number n).bind fun i => if s.registered i then g.w.definer i else none
  provided : ∀ n p, c.provided n p = g.provided n p
  pool : ∀ m, pool.work? m = none ∧ left.work? m = none ∨ pool.work? m = some (g.file m).tasks ∧ left.work? m = some (g.w.work m)
  /-- Whatever could be loaded was. -/
  calm : ∀ i, s.registered i = true → s.wanted i = true → ∀ m ∈ g.w.asks s i, left.work? m = none
  size : c.resolved.files.size = s.loaded.length
  /-- The files of the link are those that were loaded, in this order. -/
  files : ∀ (k m : Nat), s.loaded[k]? = some m → ∃ f, (g.file m).file = .ok f ∧ c.resolved.files[k]? = some f
  reading : c.reading.map (fun k : Nat => s.loaded[k]?) = reading.map some
  done : c.done.toList.map (fun k : Nat => s.loaded[k]?) = s.placed.map some
  places : c.places.toList = s.loaded.map fun m => (g.file m).place

variable {g : Setting} {lax : Bool} {ss : List (Summary Claim)} {ds : List Demand} {reading : List Nat} {c c' : Choosing} {pool : Pool Task}
  {s : MachoLoading.State} {left : Pool MachoLoading.Task}

theorem Knows.missing {J t} (h : Knows g J ss ds t s) {n : String} {i : Nat} (is : g.number n = some i) :
    t.missing n = (s.wanted i && !s.defined i) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,h.defined n i is,h.wanted n i is]
  unfold Table.missing
  rw [Table.Settled.missing h.table n]
  constructor
  · rintro ⟨a,b⟩; exact ⟨b,fun ⟨x,hx,o,ho,e⟩ => a x hx o ho e⟩
  · rintro ⟨a,b⟩; exact ⟨fun x hx o ho e => b ⟨x,hx,o,ho,e⟩,a⟩

/-- Both load the same members, if there are any. -/
theorem taken (fine : g.Fine) {known reading es fs} (h : Same g known reading es fs) {pool : Pool Task} {left : Pool MachoLoading.Task}
    (alike : ∀ m, pool.work? m = none ∧ left.work? m = none ∨ pool.work? m = some (g.file m).tasks ∧ left.work? m = some (g.w.work m)) (ms : List Nat) :
    Same g known reading ((pool.take ms).2 ++ es) ((left.take ms).2 ++ fs) ∧
    ∀ m, (pool.take ms).1.work? m = none ∧ (left.take ms).1.work? m = none ∨
      (pool.take ms).1.work? m = some (g.file m).tasks ∧ (left.take ms).1.work? m = some (g.w.work m) := by
  induction ms generalizing pool left with
  | nil => exact ⟨h,alike⟩
  | cons m ms ih =>
    unfold Pool.take
    rcases alike m with ⟨a,b⟩ | ⟨a,b⟩
    · simp only [a,b]; exact ih alike
    · simp only [a,b,List.append_assoc]
      obtain ⟨x,y⟩ := ih (pool := pool.setIfInBounds m none) (left := left.setIfInBounds m none) fun j => by
        rw [Pool.work?_taken,Pool.work?_taken]
        by_cases e : j = m
        · simp [e]
        · simpa [e] using alike j
      exact ⟨x.file fine m,y⟩

theorem still {l : List Nat} {ks ms : List Nat} (h : ks.map (fun k : Nat => l[k]?) = ms.map some) (m : Nat) : ks.map (fun k : Nat => (l ++ [m])[k]?) = ms.map some := by
  rw [← h]
  refine List.map_congr_left fun k hk => ?_
  have : l[k]? ∈ ms.map some := h ▸ List.mem_map_of_mem hk
  obtain ⟨a,_,ha⟩ := List.mem_map.mp this
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha.symm).1]

/-- After its own request nothing is left to load for a name. -/
theorem calm_self (ms : List Nat) {i : Nat} (e : ms = g.w.asks s i) : ∀ m ∈ g.w.asks s i, (left.take ms).1.work? m = none := by
  intro m hm
  obtain ⟨taken,_,which,_,rest⟩ := Pool.take_exact (p := left) (is := ms)
  rw [rest m]; split
  · rfl
  · rename_i no
    by_cases some_ : (left.work? m).isSome
    · exact absurd ((which m).mpr ⟨by rw [e]; exact hm,some_⟩) no
    · simpa using some_

theorem calm_more (ms : List Nat) {m : Nat} (h : left.work? m = none) : (left.take ms).1.work? m = none := by
  obtain ⟨taken,_,_,_,rest⟩ := Pool.take_exact (p := left) (is := ms)
  rw [rest m,h,ite_self]

/-- A name that a library has, or that an earlier member offered, is not offered again. -/
theorem nothing (h : Like g lax ss ds reading c pool s left) {n : String} {m p : Nat} {asked : List Nat}
    (why : g.provided n p = true ∨ ∃ i, g.number n = some i ∧ s.registered i = true ∧ g.w.definer i ≠ none)
    (ok : c.step (.offer n m p) = .ok (c',asked)) : c' = c ∧ asked = [] := by
  simp only [Choosing.step,h.provided] at ok
  by_cases prov : g.provided n p = true
  · rw [ite_eq_left prov] at ok; cases ok; exact ⟨rfl,rfl⟩
  · rw [ite_eq_right prov] at ok
    obtain ⟨i,num,old,there⟩ := why.resolve_left prov
    have there : c.suppliers.contains n = true := by
      rw [Std.HashMap.contains_eq_isSome_getElem?,h.suppliers,num]
      simp only [Option.bind_some,old,ite_true]
      exact Option.isSome_iff_ne_none.mpr there
    simp only [Table.offer,List.foldl_cons,List.foldl_nil,there,ite_true] at ok
    cases ok; exact ⟨rfl,rfl⟩

/-- A step of the Lean linker is a step of the other walk, or changes nothing there. -/
theorem step_is (fine : g.Fine) (h : Like g lax ss ds reading c pool s left) {e : Task} {es : List Task} {fs : List MachoLoading.Task}
    (same : Same g s.registered reading (e::es) fs) {asked : List Nat} (ok : c.step e = .ok (c',asked)) :
    ∃ ss' ds' reading' s' left' fs', Like g lax ss' ds' reading' c' (pool.take asked).1 s' left' ∧
      Same g s'.registered reading' ((pool.take asked).2 ++ es) fs' ∧ g.w.walk.go s left fs [] = g.w.walk.go s' left' fs' [] := by
  cases same with
  | @start _ _ m _ fs rest =>
    simp only [Choosing.step] at ok
    obtain ⟨f,file,ok⟩ := bind_ok.mp ok
    obtain ⟨t,add,ok⟩ := bind_ok.mp ok
    cases ok
    have add : c.resolved.table.add (join lax) { (g.file m).summary with demands := #[] } = .ok t := by rw [← h.mode]; exact add
    refine ⟨ss ++ [{ (g.file m).summary with demands := #[] }],ds,m::reading,(g.w.step s (.start m)).1,left,fs,?_,rest,MachoLoading.go_step _ _ _ _⟩
    have settled := Table.add_settled h.names.table add
    simp only [List.append_nil] at settled
    refine ⟨h.mode,⟨settled,fun n i is => ?_,h.names.wanted⟩,h.suppliers,h.provided,h.pool,fun i r want a ha => ?_,?_,fun k a ha => ?_,?_,?_,?_⟩
    · simp only [World.step,Bool.or_eq_true,decide_eq_true_eq,h.names.defined n i is,fine.defines m n i is,List.mem_append,List.mem_singleton]
      constructor
      · rintro (a | ⟨x,hx,a⟩)
        · exact ⟨_,.inr rfl,a⟩
        · exact ⟨x,.inl hx,a⟩
      · rintro ⟨x,hx | rfl,a⟩
        · exact .inr ⟨x,hx,a⟩
        · exact .inl a
    · exact h.calm i r want a (MachoLoading.asks_start m i a ha)
    · simp [World.step,h.size]
    · simp only [World.step] at ha
      by_cases lt : k < s.loaded.length
      · rw [List.getElem?_append_left lt] at ha
        obtain ⟨f',a',b⟩ := h.files k a ha
        refine ⟨f',a',?_⟩
        rw [Array.getElem?_push_lt (by rw [h.size]; exact lt)]
        rw [Array.getElem?_eq_getElem (by rw [h.size]; exact lt)] at b; exact b
      · have k_is : k = s.loaded.length := by
          have := (List.getElem?_eq_some_iff.mp ha).1
          simp at this; omega
        subst k_is
        simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at ha
        subst ha
        exact ⟨f,file,by rw [← h.size]; simp⟩
    · simp only [World.step,List.map_cons,still h.reading m]
      rw [h.size]; simp
    · exact still h.done m
    · simp [World.step,h.places]
  | @finish _ _ m _ fs rest =>
    have reads := h.reading
    simp only [Choosing.step] at ok
    split at ok
    · cases ok
    · rename_i f outer is
      cases ok
      rw [is,List.map_cons,List.map_cons,List.cons.injEq] at reads
      refine ⟨ss,ds,_,(g.w.step s (.finish m)).1,left,fs,?_,rest,MachoLoading.go_step _ _ _ _⟩
      exact ⟨h.mode,⟨h.names.table,h.names.defined,h.names.wanted⟩,h.suppliers,h.provided,h.pool,h.calm,h.size,h.files,reads.2,by simp [World.step,h.done,reads.1],h.places⟩
  | @refer _ _ d i _ fs is rest =>
    obtain ⟨pulls,num⟩ : d.pulls = true ∧ g.number d.name = some i := by
      unfold Setting.asked at is; split at is
      · rename_i a; exact ⟨a,is⟩
      · cases is
    simp only [Choosing.step] at ok
    obtain ⟨t,need,ok⟩ := bind_ok.mp ok
    cases ok
    have knows : Knows g (join lax) ss (ds ++ [d]) t (g.w.step s (.refer i)).1 := by
      refine ⟨Table.need_settled h.names.table need,h.names.defined,fun n j is' => ?_⟩
      simp only [World.step,mark,Bool.or_eq_true,decide_eq_true_eq,h.names.wanted n j is',List.mem_append,List.mem_singleton]
      constructor
      · rintro (rfl | ⟨x,hx,a⟩)
        · exact ⟨d,.inr rfl,fine.apart num is',pulls⟩
        · exact ⟨x,.inl hx,a⟩
      · rintro ⟨x,hx | rfl,a,b⟩
        · exact .inr ⟨x,hx,a,b⟩
        · rw [a] at num; exact .inl (Option.some.inj (is'.symm.trans num))
    have asks : t.supplier c.suppliers d.name = (g.w.step s (.refer i)).2 := by
      unfold Table.supplier
      rw [knows.missing num,h.suppliers,num]
      simp only [World.step,mark,World.asks,Option.bind_some]
      cases s.defined i <;> cases s.registered i <;> simp
    rw [asks]
    obtain ⟨work,pools⟩ := taken fine rest h.pool (g.w.step s (.refer i)).2
    refine ⟨ss,ds ++ [d],reading,(g.w.step s (.refer i)).1,_,_,?_,work,MachoLoading.go_step _ _ _ _⟩
    refine ⟨h.mode,knows,h.suppliers,h.provided,pools,fun j r want => ?_,h.size,h.files,h.reading,h.done,h.places⟩
    have r' : s.registered j = true := r
    by_cases e : j = i
    · subst e
      exact calm_self _ (by simp only [World.step,r',ite_true]; rfl)
    · have want : s.wanted j = true := by simpa [World.step,mark,e] using want
      exact fun a ha => calm_more _ (h.calm j r' want a ha)
  | @quiet _ _ d _ _ is rest =>
    simp only [Choosing.step] at ok
    obtain ⟨t,need,ok⟩ := bind_ok.mp ok
    cases ok
    have knows : Knows g (join lax) ss (ds ++ [d]) t s := by
      refine ⟨Table.need_settled h.names.table need,h.names.defined,fun n j is' => ?_⟩
      rw [h.names.wanted n j is']
      simp only [List.mem_append,List.mem_singleton]
      constructor
      · rintro ⟨x,hx,a⟩; exact ⟨x,.inl hx,a⟩
      · rintro ⟨x,hx | rfl,a,b⟩
        · exact ⟨x,hx,a,b⟩
        · simp [Setting.asked,b,a,is'] at is
    have none_ : ∀ m ∈ t.supplier c.suppliers d.name, pool.work? m = none := by
      intro m hm
      unfold Table.supplier at hm
      split at hm
      · rename_i miss
        rw [h.suppliers] at hm
        cases num : g.number d.name with
        | none => simp [num] at hm
        | some i =>
          rw [knows.missing num,Bool.and_eq_true,Bool.not_eq_true'] at miss
          simp only [num,Option.bind_some] at hm
          split at hm
          · rename_i r
            have := h.calm i r miss.1 m (by simpa [World.asks,miss.2] using hm)
            rcases h.pool m with x | x
            · exact x.1
            · rw [x.2] at this; cases this
          · simp at hm
      · simp at hm
    rw [MachoLoading.take_settled none_]
    exact ⟨ss,ds ++ [d],reading,s,left,fs,⟨h.mode,knows,h.suppliers,h.provided,h.pool,h.calm,h.size,h.files,h.reading,h.done,h.places⟩,rest,rfl⟩
  | @register _ _ n m p i _ fs num new first rest =>
    have nobody : c.suppliers[n]? = none := by rw [h.suppliers,num]; simp [new]
    have known (sup : Suppliers) (now : ∀ n' : String, sup[n']? = if n' = n then g.w.definer i else c.suppliers[n']?) : ∀ n' : String,
        sup[n']? = (g.number n').bind fun j => if (g.w.step s (.register i)).1.registered j then g.w.definer j else none := by
      intro n'
      rw [now n']
      split
      · rename_i e; subst e; simp [num,World.step,mark]
      · rename_i e
        rw [h.suppliers]
        cases num' : g.number n' with
        | none => rfl
        | some j =>
          have : j ≠ i := fun x => e (fine.apart num' (x ▸ num))
          simp [World.step,mark,this]
    simp only [Choosing.step,h.provided] at ok
    have calm : ∀ j, (g.w.step s (.register i)).1.registered j = true → s.wanted j = true → ∀ m ∈ g.w.asks s j,
        (left.take (g.w.step s (.register i)).2).1.work? m = none := by
      intro j r want
      by_cases e : j = i
      · subst e
        exact calm_self _ (by simp only [World.step,want,ite_true])
      · have r : s.registered j = true := by simpa [World.step,mark,e] using r
        exact fun a ha => calm_more _ (h.calm j r want a ha)
    by_cases prov : g.provided n p = true
    · rw [ite_eq_left prov] at ok
      cases ok
      rw [ite_eq_left prov] at first
      have asks : (g.w.step s (.register i)).2 = [] := by simp [World.step,World.asks,first]
      rw [asks] at calm
      refine ⟨ss,ds,reading,(g.w.step s (.register i)).1,left,fs,?_,rest,(MachoLoading.go_step _ _ _ _).trans (by rw [asks]; rfl)⟩
      exact ⟨h.mode,⟨h.names.table,h.names.defined,h.names.wanted⟩,known _ fun n' => by
        split
        · rename_i e; rw [e,nobody,first]
        · rfl,h.provided,h.pool,calm,h.size,h.files,h.reading,h.done,h.places⟩
    · rw [ite_eq_right prov] at ok first
      have fresh : c.suppliers.contains n = false := by
        rw [Std.HashMap.contains_eq_isSome_getElem?,nobody]; rfl
      simp only [Table.offer,List.foldl_cons,List.foldl_nil,fresh,Bool.false_eq_true,ite_false] at ok
      cases ok
      have asks : (if c.resolved.table.missing n = true then [m] else []).reverse = (g.w.step s (.register i)).2 := by
        rw [h.names.missing num]
        simp only [World.step,World.asks,first]
        cases s.defined i <;> cases s.wanted i <;> simp
      rw [asks]
      obtain ⟨work,pools⟩ := taken fine rest h.pool (g.w.step s (.register i)).2
      refine ⟨ss,ds,reading,(g.w.step s (.register i)).1,_,_,?_,work,MachoLoading.go_step _ _ _ _⟩
      exact ⟨h.mode,⟨h.names.table,h.names.defined,h.names.wanted⟩,known _ fun n' => by
        rw [Std.HashMap.getElem?_insert,first]
        by_cases e : n' = n
        · simp [e]
        · simp [e,Ne.symm e],h.provided,pools,calm,h.size,h.files,h.reading,h.done,h.places⟩
  | @again _ _ n m p i _ _ num old later rest =>
    obtain ⟨rfl,rfl⟩ := nothing h (later.imp id fun x => ⟨i,num,old,x⟩) ok
    exact ⟨ss,ds,reading,s,left,fs,h,rest,rfl⟩
  | given is rest =>
    obtain ⟨rfl,rfl⟩ := nothing h (.inl is) ok
    exact ⟨ss,ds,reading,s,left,fs,h,rest,rfl⟩
  | @twice _ _ n m p i _ fs num old there rest =>
    obtain ⟨rfl,rfl⟩ := nothing h (.inr ⟨i,num,old,there⟩) ok
    refine ⟨ss,ds,reading,s,left,fs,h,rest,(MachoLoading.go_step _ _ _ _).trans ?_⟩
    have asks : left.take (g.w.step s (.register i)).2 = (left,[]) := by
      simp only [World.step]; split
      · rename_i want; exact MachoLoading.take_settled (h.calm i old want)
      · rfl
    have state : (g.w.step s (.register i)).1 = s := by
      have : mark s.registered i = s.registered := by
        funext j; unfold mark
        by_cases e : j = i
        · subst e; simp [old]
        · simp [e]
      simp only [World.step,this]
    rw [asks,state]; rfl

/-- **The Lean linker loads the files of `World`'s walk**, in the same order, and finishes them in the same order. -/
theorem go_is {g : Setting} (fine : g.Fine) {lax : Bool} {ss : List (Summary Claim)} {ds : List Demand} {reading : List Nat} {c c' : Choosing}
    {pool : Pool Task} {s : MachoLoading.State} {left : Pool MachoLoading.Task} (h : Like g lax ss ds reading c pool s left) {es : List Task} {fs : List MachoLoading.Task}
    (same : Same g s.registered reading es fs) {rest : Pool Task} (ok : Choosing.walk.go c pool es [] = .ok (c',rest)) :
    ∃ ss' ds' reading' s' left', g.w.walk.go s left fs [] = .ok (s',left') ∧ Like g lax ss' ds' reading' c' rest s' left' := by
  match es with
  | [] =>
    rw [Walk.go] at ok
    cases ok
    cases same
    exact ⟨ss,ds,reading,s,left,by rw [Walk.go],h⟩
  | e::es =>
    cases one : c.step e with
    | error => rw [Walk.go] at ok; simp only [Choosing.walk,one] at ok; cases ok
    | ok r =>
      obtain ⟨d,asked⟩ := r
      rw [MachoLoading.go_cons (x := Choosing.walk) rfl one] at ok
      obtain ⟨ss1,ds1,reading1,s1,left1,fs1,like,same1,go⟩ := step_is fine h same one
      rw [go]
      exact go_is fine like same1 ok
termination_by (pool.left,es.length)
decreasing_by
  rcases Pool.take_left (p := pool) (is := asked) with lt | eq
  · exact .left _ _ lt
  · simp only [eq,List.nil_append]; exact .right _ (by simp)

#print axioms go_is
end MachoLoadWalk
