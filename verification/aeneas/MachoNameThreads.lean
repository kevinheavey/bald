import MachoNameNumbers

/-! What threads make of the table that they filled together (`threads_is`): each name gets its number, as `number_all` gives it on one thread. -/
open Aeneas Aeneas.Std Result bald_macho_archive_numbers
open MachoNameTable MachoNameInsert MachoNameNumbers
namespace MachoNameThreads

variable {T : Type} [DecidableEq T]

/-! ## First definitions -/

theorem firsts_few (l : List T) : (firsts [] l).length ≤ l.length := by
  have nodup : (firsts [] l).Nodup := by simpa using firsts_nodup l [] .nil
  exact List.Subperm.length_le (List.subperm_of_subset nodup fun t h => by simpa using (mem_firsts (n := t) l []).mp (by simpa using h))

theorem mem_first {l : List T} {t : T} : t ∈ firsts [] l ↔ t ∈ l := by simpa using mem_firsts (n := t) l []

/-- A name's number is no higher than the place of its first definition. -/
theorem number_le {t : T} : ∀ {l : List T}, t ∈ l → (firsts [] l).idxOf t ≤ l.idxOf t := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; cases h
  | append_singleton l n ih =>
    intro h
    rw [firsts_more]
    by_cases old : t ∈ l
    · rw [List.idxOf_append_of_mem (mem_first.mpr old),List.idxOf_append_of_mem old]; exact ih old
    · obtain rfl : t = n := by simpa [old] using h
      have new : t ∉ firsts [] l := fun k => old (mem_first.mp k)
      rw [List.idxOf_append_of_notMem old]
      simp only [List.nil_append,new,ite_false]
      rw [List.idxOf_append_of_notMem new]
      have := firsts_few l
      simp; omega

theorem before_first {l : List T} {t : T} {j : Nat} (h : j < l.idxOf t) : l[j]? ≠ some t := by
  intro e
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp e
  have := List.not_of_lt_findIdx (p := (· == t)) (xs := l) h
  simp [eq] at this

theorem at_number {l : List T} {t : T} (h : t ∈ l) : l[l.idxOf t]? = some t := by
  have lt := List.idxOf_lt_length_of_mem h
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]

theorem number_of {l : List T} (nodup : l.Nodup) {t : T} {i : Nat} (h : l[i]? = some t) : l.idxOf t = i := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact nodup.idxOf_getElem i lt

/-- The definitions that come first, with their places. -/
def leading (l : List T) (d : List (Nat × T)) : List ((Nat × T) × Nat) := d.zipIdx.filter fun x => l.idxOf x.1.2 == x.2

theorem leading_more (d : List (Nat × T)) (x : Nat × T) :
    leading ((d ++ [x]).map (·.2)) (d ++ [x]) = leading (d.map (·.2)) d ++ if x.2 ∈ d.map (·.2) then [] else [(x,d.length)] := by
  unfold leading
  rw [List.zipIdx_append,List.filter_append]
  congr 1
  · refine List.filter_congr fun y hy => ?_
    obtain ⟨y,i⟩ := y
    have mem : y.2 ∈ d.map (·.2) := List.mem_map_of_mem (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hy))
    rw [List.map_append,List.idxOf_append_of_mem mem]
  · simp only [List.zipIdx_singleton,List.map_append,List.map_cons,List.map_nil,Nat.zero_add]
    by_cases old : x.2 ∈ d.map (·.2)
    · have lt := List.idxOf_lt_length_of_mem old
      rw [List.length_map] at lt
      rw [List.filter_cons_of_neg (by simp only [List.idxOf_append_of_mem old,beq_iff_eq]; omega)]
      simp only [old,ite_true]; rfl
    · rw [List.filter_cons_of_pos (by simp [List.idxOf_append_of_notMem old])]
      simp only [old,ite_false]; rfl

/-- They have each name once, in the order in which the names come first. -/
theorem leading_names (d : List (Nat × T)) : (leading (d.map (·.2)) d).map (·.1.2) = firsts [] (d.map (·.2)) := by
  induction d using List.reverseRecOn with
  | nil => rfl
  | append_singleton d x ih =>
    rw [leading_more,List.map_append,ih,List.map_append]
    simp only [List.map_cons,List.map_nil]
    rw [firsts_more]
    congr 1
    simp only [List.nil_append,mem_first]
    split <;> rfl

theorem leading_members (d : List (Nat × T)) :
    (leading (d.map (·.2)) d).map (·.1.1) = (firsts [] (d.map (·.2))).map fun t => ((d.find? (·.2 == t)).map (·.1)).getD 0 := by
  rw [← leading_names,List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨⟨m,t⟩,p⟩ := x
  obtain ⟨mem,first⟩ := List.mem_filter.mp hx
  have at_ := List.mk_mem_zipIdx_iff_getElem?.mp mem
  simp only [beq_iff_eq] at first
  have : d.find? (·.2 == t) = some (m,t) := by
    rw [List.find?_eq_some_iff_getElem]
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    refine ⟨by simp,p,lt,eq,fun j hj => ?_⟩
    have := before_first (l := d.map (·.2)) (t := t) (j := j) (by rw [first]; exact hj)
    have jl : j < d.length := by omega
    simpa [List.getElem?_eq_getElem jl] using this
  simp only [Function.comp,this]; rfl

/-! ## A test while other threads write -/

/-- **Whether a definition is the first of its name.** A thread reads the slot of the name. It holds the place of the first definition, or already the name's number, if the thread that has the first
definition was here. That thread tests before it writes. -/
theorem test_is {l : List T} {p : Nat} {t : T} (at_ : l[p]? = some t) {v : Nat} (read : v = l.idxOf t ∨ v = (firsts [] l).idxOf t ∧ l.idxOf t ≠ p) : v = p ↔ l.idxOf t = p := by
  have mem := List.mem_of_getElem? at_
  have le := number_le mem
  have before : l.idxOf t ≤ p := by
    by_contra h
    exact before_first (Nat.lt_of_not_le h) at_
  rcases read with rfl | ⟨rfl,ne⟩
  · rfl
  · constructor
    · intro h; omega
    · intro h; exact absurd h ne

/-! ## The finished table -/

variable {H : T → Nat} {n : Nat} {some_ : 0 < n}

/-- **What the threads leave behind.** `first s` is the place in slot `s` after all definitions are in, and `slot p` the slot of definition `p`. -/
structure Passes (n : Nat) (some_ : 0 < n) (H : T → Nat) (d : List (Nat × T)) (first : Slots) (slot : Nat → Nat) (x : table.Numbered T) : Prop where
  /-- The names that pass the test, in the order of their members, get the numbers from zero. -/
  tested : ∃ read : Nat → Nat, (∀ p t, (d.map (·.2))[p]? = some t → read p = (d.map (·.2)).idxOf t ∨ read p = (firsts [] (d.map (·.2))).idxOf t ∧ (d.map (·.2)).idxOf t ≠ p) ∧
    x.names.val = (d.zipIdx.filter fun y => read y.2 == y.2).map (·.1.2) ∧ x.definers.val.map (·.val) = (d.zipIdx.filter fun y => read y.2 == y.2).map (·.1.1)
  /-- Each used slot gets the number of its name. -/
  wrote : ∀ s < n, ∃ v, x.slots.val[s]? = some v ∧ match first s with
    | none => v = table.EMPTY
    | some p => ∃ (h : Std.U64) (i : Std.Usize) (t : T), (d.map (·.2))[p]? = some t ∧ h.val = H t ∧ x.names.val[i.val]? = some t ∧ table.entry h i = ok v
  size : x.slots.val.length = n
  /-- Then each definition gets the number in its slot. -/
  ids : x.ids.val.length = d.length ∧ ∀ (p : Nat) i, x.ids.val[p]? = some i → ∃ v, x.slots.val[slot p]? = some v ∧ table.number v = ok (UScalar.cast .Usize i)

/-- **Many threads number the names as one does.** -/
theorem passes_are {d : List (Nat × T)} (small : d.length < 2^32-1) {first : Slots} {slot : Nat → Nat} (good : ∀ e, Good (listed n some_ H (d.map (·.2)) e) first)
    (slots : ∀ p < d.length, slot p < n ∧ ∃ r, first (slot p) = some r ∧ (d.map (·.2))[r]? = (d.map (·.2))[p]?) {x : table.Numbered T} (h : Passes n some_ H d first slot x) :
    Fits n some_ H d x := by
  obtain ⟨read,may,names,members⟩ := h.tested
  have same : (d.zipIdx.filter fun y => read y.2 == y.2) = leading (d.map (·.2)) d := by
    refine List.filter_congr fun y hy => ?_
    obtain ⟨y,p⟩ := y
    have at_ : (d.map (·.2))[p]? = some y.2 := by rw [List.getElem?_map,List.mk_mem_zipIdx_iff_getElem?.mp hy]; rfl
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    exact test_is at_ (may p y.2 at_)
  rw [same] at names members
  rw [leading_names] at names
  rw [leading_members] at members
  generalize names_ : d.map (·.2) = l at *
  have len : l.length = d.length := by rw [← names_,List.length_map]
  have nodup : x.names.val.Nodup := by rw [names]; simpa using firsts_nodup l [] .nil
  have few : x.names.val.length ≤ d.length := by rw [names,← len]; exact firsts_few l
  -- What a used slot has: a name, and its number.
  have used : ∀ s p, s < n → first s = some p → ∃ t v, l[p]? = some t ∧ x.names.val[x.names.val.idxOf t]? = some t ∧ x.names.val.idxOf t < x.names.val.length ∧
      x.slots.val[s]? = some v ∧ v.val = code (H t) (x.names.val.idxOf t) := by
    intro s p lt a
    obtain ⟨v,hv,what⟩ := h.wrote s lt
    simp only [a,names_] at what
    obtain ⟨hh,i,t,ht,hv',hi,run⟩ := what
    have mem : t ∈ x.names.val := List.mem_of_getElem? hi
    obtain ⟨il,ie⟩ := List.getElem?_eq_some_iff.mp hi
    have number : x.names.val.idxOf t = i.val := number_of nodup hi
    obtain ⟨v',run',val⟩ := entry_is (h := hh) (p := i) (by omega)
    rw [run] at run'; obtain rfl := Result.ok_injective run'
    exact ⟨t,v,ht,at_number mem,List.idxOf_lt_length_of_mem mem,hv,by rw [val,hv',number]⟩
  let B : Slots := fun s => (first s).bind fun p => (l[p]?).map fun t => x.names.val.idxOf t
  have there : ∀ s p t, first s = some p → l[p]? = some t → B s = some (x.names.val.idxOf t) := fun s p t a b => by simp [B,a,b]
  have back : ∀ s q, s < n → B s = some q → ∃ p t, first s = some p ∧ l[p]? = some t ∧ q = x.names.val.idxOf t ∧ t ∈ x.names.val := fun s q lt b => by
    cases a : first s with
    | none => simp [B,a] at b
    | some p =>
      obtain ⟨t,v,ht,at_,_⟩ := used s p lt a
      rw [there s p t a ht] at b; cases b
      exact ⟨p,t,rfl,ht,rfl,List.mem_of_getElem? at_⟩
  refine ⟨by rw [names,names_],⟨B,⟨fun e s q lt b => ?_,fun s q lt b => ?_,fun e => ⟨h.size,fun s lt => ?_⟩,fun i lt => ?_⟩⟩,?_,by rw [members,names]⟩
  · -- A search for the name passes the same slots.
    obtain ⟨p,t,a,ht,rfl,mem⟩ := back s q lt b
    obtain ⟨j,jl,at_,pass⟩ := good e s p lt a
    have home : ∀ j, (listed n some_ H x.names.val e).spot (x.names.val.idxOf t) j = (listed n some_ H l e).spot p j := fun j => by
      simp only [Names.spot,at_number mem,ht]
    refine ⟨j,jl,at_.trans (home j).symm,fun i il => ?_⟩
    obtain ⟨q,hq,ne⟩ := pass i il
    obtain ⟨u,v,hu,at_u,_⟩ := used _ q (spot_lt p i) hq
    refine ⟨x.names.val.idxOf u,by rw [home]; exact there _ q u hq hu,?_⟩
    simp only [at_u,at_number mem,Option.getD_some]
    simpa [hu,ht] using ne
  · obtain ⟨p,t,_,_,rfl,mem⟩ := back s q lt b
    exact List.idxOf_lt_length_of_mem mem
  · cases a : first s with
    | none =>
      obtain ⟨v,hv,what⟩ := h.wrote s lt
      simp only [a] at what
      exact ⟨v,hv,by simp [B,a,what]⟩
    | some p =>
      obtain ⟨t,v,ht,at_,il,hv,val⟩ := used s p lt a
      refine ⟨v,hv,?_⟩
      rw [there s p t a ht]
      exact ⟨by omega,by simp only [at_,Option.getD_some]; exact val⟩
  · obtain ⟨t,ht⟩ : ∃ t, x.names.val[i]? = some t := ⟨_,List.getElem?_eq_getElem lt⟩
    have mem : t ∈ l := by have := List.mem_of_getElem? ht; rw [names] at this; exact mem_first.mp this
    obtain ⟨sl,r,a,same_⟩ := slots (l.idxOf t) (by rw [← len]; exact List.idxOf_lt_length_of_mem mem)
    refine ⟨slot (l.idxOf t),sl,?_⟩
    rw [there _ r t a (same_.trans (at_number mem))]
    exact congrArg some (number_of nodup ht)
  · refine List.ext_getElem? fun p => ?_
    rw [List.getElem?_map,List.getElem?_map]
    cases c : x.ids.val[p]? with
    | none =>
      have : d.length ≤ p := by rw [← h.ids.1]; exact List.getElem?_eq_none_iff.mp c
      simp [List.getElem?_eq_none this]
    | some i =>
      have pl : p < d.length := by rw [← h.ids.1]; exact (List.getElem?_eq_some_iff.mp c).1
      obtain ⟨sl,r,a,same_⟩ := slots p pl
      obtain ⟨t,v,ht,at_,il,hv,val⟩ := used _ r sl a
      obtain ⟨v',hv',num⟩ := h.ids.2 p i c
      rw [hv] at hv'; cases hv'
      obtain ⟨k,run,kv⟩ := number_is (hash := fun _ => H t) (v := v) (p := x.names.val.idxOf t) ⟨by omega,val⟩
      rw [num] at run; obtain rfl := Result.ok_injective run
      have name_ : (d.map (·.2))[p]? = some t := by rw [names_,← same_]; exact ht
      rw [List.getElem?_map] at name_
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp name_
      rw [hy]; simp only [Option.map_some]
      congr 1
      rw [← kv]; simp

#print axioms test_is
#print axioms passes_are
end MachoNameThreads
