import MachoLoadTails

/-! The Lean linker gives selector stubs and the record of `__objc_imageinfo` a file of their own (`made`), which it reads after all others. Bald has no such file. If the last file asks for no archive member,
the others are read as if it weren't there. -/
open CoreLink MachoLink
open MachoLoadRun MachoLoadLeft MachoLoadLater MachoLoadTails
open MachoLoading (World State go_step)
open MachoNameTable (firsts)
namespace MachoLoadLast

/-- Files that no member is loaded for. -/
theorem works_quiet {w : World} {left : Pool MachoLoading.Task} : ∀ (ms : List Nat) (s : State), (∀ m ∈ ms, ∀ i ∈ w.refers m, w.definer i = none) →
    ∃ t, w.walk.go s left (ms.flatMap w.work) [] = .ok (t,left) ∧ t.loaded = s.loaded ++ ms ∧ t.placed = s.placed ++ ms
  | [], s, _ => ⟨s,by rw [List.flatMap_nil,Walk.go],by simp,by simp⟩
  | m :: ms, s, h => by
    have refers : ∀ (is : List Nat) (rest : List MachoLoading.Task) (s : State), (∀ i ∈ is, w.definer i = none) →
        ∃ t, w.walk.go s left (is.map .refer ++ rest) [] = w.walk.go t left rest [] ∧ t.loaded = s.loaded ∧ t.placed = s.placed := by
      intro is rest
      induction is with
      | nil => intro s _; exact ⟨s,rfl,rfl,rfl⟩
      | cons i is ih =>
        intro s h
        rw [List.map_cons,List.cons_append,go_step]
        have quiet : (w.step s (.refer i)).2 = [] := by simp [World.step,World.asks,h i List.mem_cons_self]
        rw [quiet]
        obtain ⟨t,run,a,b⟩ := ih (w.step s (.refer i)).1 fun j hj => h j (List.mem_cons_of_mem _ hj)
        exact ⟨t,run,a,b⟩
    rw [List.flatMap_cons]
    unfold World.work
    rw [List.cons_append,go_step]
    change ∃ t, w.walk.go (w.step s (.start m)).1 left ((w.refers m).map .refer ++ [.finish m] ++ ms.flatMap w.work) [] = _ ∧ _
    rw [List.append_assoc]
    obtain ⟨u,run,a,b⟩ := refers (w.refers m) ([.finish m] ++ ms.flatMap w.work) (w.step s (.start m)).1 (h m List.mem_cons_self)
    rw [run,List.cons_append,go_step]
    obtain ⟨t,run,c,d⟩ := works_quiet ms (w.step u (.finish m)).1 fun k hk => h k (List.mem_cons_of_mem _ hk)
    refine ⟨t,run,?_,?_⟩
    · rw [c]; simp [World.step,a]
    · rw [d]; simp [World.step,b]

/-- Two worlds that differ only in files that are not read. -/
theorem go_world {a b : World} (M : Nat → Prop) (definer : a.definer = b.definer) (defines : ∀ m, M m → a.defines m = b.defines m) (s : State) (left : Pool MachoLoading.Task) (es : List MachoLoading.Task)
    (fine : ∀ m, .start m ∈ es → M m) (pool : ∀ (k : Nat) fs m, left.work? k = some fs → .start m ∈ fs → M m) : a.walk.go s left es [] = b.walk.go s left es [] := by
  match es with
  | [] => rw [Walk.go,Walk.go]
  | e::es =>
    rw [go_step,go_step]
    have same : a.step s e = b.step s e := by
      cases e with
      | start m => simp only [World.step,defines m (fine m List.mem_cons_self)]
      | _ => simp only [World.step,World.asks,definer]
    rw [same]
    refine go_world M definer defines _ _ _ (fun m hm => ?_) fun k fs m h => ?_
    · rcases List.mem_append.mp hm with h | h
      · obtain ⟨taken,_,_,is,_⟩ := Pool.take_exact (p := left) (is := (b.step s e).2)
        rw [is] at h
        obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
        cases w : left.work? k with
        | none => rw [w] at h; cases h
        | some fs => rw [w] at h; exact pool k fs m w h
      · exact fine m (List.mem_cons_of_mem _ h)
    · obtain ⟨taken,_,_,_,rest⟩ := Pool.take_exact (p := left) (is := (b.step s e).2)
      rw [rest k] at h
      split at h
      · cases h
      · exact pool k fs m h
termination_by (left.left,es.length)
decreasing_by
  rcases Pool.take_left (p := left) (is := (b.step s e).2) with lt | eq
  · exact .left _ _ lt
  · simp only [eq,List.nil_append]; exact .right _ (by simp)

/-- A walk reads only files that its work is about. -/
theorem go_inside {w : World} (M : Nat → Prop) (s : State) (left : Pool MachoLoading.Task) (es : List MachoLoading.Task) (fine : ∀ m, .start m ∈ es ∨ .finish m ∈ es → M m)
    (pool : ∀ (k : Nat) fs m, left.work? k = some fs → .start m ∈ fs ∨ .finish m ∈ fs → M m) (here : ∀ m, m ∈ s.loaded ∨ m ∈ s.placed → M m) {t : State} {rest : Pool MachoLoading.Task}
    (run : w.walk.go s left es [] = .ok (t,rest)) : ∀ m, m ∈ t.loaded ∨ m ∈ t.placed → M m := by
  match es with
  | [] => rw [Walk.go] at run; cases run; exact here
  | e::es =>
    rw [go_step] at run
    refine go_inside M _ _ _ (fun m hm => ?_) (fun k fs m h => ?_) (fun m hm => ?_) run
    · have old : .start m ∈ es ∨ .finish m ∈ es → M m := fun h => fine m (h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
      obtain ⟨taken,_,_,is,_⟩ := Pool.take_exact (p := left) (is := (w.step s e).2)
      have loaded : ∀ f : MachoLoading.Task, f ∈ (left.take (w.step s e).2).2 → ∃ k fs, left.work? k = some fs ∧ f ∈ fs := fun f h => by
        rw [is] at h
        obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
        cases x : left.work? k with
        | none => rw [x] at h; cases h
        | some fs => rw [x] at h; exact ⟨k,fs,rfl.trans x,h⟩
      rcases hm with h | h <;> rcases List.mem_append.mp h with h | h
      · obtain ⟨k,fs,x,h⟩ := loaded _ h; exact pool k fs m x (.inl h)
      · exact old (.inl h)
      · obtain ⟨k,fs,x,h⟩ := loaded _ h; exact pool k fs m x (.inr h)
      · exact old (.inr h)
    · obtain ⟨taken,_,_,_,rest⟩ := Pool.take_exact (p := left) (is := (w.step s e).2)
      rw [rest k] at h
      split at h
      · cases h
      · exact pool k fs m h
    · cases e with
      | start k =>
        simp only [World.step,List.mem_append,List.mem_singleton] at hm
        rcases hm with (h | rfl) | h
        · exact here m (.inl h)
        · exact fine m (.inl List.mem_cons_self)
        · exact here m (.inr h)
      | finish k =>
        simp only [World.step,List.mem_append,List.mem_singleton] at hm
        rcases hm with h | h | rfl
        · exact here m (.inl h)
        · exact here m (.inr h)
        · exact fine m (.inr List.mem_cons_self)
      | refer _ => exact here m hm
      | register _ => exact here m hm
termination_by (left.left,es.length)
decreasing_by
  rcases Pool.take_left (p := left) (is := (w.step s e).2) with lt | eq
  · exact .left _ _ lt
  · simp only [eq,List.nil_append]; exact .right _ (by simp)

variable {r : Resolved} {e z last : List Candidate}

theorem file_before {m : Nat} (lt : m < z.length+e.length) : file (e ++ last) z m = file e z m := by
  unfold file
  rw [← List.append_assoc,List.getElem?_append_left (by simpa using lt)]

theorem work_before {m : Nat} (lt : m < z.length+e.length) : (setting r (e ++ last) z).w.work m = (setting r e z).w.work m := by
  unfold World.work
  rw [show (setting r (e ++ last) z).w.refers m = (setting r e z).w.refers m by
    change (file (e ++ last) z m).summary.demands.toList.filterMap _ = _; rw [file_before lt]; rfl]

theorem entry_before {m : Nat} (lt : m < z.length+e.length) (eager : Nat → Bool) : (setting r (e ++ last) z).w.entry eager m = (setting r e z).w.entry eager m := by
  unfold World.entry
  rw [work_before lt,show (setting r (e ++ last) z).w.defines m = (setting r e z).w.defines m by
    change (file (e ++ last) z m).summary.offers.toList.filterMap _ = _; rw [file_before lt]; rfl]
  rfl

/-- **The last files change nothing for the others.** `es` is the work for these. -/
theorem without_last (quiet : ∀ c ∈ last, ∀ d ∈ c.summary.demands.toList, d.pulls = true → d.name ∉ names z) {es : List MachoLoading.Task} (fine : ∀ m, .start m ∈ es ∨ .finish m ∈ es → m < z.length+e.length)
    {t : State} {pool : Pool MachoLoading.Task} (run : (setting r (e ++ last) z).w.walk.go {} ((setting r (e ++ last) z).w.pool z.length)
      (es ++ (List.range' (z.length+e.length) last.length).flatMap (setting r (e ++ last) z).w.work) [] = .ok (t,pool)) :
    ∃ s, (setting r e z).w.walk.go {} ((setting r e z).w.pool z.length) es [] = .ok (s,pool) ∧ t.loaded = s.loaded ++ List.range' (z.length+e.length) last.length ∧
      t.placed = s.placed ++ List.range' (z.length+e.length) last.length ∧ ∀ m, m ∈ s.loaded ∨ m ∈ s.placed → m < z.length+e.length := by
  rw [MachoLoading.go_append rfl] at run
  obtain ⟨⟨s,left⟩,front,back⟩ := bind_ok.mp run
  obtain ⟨u,is,a,b⟩ := works_quiet (w := (setting r (e ++ last) z).w) (left := left) (List.range' (z.length+e.length) last.length) s fun m hm i hi => by
    obtain ⟨le,lt⟩ := List.mem_range'_1.mp hm
    obtain ⟨d,hd,asked⟩ := List.mem_filterMap.mp hi
    change (if d.pulls then (setting r (e ++ last) z).number d.name else none) = some i at asked
    split at asked
    · rename_i pulls
      have mem : file (e ++ last) z m ∈ last := by
        unfold file
        rw [← List.append_assoc,List.getElem?_append_right (by simpa using le),List.getElem?_eq_getElem (by simp; omega)]
        exact List.getElem_mem _
      refine absurd ?_ (quiet _ mem d hd pulls)
      have := idx_get (l := names z) asked
      exact List.mem_of_getElem? this
    · cases asked
  have back : (setting r (e ++ last) z).w.walk.go s left ((List.range' (z.length+e.length) last.length).flatMap (setting r (e ++ last) z).w.work) [] = .ok (t,pool) := back
  rw [is] at back
  cases back
  have pools : (setting r (e ++ last) z).w.pool z.length = (setting r e z).w.pool z.length := by
    unfold World.pool
    refine Array.map_congr_left fun m hm => ?_
    have lt : m < z.length := by simpa using hm
    rw [work_before (by omega)]
  have inside : ∀ (k : Nat) fs m, ((setting r e z).w.pool z.length).work? k = some fs → .start m ∈ fs ∨ .finish m ∈ fs → m < z.length+e.length := fun k fs m h hm => by
    rw [MachoLoadAll.pool_work] at h
    split at h
    · cases h; have : m = k := by simpa [World.work] using hm
      omega
    · cases h
  rw [pools,go_world (a := (setting r (e ++ last) z).w) (b := (setting r e z).w) (fun m => m < z.length+e.length) rfl (fun m lt => by
    change (file (e ++ last) z m).summary.offers.toList.filterMap _ = _; rw [file_before lt]; rfl) _ _ _ (fun m h => fine m (.inl h)) (fun k fs m h hm => inside k fs m h (.inl hm))] at front
  exact ⟨s,front,a,b,go_inside (fun m => m < z.length+e.length) _ _ _ fine inside (by simp) front⟩

/-- What these files are. -/
theorem last_files : (List.range' (z.length+e.length) last.length).map (file (e ++ last) z) = last := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map]
  by_cases lt : k < last.length
  · rw [List.getElem?_range' lt,Nat.one_mul,Option.map_some,List.getElem?_eq_getElem lt]
    unfold file
    rw [← List.append_assoc,List.getElem?_append_right (by simp),List.length_append,Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt]; rfl
  · rw [List.getElem?_eq_none (by simpa using lt),List.getElem?_eq_none (by simpa using lt)]; rfl

#print axioms without_last
end MachoLoadLast
