import PeScanTurns

/-! Several files of the command line are read in one turn of Bald's walk for GNU ld. -/
namespace PeScan
open CoreLink
variable {w : World} {s0 s : Now} {when_ : Nat → Look} {last : Option Look}

/-- Only entries of names that aren't open can go. -/
theorem Held.fewer {q r : Queue} (h : Held w s0 when_ s last q) (keep : ∀ e ∈ q, s.open_ e.2 → e ∈ r) (just : ∀ e ∈ r, e ∈ q) : Held w s0 when_ s last r := by
  refine ⟨h.scans,⟨fun n t m p a o f => ?_,fun e me => ?_⟩,h.inside,fun e m => h.asked e (just e m),fun e m => h.past e (just e m)⟩
  · obtain ⟨e,me,k⟩ := h.waits.ahead n t m p a o f
    rcases List.mem_append.mp me with me | me
    · obtain ⟨e',me',rfl⟩ := List.mem_map.mp me
      obtain ⟨rfl,le⟩ := k
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨e',keep e' me' o,rfl⟩),rfl,le⟩
    · exact ⟨e,List.mem_append_right _ me,k⟩
  · refine h.waits.inside e ?_
    rcases List.mem_append.mp me with me | me
    · obtain ⟨e',me',rfl⟩ := List.mem_map.mp me
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e',just e' me',rfl⟩)
    · exact List.mem_append_right _ me

/-- `t` is `s` after all files with a visit up to `event` are read. -/
structure Now.Upto (w : World) (event : Nat) (s t : Now) : Prop where
  loaded : t.loaded = s.loaded
  read : s.read ≤ t.read
  passed : ∀ f, w.named[t.read]? = some f → event < f.event
  among : ∀ i f, s.read ≤ i → i < t.read → w.named[i]? = some f → f.event ≤ event
  defined : ∀ n, t.defined n = true ↔ s.defined n = true ∨ ∃ (i : Nat) (f : Named), s.read ≤ i ∧ i < t.read ∧ w.named[i]? = some f ∧ n ∈ f.defines
  asked : ∀ n, t.asked n = true ↔ s.asked n = true ∨ ∃ (i : Nat) (f : Named), s.read ≤ i ∧ i < t.read ∧ w.named[i]? = some f ∧ n ∈ f.needs

/-- **All files up to a visit are read**, if nothing waits for an earlier one. The new entries are for names that nothing asked for before. -/
theorem Held.files (fine : w.Fine) (firsts : Firsts w s0 when_) (event : Nat) (place : Nat → Option Key)
    (places : ∀ f ∈ w.named, ∀ n ∈ f.needs, when_ n = f.look → Next w [] f.look n (place n)) (left_ : Nat) :
    ∀ {s : Now} {last : Option Look} {q : Queue}, w.named.length - s.read = left_ → Held w s0 when_ s last q → (∀ e ∈ q, event ≤ e.1.event) →
      (∀ n k, place n = some k → s.asked n = false → (∃ f ∈ w.named, f.event ≤ event ∧ n ∈ f.needs ∧ when_ n = f.look) → event ≤ k.event) →
      ∃ t last' r, Now.Upto w event s t ∧ Held w s0 when_ t last' r ∧ (∀ e ∈ q, e ∈ r) ∧
        (∀ n k, s.asked n = false → t.open_ n → place n = some k → (k,n) ∈ r) ∧ ∀ e ∈ r, e ∈ q ∨ s.asked e.2 = false ∧ t.asked e.2 = true ∧ place e.2 = some e.1 := by
  induction left_ with
  | zero =>
    intro s last q len h _ _
    refine ⟨s,last,q,⟨rfl,Nat.le_refl _,fun f hf => ?_,fun i f a b => absurd b (by omega),fun n => ⟨.inl,fun h => h.elim id fun ⟨i,f,a,b,_⟩ => absurd b (by omega)⟩,
      fun n => ⟨.inl,fun h => h.elim id fun ⟨i,f,a,b,_⟩ => absurd b (by omega)⟩⟩,h,fun _ => id,fun n k no o _ => ?_,fun _ => .inl⟩
    · have := (List.getElem?_eq_some_iff.mp hf).1; omega
    · rw [o.1] at no; cases no
  | succ left_ ih =>
    intro s last q len h first late
    have lt : s.read < w.named.length := by omega
    have next := List.getElem?_eq_getElem lt
    by_cases upto : (w.named[s.read]).event ≤ event
    · have mf := List.getElem_mem lt
      let more : Queue := ((w.named[s.read]).needs.filter fun n => !s.asked n).flatMap fun n => (place n).toList.map (·,n)
      have mem (e : Key × Nat) : e ∈ more ↔ e.2 ∈ (w.named[s.read]).needs ∧ s.asked e.2 = false ∧ place e.2 = some e.1 := by
        simp only [more,List.mem_flatMap,List.mem_filter,List.mem_map,Option.mem_toList,Bool.not_eq_true']
        constructor
        · rintro ⟨n,⟨a,b⟩,k,c,rfl⟩; exact ⟨a,b,c⟩
        · rintro ⟨a,b,c⟩; exact ⟨_,⟨a,b⟩,_,c,rfl⟩
      have h' := h.file fine firsts next (fun e m => Nat.le_trans upto (first e m)) more place (fun n m _ => places _ mf n m)
        (fun n a b k c => (mem _).mpr ⟨a,b,c⟩) (fun e m => (mem e).mp m)
      have when_new (n) (m : n ∈ (w.named[s.read]).needs) (no : s.asked n = false) : when_ n = (w.named[s.read]).look :=
        h.now_ fine firsts next (fun e m => Nat.le_trans upto (first e m)) n m no
      obtain ⟨t,last',r,up,held,keep,new,just⟩ := ih (by simp only [Now.file,Now.take]; omega) h' (fun e m => by
          rcases List.mem_append.mp m with m | m
          · obtain ⟨a,b,c⟩ := (mem e).mp m
            exact late _ _ c b ⟨_,mf,upto,a,when_new _ a b⟩
          · exact first e m)
        (fun n k a b => late n k a (by simp [Now.file,Now.take] at b; exact b.1))
      have step (P : Named → Prop) : (∃ (i : Nat) (f : Named), s.read ≤ i ∧ i < t.read ∧ w.named[i]? = some f ∧ P f) ↔
          P (w.named[s.read]) ∨ ∃ (i : Nat) (f : Named), s.read+1 ≤ i ∧ i < t.read ∧ w.named[i]? = some f ∧ P f := by
        have := up.read
        simp only [Now.file,Now.take] at this
        constructor
        · rintro ⟨i,f,a,b,c,d⟩
          by_cases e : i = s.read
          · subst e; rw [next] at c; cases c; exact .inl d
          · exact .inr ⟨i,f,by omega,b,c,d⟩
        · rintro (d | ⟨i,f,a,b,c,d⟩)
          · exact ⟨_,_,Nat.le_refl _,by omega,next,d⟩
          · exact ⟨i,f,by omega,b,c,d⟩
      refine ⟨t,last',r,⟨up.loaded,by have := up.read; simp only [Now.file,Now.take] at this; omega,up.passed,fun i f a b c => ?_,fun n => ?_,fun n => ?_⟩,held,
        fun e m => keep e (List.mem_append_right _ m),fun n k no o p => ?_,fun e m => ?_⟩
      · by_cases e : i = s.read
        · subst e; rw [next] at c; cases c; exact upto
        · exact up.among i f (by simp only [Now.file,Now.take]; omega) b c
      · rw [step (fun f => n ∈ f.defines),up.defined n]; simp [Now.file,Now.take,or_assoc]
      · rw [step (fun f => n ∈ f.needs),up.asked n]; simp [Now.file,Now.take,or_assoc]
      · by_cases m : n ∈ (w.named[s.read]).needs
        · exact keep _ (List.mem_append_left _ ((mem _).mpr ⟨m,no,p⟩))
        · exact new n k (by simp [Now.file,Now.take,no,m]) o p
      · rcases just e m with m | ⟨a,b,c⟩
        · rcases List.mem_append.mp m with m | m
          · obtain ⟨a,b,c⟩ := (mem e).mp m
            exact .inr ⟨b,(up.asked _).mpr (.inl (by simp [Now.file,Now.take,a])),c⟩
          · exact .inl m
        · exact .inr ⟨by simp [Now.file,Now.take] at a; exact a.1,b,c⟩
    · refine ⟨s,last,q,⟨rfl,Nat.le_refl _,fun f hf => ?_,fun i f a b => absurd b (by omega),fun n => ⟨.inl,fun h => h.elim id fun ⟨i,f,a,b,_⟩ => absurd b (by omega)⟩,
        fun n => ⟨.inl,fun h => h.elim id fun ⟨i,f,a,b,_⟩ => absurd b (by omega)⟩⟩,h,fun _ => id,fun n k no o _ => ?_,fun _ => .inl⟩
      · rw [next] at hf; cases hf; omega
      · rw [o.1] at no; cases no

end PeScan
