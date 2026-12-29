import PeQueue

/-! Which names wait for a member. Bald gives a name no fallback while a member that was fetched for the name is in the queue, the Lean linker
while a library offers one. If libraries say truly what their members define, that is the same. -/
namespace PeQueue

/-- The members of a library define what its index says, and none of them is loaded whole (`W`). -/
def World.True (w : World) (W : Member → Prop) : Prop := ∀ l, ∀ x ∈ w.index l, x.1 ∈ (w.member x.2).defines ∧ ¬W x.2

/-- What holds between the steps. `E` are the members whose names are just being read. -/
structure Asked (w : World) (W E : Member → Prop) (s : State) : Prop where
  fetched : ∀ id, s.settled id = true → s.aliased id = false → ∃ m, s.provider id = some m ∧ (s.pulled m = true ∨ .member m id ∈ s.queue)
  reasons : ∀ m id, .member m id ∈ s.queue → s.provider id = some m
  known : ∀ id m, s.provider id = some m → id ∈ (w.member m).defines ∧ ¬W m
  read : ∀ m, s.pulled m = true → ¬W m → ¬E m → ∀ id ∈ (w.member m).defines, s.defined id = true
  due : ∀ id, s.needed id = true → s.defined id = false → (s.provider id).isSome = true → s.settled id = true

variable {w : World} {W E : Member → Prop}

theorem Asked.define {s : State} (h : Asked w W E s) (id : Nat) : Asked w W E (s.define id) :=
  ⟨h.fetched,h.reasons,h.known,fun m p a b i mem => by simp only [State.define,mark_iff]; exact .inr (h.read m p a b i mem),
    fun i n d p => h.due i n (by simp only [State.define,mark,Bool.or_eq_false_iff] at d; exact d.2) p⟩

theorem Asked.fetch {s : State} (h : Asked w W E s) {id : Nat} {m : Member} (there : s.provider id = some m) : Asked w W E (s.fetch id m) := by
  refine ⟨fun i on no => ?_,fun m' i mem => ?_,h.known,h.read,fun i n d p => ?_⟩
  · simp only [State.fetch,mark_iff] at on no ⊢
    rcases on with rfl | on
    · exact ⟨m,there,.inr (by simp)⟩
    · obtain ⟨m',is,e⟩ := h.fetched i on no
      exact ⟨m',is,e.imp_right fun x => List.mem_append_left _ x⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.reasons m' i mem
    · cases List.mem_singleton.mp mem; exact there
  · simp only [State.fetch,mark_iff]; exact .inr (h.due i n d p)

/-- The state differs only in names that are needed and have no member yet. -/
theorem Asked.need {s : State} (h : Asked w W E s) {id : Nat} (none_ : (s.provider id).isSome = true → s.settled id = true) :
    Asked w W E {s with needed := mark s.needed id} :=
  ⟨h.fetched,h.reasons,h.known,h.read,fun i n d p => by
    rcases mark_iff.mp n with rfl | n
    · exact none_ p
    · exact h.due i n d p⟩

theorem Asked.refer {s : State} (h : Asked w W E s) (id : Nat) : Asked w W E (s.refer id) := by
  unfold State.refer
  split
  · exact h
  · dsimp only
    split
    · rename_i on; exact h.need fun _ => on
    · split
      · rename_i m there
        have there : s.provider id = some m := there
        -- The name is settled at once.
        have := h.fetch there
        refine ⟨this.fetched,this.reasons,this.known,this.read,fun i n d p => ?_⟩
        rcases mark_iff.mp (show mark s.needed id i = true from n) with rfl | n
        · simp [State.fetch]
        · exact this.due i n d p
      · rename_i none_
        have none_ : s.provider id = none := none_
        exact h.need fun p => by rw [none_] at p; cases p

theorem Asked.other {s t : State} (h : Asked w W E s) (a : t.settled = s.settled) (b : t.aliased = s.aliased) (c : t.provider = s.provider)
    (d : t.pulled = s.pulled) (e : t.defined = s.defined) (f : t.needed = s.needed) (g : ∀ m id, .member m id ∈ t.queue ↔ .member m id ∈ s.queue) :
    Asked w W E t :=
  ⟨by simpa only [a,b,c,d,g] using h.fetched,by simpa only [c,g] using h.reasons,by rw [c]; exact h.known,by rw [d,e]; exact h.read,
    by rw [a,c,e,f]; exact h.due⟩

theorem Asked.ask {s : State} (h : Asked w W E s) (l : Nat) : Asked w W E (s.ask l) := by
  unfold State.ask
  split
  · exact h
  · exact h.other rfl rfl rfl rfl rfl rfl fun _ _ => by simp

theorem fold_asked {α : Type} {f : State → α → State} (one : ∀ {s}, Asked w W E s → ∀ a, Asked w W E (f s a)) (l : List α) {s : State}
    (h : Asked w W E s) : Asked w W E (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (one h a)

/-- A file is read. If it is the member `m`, its names have definitions now. -/
theorem Asked.take {s : State} {r : Reads} (h : Asked w W E s) (mine : ∀ m, E m → (w.member m).defines = r.defines) :
    Asked w W (fun _ => False) (s.take r) := by
  have one := fold_asked (f := State.define) (fun h a => h.define a) r.defines h
  have two : Asked w W (fun _ => False) (r.defines.foldl State.define s) := by
    refine ⟨one.fetched,one.reasons,one.known,fun m p a _ id mem => ?_,one.due⟩
    by_cases e : E m
    · rw [mine m e] at mem
      rw [defines_eq]
      simp [mem]
    · exact one.read m p a e id mem
  exact fold_asked (f := State.declare) (fun h _ => by
    unfold State.declare; split; exact h; exact h.other rfl rfl rfl rfl rfl rfl fun _ _ => Iff.rfl) _
    (fold_asked (f := State.ban) (fun h _ => h.other rfl rfl rfl rfl rfl rfl fun _ _ => Iff.rfl) _
    (fold_asked (f := State.ask) (fun h a => h.ask a) _ (fold_asked (f := State.refer) (fun h a => h.refer a) _ two)))

theorem Asked.offer {s : State} (h : Asked w W E s) {x : Nat × Member} (good : x.1 ∈ (w.member x.2).defines ∧ ¬W x.2) : Asked w W E (s.offer x) := by
  unfold State.offer
  split
  · exact h
  rename_i free
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at free
  obtain ⟨no,none_⟩ := free
  dsimp only
  -- The library offers the name.
  have fetched : ∀ id, s.settled id = true → s.aliased id = false →
      ∃ m, (if id = x.1 then some x.2 else s.provider id) = some m ∧ (s.pulled m = true ∨ .member m id ∈ s.queue) := fun id on no' => by
    obtain ⟨m,is,e⟩ := h.fetched id on no'
    have : id ≠ x.1 := by rintro rfl; rw [none_] at is; cases is
    exact ⟨m,by simp [this,is],e⟩
  have reasons : ∀ m id, .member m id ∈ s.queue → (if id = x.1 then some x.2 else s.provider id) = some m := fun m id mem => by
    have is := h.reasons m id mem
    have : id ≠ x.1 := by rintro rfl; rw [none_] at is; cases is
    simp [this,is]
  have known : ∀ id m, (if id = x.1 then some x.2 else s.provider id) = some m → id ∈ (w.member m).defines ∧ ¬W m := fun id m is => by
    by_cases e : id = x.1
    · subst e; simp only [ite_true] at is; cases is; exact good
    · simp only [e,ite_false] at is; exact h.known id m is
  split
  · rename_i asked
    refine ⟨fun id on no' => ?_,fun m id mem => ?_,known,h.read,fun id n d p => ?_⟩
    · simp only [State.fetch,mark_iff] at on no' ⊢
      rcases on with rfl | on
      · exact ⟨x.2,by simp,.inr (by simp)⟩
      · obtain ⟨m,is,e⟩ := fetched id on no'
        exact ⟨m,is,e.imp_right fun y => List.mem_append_left _ y⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact reasons m id mem
      · cases List.mem_singleton.mp mem; simp [State.fetch]
    · simp only [State.fetch,mark_iff] at p ⊢
      by_cases e : id = x.1
      · exact .inl e
      · simp only [e,ite_false] at p; exact .inr (h.due id n d p)
  · rename_i asked
    refine ⟨fetched,reasons,known,h.read,fun id n d p => ?_⟩
    by_cases e : id = x.1
    · subst e
      cases on : s.settled x.1 with
      | true => rfl
      | false => exact absurd (by simp only [on]; simpa using n) asked
    · simp only [e,ite_false] at p; exact h.due id n d p

theorem Asked.step (true_ : w.True W) {s : State} {j js} (h : Asked w W (fun _ => False) s) (front : s.queue = j::js) :
    Asked w W (fun _ => False) (({s with queue := js}).step w j) := by
  have fewer : ∀ m id, .member m id ∈ js → .member m id ∈ s.queue := fun m id mem => by rw [front]; exact List.mem_cons_of_mem _ mem
  cases j with
  | file i =>
    have : Asked w W (fun _ => False) {s with queue := js, loaded := s.loaded ++ [.file i]} := h.other rfl rfl rfl rfl rfl rfl fun _ _ => by rw [front]; simp
    exact this.take (by simp)
  | library l =>
    have : Asked w W (fun _ => False) {s with queue := js} := h.other rfl rfl rfl rfl rfl rfl fun _ _ => by rw [front]; simp
    have all := true_ l
    show Asked w W _ ((w.index l).foldl State.offer _)
    generalize w.index l = xs at all
    clear front fewer h
    generalize ({s with queue := js} : State) = t at this
    induction xs generalizing t with
    | nil => exact this
    | cons x xs ih => exact ih (fun y mem => all y (List.mem_cons_of_mem _ mem)) _ (this.offer (all x List.mem_cons_self))
  | member m a =>
    show Asked w W _ (if s.pulled m then _ else _)
    split
    · rename_i old
      refine ⟨fun id on no => ?_,fun m' id mem => h.reasons m' id (fewer m' id mem),h.known,h.read,h.due⟩
      obtain ⟨m',is,e⟩ := h.fetched id on no
      refine ⟨m',is,?_⟩
      rcases e with e | e
      · exact .inl e
      · rw [front] at e
        rcases List.mem_cons.mp e with e | e
        · cases e; exact .inl old
        · exact .inr e
    · have : Asked w W (· = m) {s with queue := js, pulled := mark s.pulled m, loaded := s.loaded ++ [.member m a]} := by
        refine ⟨fun id on no => ?_,fun m' id mem => h.reasons m' id (fewer m' id mem),h.known,fun m' p a b => ?_,h.due⟩
        · obtain ⟨m',is,e⟩ := h.fetched id on no
          refine ⟨m',is,?_⟩
          simp only [mark_iff]
          rcases e with e | e
          · exact .inl (.inr e)
          · rw [front] at e
            rcases List.mem_cons.mp e with e | e
            · cases e; exact .inl (.inl rfl)
            · exact .inr e
        · rcases mark_iff.mp p with e | p
          · exact absurd e b
          · exact h.read m' p a (fun f => f)
      exact this.take (fun m' e => by rw [e])

/-- **A name without a definition waits for a member if a library offers it.** -/
theorem Asked.waits {s : State} (h : Asked w W (fun _ => False) s) {id : Nat} (needed : s.needed id = true) (open_ : s.closed id = false) :
    (s.provider id).isSome = true ↔ ∃ m, .member m id ∈ s.queue := by
  obtain ⟨no,none_⟩ : s.defined id = false ∧ s.aliased id = false := by simpa [State.closed] using open_
  constructor
  · intro p
    obtain ⟨m,is,e⟩ := h.fetched id (h.due id needed no p) none_
    rcases e with e | e
    · obtain ⟨mem,whole⟩ := h.known id m is
      rw [h.read m e whole (fun f => f) id mem] at no
      cases no
    · exact ⟨m,e⟩
  · rintro ⟨m,mem⟩
    rw [h.reasons m id mem]; rfl

/-- A name gets a fallback. -/
theorem Asked.alias {s : State} (h : Asked w W E s) (a b : Nat) : Asked w W E (s.alias a b) := by
  refine Asked.refer (s := {s with aliased := mark s.aliased a, settled := mark s.settled a}) ?_ b
  refine ⟨fun id on no => ?_,h.reasons,h.known,h.read,fun id n d p => mark_iff.mpr (.inr (h.due id n d p))⟩
  simp only [mark,Bool.or_eq_false_iff,decide_eq_false_iff_not] at no
  rcases mark_iff.mp on with e | on
  · exact absurd e no.1
  · exact h.fetched id on no.2

#print axioms Asked.waits

end PeQueue
