import PeQueueMany

/-! Of a file that was parsed ahead, Bald reads only the names that may be new. The others change nothing when the file's turn comes. -/
namespace PeQueue

/-- `new` is `all` without some of the names that `P` holds for. -/
inductive Skim (P : Nat → Prop) : List Nat → List Nat → Prop
  | nil : Skim P [] []
  | keep (a : Nat) {all new} (rest : Skim P all new) : Skim P (a::all) (a::new)
  | drop {a : Nat} {all new} (old : P a) (rest : Skim P all new) : Skim P (a::all) new

theorem Skim.mono {P Q : Nat → Prop} (more : ∀ id, P id → Q id) {all new : List Nat} (h : Skim P all new) : Skim Q all new := by
  induction h with
  | nil => exact .nil
  | keep a _ ih => exact .keep a ih
  | drop old _ ih => exact .drop (more _ old) ih

theorem Skim.refl (P : Nat → Prop) : ∀ l : List Nat, Skim P l l
  | [] => .nil
  | a::l => .keep a (Skim.refl P l)

theorem Skim.append {P : Nat → Prop} {a b c d : List Nat} (h : Skim P a b) (k : Skim P c d) : Skim P (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | keep a _ ih => exact .keep a ih
  | drop old _ ih => exact .drop old ih

theorem Skim.filter {P : Nat → Prop} (keep : Nat → Bool) (old : ∀ id, keep id = false → P id) : ∀ l : List Nat, Skim P l (l.filter keep)
  | [] => .nil
  | a::l => by
    cases k : keep a with
    | true => rw [List.filter_cons_of_pos k]; exact .keep a (filter keep old l)
    | false => rw [List.filter_cons_of_neg (by simp [k])]; exact .drop (old a k) (filter keep old l)

/-- `new` has the names of `all`, in any order, but for some that `P` holds for. -/
structure Covers (P : Nat → Prop) (all new : List Nat) : Prop where
  sound : ∀ a ∈ new, a ∈ all
  whole : ∀ a ∈ all, a ∈ new ∨ P a

theorem Skim.covers {P : Nat → Prop} {all new : List Nat} (h : Skim P all new) : Covers P all new := by
  induction h with
  | nil => exact ⟨by simp,by simp⟩
  | keep a _ ih => exact ⟨fun b m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih.sound b m),
      fun b m => (List.mem_cons.mp m).elim (fun e => .inl (e ▸ List.mem_cons_self)) fun m => (ih.whole b m).imp_left (List.mem_cons_of_mem _)⟩
  | drop old _ ih => exact ⟨fun b m => List.mem_cons_of_mem _ (ih.sound b m),fun b m => (List.mem_cons.mp m).elim (fun e => .inr (e ▸ old)) (ih.whole b)⟩

/-- `new` says what is left to do of `r` if the names in `done` have definitions and those in `seen` were met before. -/
structure News (done seen : Nat → Prop) (r new : Reads) : Prop where
  defines : Covers done r.defines new.defines
  needs : Skim (fun id => seen id ∨ id ∈ r.defines) r.needs new.needs
  rest : new = {r with defines := new.defines, needs := new.needs}

theorem News.mono {done seen done' seen' : Nat → Prop} {r new : Reads} (h : News done seen r new) (a : ∀ id, done id → done' id) (b : ∀ id, seen id → seen' id) :
    News done' seen' r new := ⟨⟨h.defines.sound,fun id m => (h.defines.whole id m).imp_right (a id)⟩,h.needs.mono fun id => Or.imp_left (b id),h.rest⟩

theorem News.refl (done seen : Nat → Prop) (r : Reads) : News done seen r r := ⟨(Skim.refl _ _).covers,.refl _ _,rfl⟩

/-- The walk has met the name. -/
def Known (s : State) (id : Nat) : Prop := s.defined id = true ∨ s.needed id = true

/-- Every name that is needed was asked for, if a library offers it. -/
def Due (s : State) : Prop := ∀ id, s.needed id = true → s.defined id = false → (s.provider id).isSome = true → s.settled id = true

/-- A later state: names were added, and work that isn't a file. -/
structure Grows (s t : State) : Prop where
  defined : ∀ id, s.defined id = true → t.defined id = true
  needed : ∀ id, s.needed id = true → t.needed id = true
  pulled : t.pulled = s.pulled
  queue : ∃ more, t.queue = s.queue ++ more ∧ ∀ i, .file i ∉ more

theorem Grows.refl (s : State) : Grows s s := ⟨fun _ h => h,fun _ h => h,rfl,[],by simp,by simp⟩

theorem Grows.trans {s t u : State} (h : Grows s t) (k : Grows t u) : Grows s u := by
  obtain ⟨a,ea,na⟩ := h.queue
  obtain ⟨b,eb,nb⟩ := k.queue
  exact ⟨fun id x => k.defined id (h.defined id x),fun id x => k.needed id (h.needed id x),k.pulled.trans h.pulled,a ++ b,by rw [eb,ea,List.append_assoc],
    fun i mem => (List.mem_append.mp mem).elim (na i) (nb i)⟩

theorem Grows.known {s t : State} (h : Grows s t) {id : Nat} : Known s id → Known t id := Or.imp (h.defined id) (h.needed id)

theorem grows_fold {α : Type} {f : State → α → State} (one : ∀ s a, Grows s (f s a)) (l : List α) : ∀ s : State, Grows s (l.foldl f s) := by
  induction l with
  | nil => exact .refl
  | cons a l ih => exact fun s => (one s a).trans (ih _)

theorem grows_define (s : State) (id : Nat) : Grows s (s.define id) := ⟨fun _ h => mark_iff.mpr (.inr h),fun _ h => h,rfl,[],by simp [State.define],by simp⟩

theorem grows_refer (s : State) (id : Nat) : Grows s (s.refer id) := by
  unfold State.refer
  split
  · exact .refl s
  · dsimp only
    split
    · exact ⟨fun _ h => h,fun _ h => mark_iff.mpr (.inr h),rfl,[],by simp,by simp⟩
    · split
      · exact ⟨fun _ h => h,fun _ h => mark_iff.mpr (.inr h),rfl,_,rfl,by simp⟩
      · exact ⟨fun _ h => h,fun _ h => mark_iff.mpr (.inr h),rfl,[],by simp,by simp⟩

theorem grows_ask (s : State) (l : Nat) : Grows s (s.ask l) := by
  unfold State.ask
  split
  · exact .refl s
  · exact ⟨fun _ h => h,fun _ h => h,rfl,_,rfl,by simp⟩

theorem grows_ban (s : State) (l : Nat) : Grows s (s.ban l) := ⟨fun _ h => h,fun _ h => h,rfl,[],by simp [State.ban],by simp⟩

theorem grows_declare (s : State) (p : Nat × Nat) : Grows s (s.declare p) := by
  unfold State.declare
  split
  · exact .refl s
  · exact ⟨fun _ h => h,fun _ h => h,rfl,[],by simp,by simp⟩

theorem grows_offer (s : State) (x : Nat × Member) : Grows s (s.offer x) := by
  unfold State.offer
  split
  · exact .refl s
  · dsimp only
    split
    · exact ⟨fun _ h => h,fun _ h => h,rfl,_,rfl,by simp⟩
    · exact ⟨fun _ h => h,fun _ h => h,rfl,[],by simp,by simp⟩

theorem fold_defined (l : List Nat) : ∀ (s : State), ∀ id ∈ l, (l.foldl State.define s).defined id = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s id mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (grows_fold grows_define l _).defined _ (mark_iff.mpr (.inl rfl))
    · exact ih _ id mem

theorem fold_known (l : List Nat) : ∀ (s : State), ∀ id ∈ l, Known (l.foldl State.refer s) id := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s id mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine (grows_fold grows_refer l _).known ?_
      unfold State.refer
      split
      · rename_i h; exact .inl h
      · dsimp only
        split
        · exact .inr (mark_iff.mpr (.inl rfl))
        · split
          · exact .inr (mark_iff.mpr (.inl rfl))
          · exact .inr (mark_iff.mpr (.inl rfl))
    · exact ih _ id mem

/-- The end of reading a file changes no names. -/
theorem grows_rest (r : Reads) (s : State) : Grows s (s.rest r) :=
  (grows_fold grows_ask _ _).trans ((grows_fold grows_ban _ _).trans (grows_fold grows_declare _ _))

theorem grows_take (s : State) (r : Reads) : Grows s (s.take r) :=
  (grows_fold grows_define _ _).trans ((grows_fold grows_refer _ _).trans (grows_rest r _))

/-- A file's names are known once it was read. -/
theorem take_names (s : State) (r : Reads) : (∀ id ∈ r.defines, (s.take r).defined id = true) ∧ ∀ id ∈ r.needs, Known (s.take r) id :=
  ⟨fun id mem => (grows_rest r _).defined id ((grows_fold grows_refer _ _).defined id (fold_defined _ s id mem)),
    fun id mem => (grows_rest r _).known (fold_known _ _ id mem)⟩

/-! ## What is left out changes nothing -/

theorem mark_old {α : Type} [DecidableEq α] {f : α → Bool} {a : α} (h : f a = true) : mark f a = f := by
  funext b
  unfold mark
  by_cases e : b = a
  · rw [e,h]; simp
  · simp [e]

theorem define_old {s : State} {id : Nat} (h : s.defined id = true) : s.define id = s := by unfold State.define; rw [mark_old h]

theorem refer_old {s : State} (due : Due s) {id : Nat} (h : Known s id) : s.refer id = s := by
  unfold State.refer
  split
  · rfl
  · rename_i no
    have needed := h.resolve_left no
    rw [mark_old needed]
    dsimp only
    split
    · rfl
    · rename_i open_
      split
      · rename_i m there
        exact absurd (due id needed (by simpa using no) (by simp [there])) open_
      · rfl

theorem Due.refer {s : State} (h : Due s) (id : Nat) : Due (s.refer id) := by
  unfold State.refer
  split
  · exact h
  · dsimp only
    split
    · rename_i on
      intro i n d p
      rcases mark_iff.mp n with rfl | n
      · exact on
      · exact h i n d p
    · split
      · intro i n d p
        rcases mark_iff.mp n with rfl | n
        · exact mark_iff.mpr (.inl rfl)
        · exact mark_iff.mpr (.inr (h i n d p))
      · rename_i none_
        intro i n d p
        rcases mark_iff.mp n with rfl | n
        · exact absurd p (by simp [none_])
        · exact h i n d p

theorem Due.define {s : State} (h : Due s) (id : Nat) : Due (s.define id) := fun i n d p => h i n (by
  simp only [State.define,mark,Bool.or_eq_false_iff] at d; exact d.2) p

theorem Due.fold {α : Type} {f : State → α → State} (one : ∀ {s}, Due s → ∀ a, Due (f s a)) (l : List α) : ∀ {s : State}, Due s → Due (l.foldl f s) := by
  induction l with
  | nil => exact id
  | cons a l ih => exact fun h => ih (one h a)

theorem covers_define {P : Nat → Prop} {all new : List Nat} (h : Covers P all new) {s : State} (old : ∀ id, P id → s.defined id = true) :
    new.foldl State.define s = all.foldl State.define s := by
  rw [defines_eq,defines_eq]
  congr 1
  funext id
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨Or.imp_left (h.sound id),fun x => x.elim (fun m => (h.whole id m).imp_right (old id)) .inr⟩

theorem skim_refer {P : Nat → Prop} {all new : List Nat} (h : Skim P all new) : ∀ {s : State}, Due s → (∀ id, P id → Known s id) →
    new.foldl State.refer s = all.foldl State.refer s := by
  induction h with
  | nil => exact fun _ _ => rfl
  | keep a _ ih => exact fun due old => ih (due.refer a) fun id p => (grows_refer _ a).known (old id p)
  | drop p _ ih => intro s due old; rw [List.foldl_cons,refer_old due (old _ p)]; exact ih due old

/-- **Reading what is new of a file is reading the file.** -/
theorem News.take {s : State} (due : Due s) {r new : Reads} (h : News (s.defined · = true) (Known s) r new) : s.take new = s.take r := by
  rw [h.rest]
  unfold State.take
  dsimp only
  rw [covers_define h.defines fun _ p => p]
  rw [skim_refer h.needs (Due.fold Due.define _ due) fun id p => p.elim (grows_fold grows_define _ _).known fun mem => .inl (fold_defined _ s id mem)]

theorem Due.other {s t : State} (h : Due s) (a : t.needed = s.needed) (b : t.defined = s.defined) (c : t.provider = s.provider) (d : t.settled = s.settled) : Due t := by
  unfold Due; rw [a,b,c,d]; exact h

theorem Due.ask {s : State} (h : Due s) (l : Nat) : Due (s.ask l) := by
  unfold State.ask; split
  · exact h
  · exact h.other rfl rfl rfl rfl

theorem Due.declare {s : State} (h : Due s) (p : Nat × Nat) : Due (s.declare p) := by
  unfold State.declare; split
  · exact h
  · exact h.other rfl rfl rfl rfl

theorem Due.take {s : State} (h : Due s) (r : Reads) : Due (s.take r) :=
  Due.fold Due.declare _ (Due.fold (f := State.ban) (fun h _ => h.other rfl rfl rfl rfl) _ (Due.fold Due.ask _ (Due.fold Due.refer _ (Due.fold Due.define _ h))))

theorem Due.offer {s : State} (h : Due s) (x : Nat × Member) : Due (s.offer x) := by
  unfold State.offer
  split
  · exact h
  · dsimp only
    split
    · intro i n d p
      by_cases e : i = x.1
      · exact mark_iff.mpr (.inl e)
      · exact mark_iff.mpr (.inr (h i n d (by simpa [State.fetch,e] using p)))
    · rename_i no
      intro i n d p
      by_cases e : i = x.1
      · subst e
        have n : s.needed x.1 = true := n
        simp only [n,Bool.true_and,Bool.not_eq_true',Bool.not_eq_false] at no
        exact no
      · exact h i n d (by simpa [e] using p)

theorem grows_alias (s : State) (a b : Nat) : Grows s (s.alias a b) :=
  have : Grows s {s with aliased := mark s.aliased a, settled := mark s.settled a} := ⟨fun _ h => h,fun _ h => h,rfl,[],by simp,by simp⟩
  this.trans (grows_refer _ b)

theorem Due.alias {s : State} (h : Due s) (a b : Nat) : Due (s.alias a b) :=
  Due.refer (s := {s with aliased := mark s.aliased a, settled := mark s.settled a}) (fun i n d p => mark_iff.mpr (.inr (h i n d p))) b

/-! ## Along the queue -/

/-- What was worked out ahead for the files in the queue holds when their turn comes: it leaves out only names that are known by then. -/
def Ahead (w : World) (news : Nat → Reads → Prop) (s : State) : Prop := ∀ pre i post, s.queue = pre ++ .file i::post → ∀ new, news i new →
  News (fun id => s.defined id = true ∨ ∃ j, .file j ∈ pre ∧ id ∈ (w.file j).defines)
    (fun id => Known s id ∨ ∃ j, .file j ∈ pre ∧ (id ∈ (w.file j).defines ∨ id ∈ (w.file j).needs)) (w.file i) new

theorem Ahead.front {w : World} {news} {s : State} (h : Ahead w news s) {i js} (front : s.queue = .file i::js) {new} (is : news i new) :
    News (s.defined · = true) (Known s) (w.file i) new :=
  (h [] i js front new is).mono (fun _ x => x.elim (fun y => y) fun ⟨_,no,_⟩ => (List.not_mem_nil no).elim) fun _ x => x.elim (fun y => y) fun ⟨_,no,_⟩ => (List.not_mem_nil no).elim

/-- A file in a longer queue was in the queue before. -/
theorem file_in {q more pre post : List Job} {i : Nat} (e : q ++ more = pre ++ .file i::post) (no : ∀ i, .file i ∉ more) : ∃ post', q = pre ++ .file i::post' := by
  rcases List.append_eq_append_iff.mp e with ⟨a,rfl,eq⟩ | ⟨c,rfl,eq⟩
  · exact absurd (by rw [eq]; simp) (no i)
  · cases c with
    | nil => exact absurd (by rw [List.nil_append] at eq; rw [← eq]; simp) (no i)
    | cons b c => cases (List.cons.inj eq).1; exact ⟨c,rfl⟩

theorem Ahead.grows {w : World} {news} {s t : State} (h : Ahead w news s) (g : Grows s t) : Ahead w news t := by
  intro pre i post e new is
  obtain ⟨more,eq,no⟩ := g.queue
  obtain ⟨post',there⟩ := file_in (eq ▸ e) no
  exact (h pre i post' there new is).mono (fun id => Or.imp_left (g.defined id)) fun id => Or.imp_left g.known

/-- Without files in the queue there is nothing to hold. -/
theorem Ahead.none_ {w : World} {news} {s : State} (h : ∀ i, .file i ∉ s.queue) : Ahead w news s := fun pre i post e => absurd (by rw [e]; simp) (h i)

/-- The first in the queue has its turn. -/
theorem Ahead.pop {w : World} {news} {s t : State} (h : Ahead w news s) {j js} (front : s.queue = j::js) (defined : ∀ id, s.defined id = true → t.defined id = true)
    (needed : ∀ id, s.needed id = true → t.needed id = true) (queue : ∃ more, t.queue = js ++ more ∧ ∀ i, .file i ∉ more)
    (names : ∀ i, j = .file i → (∀ id ∈ (w.file i).defines, t.defined id = true) ∧ ∀ id ∈ (w.file i).needs, Known t id) : Ahead w news t := by
  intro pre i post e new is
  obtain ⟨more,eq,no⟩ := queue
  obtain ⟨post',there⟩ := file_in (eq ▸ e) no
  refine (h (j::pre) i post' (by rw [front,there]; rfl) new is).mono (fun id x => ?_) fun id x => ?_
  · rcases x with x | ⟨k,mem,x⟩
    · exact .inl (defined id x)
    · rcases List.mem_cons.mp mem with e | mem
      · exact .inl ((names k e.symm).1 id x)
      · exact .inr ⟨k,mem,x⟩
  · rcases x with x | ⟨k,mem,x⟩
    · exact .inl (x.imp (defined id) (needed id))
    · rcases List.mem_cons.mp mem with e | mem
      · exact .inl (x.elim (fun x => .inl ((names k e.symm).1 id x)) ((names k e.symm).2 id))
      · exact .inr ⟨k,mem,x⟩

/-- Reading `r` after some work was noted. -/
theorem grows_step (w : World) (s : State) (j : Job) (no : ∀ m id, j ≠ .member m id) : Grows s (s.step w j) := by
  cases j with
  | file i =>
    have : Grows s {s with loaded := s.loaded ++ [Job.file i]} := ⟨fun _ h => h,fun _ h => h,rfl,[],by simp,by simp⟩
    exact this.trans (grows_take _ _)
  | library l => exact grows_fold grows_offer _ _
  | member m id => exact absurd rfl (no m id)

/-- What a step for a member does to the names and the queue. -/
theorem grows_member (w : World) (s : State) (m : Member) (id : Nat) : Grows {s with pulled := (s.step w (.member m id)).pulled} (s.step w (.member m id)) := by
  unfold State.step
  dsimp only
  split
  · exact .refl s
  · have : Grows {s with pulled := mark s.pulled m} {s with pulled := mark s.pulled m, loaded := s.loaded ++ [Job.member m id]} :=
      ⟨fun _ h => h,fun _ h => h,rfl,[],by simp,by simp⟩
    have g := this.trans (grows_take _ (w.member m))
    rw [g.pulled]
    exact g

theorem Ahead.step {w : World} {news} {s : State} (h : Ahead w news s) {j js} (front : s.queue = j::js) : Ahead w news (({s with queue := js}).step w j) := by
  cases j with
  | file i =>
    have g := grows_step w {s with queue := js} (.file i) (by simp)
    exact h.pop front g.defined g.needed g.queue fun k e => by cases e; exact take_names _ _
  | library l =>
    have g := grows_step w {s with queue := js} (.library l) (by simp)
    exact h.pop front g.defined g.needed g.queue (by simp)
  | member m id =>
    have g := grows_member w {s with queue := js} m id
    exact h.pop front g.defined g.needed g.queue (by simp)

theorem Due.step {w : World} {s : State} (h : Due s) (j : Job) : Due (s.step w j) := by
  cases j with
  | file i => exact Due.take (s := {s with loaded := s.loaded ++ [Job.file i]}) (h.other rfl rfl rfl rfl) _
  | library l => exact Due.fold Due.offer _ h
  | member m id =>
    unfold State.step
    dsimp only
    split
    · exact h
    · exact Due.take (s := {s with pulled := mark s.pulled m, loaded := s.loaded ++ [Job.member m id]}) (h.other rfl rfl rfl rfl) _

/-! ## What a member is loaded for -/

/-- The members that are offered or queued for a name define it. -/
structure Meant (w : World) (s : State) : Prop where
  offered : ∀ id m, s.provider id = some m → id ∈ (w.member m).defines
  queued : ∀ m id, .member m id ∈ s.queue → id ∈ (w.member m).defines

/-- The members of the libraries define the names that they are listed for. -/
def Lists (w : World) : Prop := ∀ l, ∀ x ∈ w.index l, x.1 ∈ (w.member x.2).defines

variable {w : World}

theorem Meant.other {s t : State} (h : Meant w s) (a : t.provider = s.provider) (b : ∀ m id, .member m id ∈ t.queue → .member m id ∈ s.queue) : Meant w t :=
  ⟨by rw [a]; exact h.offered,fun m id x => h.queued m id (b m id x)⟩

theorem Meant.fold {α : Type} {f : State → α → State} (one : ∀ {s}, Meant w s → ∀ a, Meant w (f s a)) (l : List α) : ∀ {s : State}, Meant w s → Meant w (l.foldl f s) := by
  induction l with
  | nil => exact id
  | cons a l ih => exact fun h => ih (one h a)

theorem Meant.fetch {s : State} (h : Meant w s) {id : Nat} {m : Member} (mine : id ∈ (w.member m).defines) : Meant w (s.fetch id m) :=
  ⟨h.offered,fun m' id' x => by
    rcases List.mem_append.mp x with x | x
    · exact h.queued m' id' x
    · cases List.mem_singleton.mp x; exact mine⟩

theorem Meant.refer {s : State} (h : Meant w s) (id : Nat) : Meant w (s.refer id) := by
  unfold State.refer
  split
  · exact h
  · dsimp only
    split
    · exact h.other rfl fun _ _ x => x
    · split
      · rename_i m there; exact Meant.fetch (s := {s with needed := mark s.needed id}) (h.other rfl fun _ _ x => x) (h.offered id m there)
      · exact h.other rfl fun _ _ x => x

theorem Meant.ask {s : State} (h : Meant w s) (l : Nat) : Meant w (s.ask l) := by
  unfold State.ask; split
  · exact h
  · exact h.other rfl fun _ _ x => by simpa using x

theorem Meant.declare {s : State} (h : Meant w s) (p : Nat × Nat) : Meant w (s.declare p) := by
  unfold State.declare; split
  · exact h
  · exact h.other rfl fun _ _ x => x

theorem Meant.take {s : State} (h : Meant w s) (r : Reads) : Meant w (s.take r) :=
  Meant.fold Meant.declare _ (Meant.fold (f := State.ban) (fun h _ => h.other rfl fun _ _ x => x) _ (Meant.fold Meant.ask _ (Meant.fold Meant.refer _
    (Meant.fold (f := State.define) (fun h _ => h.other rfl fun _ _ x => x) _ h))))

theorem Meant.offer {s : State} (h : Meant w s) {x : Nat × Member} (mine : x.1 ∈ (w.member x.2).defines) : Meant w (s.offer x) := by
  have more : Meant w {s with provider := fun id => if id = x.1 then some x.2 else s.provider id} := ⟨fun id m is => by
    dsimp only at is
    split at is
    · rename_i e; cases is; rw [e]; exact mine
    · exact h.offered id m is,h.queued⟩
  unfold State.offer
  split
  · exact h
  · dsimp only
    split
    · exact more.fetch mine
    · exact more

theorem Meant.alias {s : State} (h : Meant w s) (a b : Nat) : Meant w (s.alias a b) :=
  Meant.refer (s := {s with aliased := mark s.aliased a, settled := mark s.settled a}) (h.other rfl fun _ _ x => x) b

theorem Meant.step {s : State} (lists : Lists w) (h : Meant w s) (j : Job) : Meant w (s.step w j) := by
  cases j with
  | file i => exact Meant.take (s := {s with loaded := s.loaded ++ [Job.file i]}) (h.other rfl fun _ _ x => x) _
  | library l =>
    have all : ∀ (xs : List (Nat × Member)), (∀ x ∈ xs, x.1 ∈ (w.member x.2).defines) → ∀ {s}, Meant w s → Meant w (xs.foldl State.offer s) := fun xs => by
      induction xs with
      | nil => exact fun _ _ h => h
      | cons x xs ih => exact fun good _ h => ih (fun y m => good y (List.mem_cons_of_mem _ m)) (h.offer (good x List.mem_cons_self))
    exact all _ (lists l) h
  | member m id =>
    unfold State.step
    dsimp only
    split
    · exact h
    · exact Meant.take (s := {s with pulled := mark s.pulled m, loaded := s.loaded ++ [Job.member m id]}) (h.other rfl fun _ _ x => x) _

end PeQueue
