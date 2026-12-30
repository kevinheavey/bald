import WasmWins

/-! wasm-ld's order if no archive member can be loaded: the objects of the command in turn. Bald then skips the replay. -/
open bald_wasm_load_order
namespace WasmReplay

/-- **Nothing here can load a member.** No library is there, no reference finds an archive member, and options only ask for names that an object
defines or that no archive has. -/
structure World.Plain (w : World) (names : Nat) : Prop where
  whole : w.eager = w.objects
  shared : w.libraries = []
  alone : ∀ f < w.objects, ∀ x ∈ w.rows f, x.definition = false → x.weak = false → w.provider x.id = none
  asked : ∀ id ∈ w.roots, w.provider id = none ∨ ∃ f < w.objects, ∃ x ∈ w.rows f, x.definition = true ∧ x.id = id
  small : ∀ f < w.objects, ∀ x ∈ w.rows f, x.id < names
  /-- No file defines a name twice. -/
  twice : ∀ f < w.objects, ((w.rows f).filter (·.definition)).Pairwise (·.id ≠ ·.id)

namespace InOrder
variable {w : World} {names : Nat}

/-- The first `k` objects had their turn. -/
structure Upto (w : World) (names k : Nat) (v : View) : Prop where
  stack : v.stack = []
  parsed : v.parsed = List.range k
  listed : v.listed = List.range k
  first : v.first = []
  unselected : v.unselected = []
  waiting : ∀ m : Nat, v.members[m]? ≠ some load_order.Member.Pending
  size : v.state.length = names
  /-- No library has a name. -/
  kept : ∀ id : Nat, v.state[id]? ≠ some Seen.provided
  old : ∀ f < k, v.progress[f]? = some .Listed
  new : ∀ f, k ≤ f → f < w.objects → v.progress[f]? = some .Unplaced
  long : v.progress.length = w.objects
  /-- Names are only defined by these objects, and all that they define are. -/
  defined : ∀ (id f : Nat) b, v.state[id]? = some (Seen.defined f b) → f < k
  done_ : ∀ f < k, ∀ x ∈ w.rows f, x.definition = true → ∃ g b, v.state[x.id]? = some (Seen.defined g b)

/-- The first `i` symbols of object `k` had their turn. -/
structure Within (w : World) (names k i : Nat) (v : View) : Prop where
  stack : v.stack = [(k,i)]
  parsed : v.parsed = List.range (k+1)
  listed : v.listed = List.range k
  first : v.first = []
  unselected : v.unselected = []
  waiting : ∀ m : Nat, v.members[m]? ≠ some load_order.Member.Pending
  size : v.state.length = names
  /-- No library has a name. -/
  kept : ∀ id : Nat, v.state[id]? ≠ some Seen.provided
  old : ∀ f < k, v.progress[f]? = some .Listed
  open_ : v.progress[k]? = some .Open
  new : ∀ f, k < f → f < w.objects → v.progress[f]? = some .Unplaced
  long : v.progress.length = w.objects
  defined : ∀ (id f : Nat) b, v.state[id]? = some (Seen.defined f b) → f < k ∨ f = k ∧ ∃ j < i, ∃ x, (w.rows k)[j]? = some x ∧ x.definition = true ∧ x.id = id
  done_ : ∀ f < k, ∀ x ∈ w.rows f, x.definition = true → ∃ g b, v.state[x.id]? = some (Seen.defined g b)
  now : ∀ j < i, ∀ x, (w.rows k)[j]? = some x → x.definition = true → ∃ g b, v.state[x.id]? = some (Seen.defined g b)

/-- Names stay defined when another one changes. -/
theorem stays {s : List Seen} {i id : Nat} {y : Seen} (h : ∃ g b, s[id]? = some (Seen.defined g b)) (keep : (∃ g b, y = Seen.defined g b) ∨ id ≠ i) :
    ∃ g b, (s.set i y)[id]? = some (Seen.defined g b) := by
  obtain ⟨g,b,h⟩ := h
  by_cases e : i = id
  · subst e
    rcases keep with ⟨g',b',rfl⟩ | no
    · exact ⟨g',b',by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]⟩
    · exact absurd rfl no
  · exact ⟨g,b,by rw [List.getElem?_set_ne e]; exact h⟩

/-- One more symbol. -/
theorem Within.next (plain : w.Plain names) {k i : Nat} {v : View} (lt : k < w.objects) (h : Within w names k i v) {x : Sym} (hx : (w.rows k)[i]? = some x) :
    Within w names k (i+1) (v.next w k i) := by
  have mx := List.mem_of_getElem? hx
  have fits : x.id < v.state.length := by rw [h.size]; exact plain.small k lt x mx
  -- With another state, if it keeps what is defined.
  have with_ : ∀ {st : List Seen}, st.length = names → (∀ id : Nat, st[id]? ≠ some Seen.provided) →
      (∀ (id f : Nat) b, st[id]? = some (Seen.defined f b) → v.state[id]? = some (Seen.defined f b) ∨ f = k ∧ id = x.id ∧ x.definition = true) →
      (∀ id : Nat, (∃ g b, v.state[id]? = some (Seen.defined g b)) → ∃ g b, st[id]? = some (Seen.defined g b)) →
      (x.definition = true → ∃ g b, st[x.id]? = some (Seen.defined g b)) →
      Within w names k (i+1) {v with stack := v.stack.dropLast ++ [(k,i+1)], state := st} := by
    intro st size kept from_ to_ mine
    refine ⟨by simp [h.stack],h.parsed,h.listed,h.first,h.unselected,h.waiting,size,kept,h.old,h.open_,h.new,h.long,fun id f b hs => ?_,fun f lf y my dy => to_ _ (h.done_ f lf y my dy),
      fun j lj y hy dy => ?_⟩
    · rcases from_ id f b hs with a | ⟨rfl,rfl,d⟩
      · rcases h.defined id f b a with b' | ⟨e,j,lj,y,c⟩
        · exact .inl b'
        · exact .inr ⟨e,j,by omega,y,c⟩
      · exact .inr ⟨rfl,i,by omega,x,hx,d,rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lj with a | rfl
      · exact to_ _ (h.now j a y hy dy)
      · rw [hx] at hy; cases hy; exact mine dy
  -- Setting the name's state.
  have set_ : ∀ {y : Seen}, y ≠ .provided → (∀ f b, y = .defined f b → f = k ∧ x.definition = true) → ((∃ g b, y = Seen.defined g b) ∨ ¬∃ g b, v.state[x.id]? = some (Seen.defined g b)) →
      (x.definition = true → ∃ g b, y = Seen.defined g b) → Within w names k (i+1) {v with stack := v.stack.dropLast ++ [(k,i+1)], state := v.state.set x.id y} := by
    intro y no mine keep is
    refine with_ (by rw [List.length_set]; exact h.size) (fun id => ?_) (fun id f b hs => ?_) (fun id old => stays old ?_) (fun d => ?_)
    · by_cases e : x.id = id
      · subst e; rw [List.getElem?_set_self fits]; simpa using no
      · rw [List.getElem?_set_ne e]; exact h.kept id
    · by_cases e : x.id = id
      · subst e; rw [List.getElem?_set_self fits,Option.some.injEq] at hs
        obtain ⟨a,b⟩ := mine f b hs
        exact .inr ⟨a,rfl,b⟩
      · rw [List.getElem?_set_ne e] at hs; exact .inl hs
    · rcases keep with a | a
      · exact .inl a
      · right; rintro rfl; exact a old
    · obtain ⟨g,b,rfl⟩ := is d
      exact ⟨g,b,List.getElem?_set_self fits⟩
  have same_ : (x.definition = true → ∃ g b, v.state[x.id]? = some (Seen.defined g b)) → Within w names k (i+1) {v with stack := v.stack.dropLast ++ [(k,i+1)]} := fun mine =>
    with_ (st := v.state) h.size h.kept (fun _ _ _ a => .inl a) (fun _ a => a) mine
  have alone_ : ({v with stack := v.stack.dropLast ++ [(k,i+1)]} : View).stack.length = 1 := by simp [h.stack]
  unfold View.next
  rw [hx]
  dsimp only
  have fresh : ¬(∃ g b, v.state[x.id]? = some (Seen.defined g b)) → x.definition = true →
      Within w names k (i+1) (View.defined w {v with stack := v.stack.dropLast ++ [(k,i+1)]} k x) := by
    intro no d
    unfold View.defined
    rw [ite_eq_right (by rw [alone_]; omega)]
    exact set_ (by simp) (fun f b e => by cases e; exact ⟨rfl,d⟩) (.inr no) (fun _ => ⟨_,_,rfl⟩)
  split
  · rename_i d
    split
    · rename_i old weak hs
      -- That can't be in this file, so the object is no longer open.
      have shut : v.progress[old]? ≠ some load_order.Parse.Open := by
        rcases h.defined _ _ _ hs with a | ⟨rfl,j,lj,y,hy,dy,e⟩
        · rw [h.old old a]; simp
        · exfalso
          have pair_ := List.pairwise_filter.mp (plain.twice _ lt)
          have := List.pairwise_iff_getElem.mp pair_ j i (List.getElem?_eq_some_iff.mp hy).1 (List.getElem?_eq_some_iff.mp hx).1 lj
          rw [(List.getElem?_eq_some_iff.mp hy).2,(List.getElem?_eq_some_iff.mp hx).2] at this
          exact this dy d e
      unfold View.redefined
      dsimp only
      rw [ite_eq_right shut]
      split
      · exact set_ (by simp) (fun f b e => by cases e; exact ⟨rfl,d⟩) (.inl ⟨_,_,rfl⟩) (fun _ => ⟨_,_,rfl⟩)
      · exact same_ fun _ => ⟨_,_,hs⟩
    · rename_i hs; exact absurd hs (h.kept _)
    · rename_i no1 no2
      exact fresh (fun ⟨g,b,e⟩ => no1 g b e) d
  · rename_i d
    split
    · exact same_ fun a => absurd a d
    · rename_i strong
      unfold View.referred
      dsimp only
      split
      · exact same_ fun a => absurd a d
      · rename_i idle
        rw [plain.alone k lt x mx (by simpa using d) (by simpa using strong)]
        refine set_ (by simp) (fun f b e => by cases e) (.inr ?_) (fun a => absurd a d)
        rintro ⟨g,b,e⟩
        rw [e] at idle; simp [Seen.done] at idle

/-- The last symbol was the last. -/
theorem Within.ends {k i : Nat} {v : View} (lt : k < w.objects) (h : Within w names k i v) (hx : (w.rows k)[i]? = none) : Upto w names (k+1) (v.next w k i) := by
  have full : (w.rows k).length ≤ i := List.getElem?_eq_none_iff.mp hx
  have e : v.next w k i = v.ended k := by unfold View.next; rw [hx]
  rw [e]
  refine ⟨by simp [View.ended,h.stack],by simpa [View.ended] using h.parsed,by simp [View.ended,h.listed,List.range_succ],h.first,h.unselected,h.waiting,h.size,h.kept,?_,?_,by simpa [View.ended] using h.long,?_,?_⟩
  · intro f lf
    show (v.progress.set k .Listed)[f]? = _
    by_cases e : k = f
    · subst e; rw [List.getElem?_set_self (by rw [h.long]; exact lt)]
    · rw [List.getElem?_set_ne e]; exact h.old f (by omega)
  · intro f le lf
    show (v.progress.set k .Listed)[f]? = _
    rw [List.getElem?_set_ne (by omega)]; exact h.new f (by omega) lf
  · intro id f b hs
    rcases h.defined id f b hs with a | ⟨rfl,_⟩ <;> omega
  · intro f lf x mx dx
    rcases Nat.lt_succ_iff_lt_or_eq.mp lf with a | rfl
    · exact h.done_ f a x mx dx
    · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mx
      exact h.now j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 full) x hj dx

/-- A whole object. -/
theorem Within.drains (plain : w.Plain names) {k : Nat} (lt : k < w.objects) : ∀ {n i : Nat} {v : View}, (w.rows k).length - i = n → Within w names k i v → ∃ v', Drains w v v' ∧ Upto w names (k+1) v' := by
  intro n
  induction n with
  | zero =>
    intro i v e h
    have ended := h.ends lt (List.getElem?_eq_none_iff.mpr (by omega))
    exact ⟨_,.next (by rw [h.stack]; rfl) (.done ended.stack),ended⟩
  | succ n ih =>
    intro i v e h
    obtain ⟨v',a,b⟩ := ih (i := i+1) (by omega) (h.next plain lt (List.getElem?_eq_getElem (by omega)))
    exact ⟨v',.next (by rw [h.stack]; rfl) a,b⟩

/-- An object's parse begins, and ends before any other. -/
theorem Upto.object (plain : w.Plain names) {k : Nat} {v : View} (lt : k < w.objects) (h : Upto w names k v) : ∃ v', Drains w (v.begun k) v' ∧ Upto w names (k+1) v' := by
  refine Within.drains plain lt (n := (w.rows k).length) (i := 0) rfl ?_
  unfold View.begun
  rw [ite_eq_left (h.new k (Nat.le_refl _) lt)]
  refine ⟨by simp [h.stack],by simp [h.parsed,List.range_succ],h.listed,h.first,h.unselected,h.waiting,h.size,h.kept,fun f lf => ?_,?_,fun f lf l => ?_,by simpa using h.long,
    fun id f b hs => .inl (h.defined id f b hs),h.done_,fun j lj => absurd lj (by omega)⟩
  · show (v.progress.set k .Open)[f]? = _
    rw [List.getElem?_set_ne (by omega)]; exact h.old f lf
  · show (v.progress.set k .Open)[k]? = _
    rw [List.getElem?_set_self (by rw [h.long]; exact lt)]
  · show (v.progress.set k .Open)[f]? = _
    rw [List.getElem?_set_ne (by omega)]; exact h.new f (by omega) l

/-- An archive member that has its turn only becomes known. -/
theorem Upto.member {k m : Nat} {v : View} (h : Upto w names k v) : Offers w m v {v with members := v.members.set m .Lazy} ∧ Upto w names k {v with members := v.members.set m .Lazy} := by
  refine ⟨?_,h.stack,h.parsed,h.listed,h.first,h.unselected,fun n => ?_,h.size,h.kept,h.old,h.new,h.long,h.defined,h.done_⟩
  · unfold Offers
    rw [decide_eq_false (h.waiting m)]
    induction w.definitions m with
    | nil => exact .nil _
    | cons id l ih => exact .cons (by unfold OffersName; simp) ih
  · show (v.members.set m load_order.Member.Lazy)[n]? ≠ _
    by_cases e : m = n
    · subst e
      by_cases lt : m < v.members.length
      · rw [List.getElem?_set_self lt]; simp
      · rw [List.getElem?_eq_none (by simp; omega)]; simp
    · rw [List.getElem?_set_ne e]; exact h.waiting n

/-- What precedes an object changes nothing else. -/
theorem Upto.precedes (plain : w.Plain names) {k o : Nat} : ∀ {n : Nat} {v : View} {t : Turns}, w.positions.length - t.members = n → Upto w names k v →
    ∃ v' t', Precedes w o v t v' t' ∧ Upto w names k v' := by
  have none_ : ∀ t, w.library? o t = none := by intro t; unfold World.library?; simp [plain.shared]
  intro n
  induction n with
  | zero =>
    intro v t e h
    refine ⟨v,t,.stop (none_ t) ?_,h⟩
    rintro ⟨x,hx,_⟩
    have := (List.getElem?_eq_some_iff.mp hx).1
    omega
  | succ n ih =>
    intro v t e h
    by_cases due : w.due o t
    · obtain ⟨a,b⟩ := h.member (m := t.members)
      obtain ⟨v',t',c,d⟩ := ih (t := {t with members := t.members+1}) (by simp only; omega) b
      exact ⟨v',t',.member (none_ t) due a c,d⟩
    · exact ⟨v,t,.stop (none_ t) due,h⟩

theorem Upto.follows (plain : w.Plain names) : ∀ {n k : Nat} {v : View} {t : Turns}, w.objects - k = n → k ≤ w.objects → Upto w names k v →
    ∃ v', Follows w k v t v' ∧ Upto w names w.objects v' := by
  intro n
  induction n with
  | zero =>
    intro k v t e le h
    have e : k = w.objects := by omega
    subst e
    obtain ⟨v',t',a,b⟩ := h.precedes plain (o := w.objects) (t := t) rfl
    refine ⟨v',?_,b⟩
    rw [← plain.whole] at a ⊢
    exact .last a
  | succ n ih =>
    intro k v t e le h
    obtain ⟨u,t',a,b⟩ := h.precedes plain (o := k) (t := t) rfl
    obtain ⟨u',c,d⟩ := b.object plain (by omega)
    obtain ⟨v',f,g⟩ := ih (t := t') (by omega) (by omega) d
    exact ⟨v',.object (by rw [plain.whole]; omega) a c f,g⟩

theorem start (w : World) (names : Nat) : Upto w names 0 (w.start names) := by
  have absent : ∀ id : Nat, ∀ y, (w.start names).state[id]? = some y → y = .absent := by
    intro id y h
    exact List.eq_of_mem_replicate (List.mem_of_getElem? h)
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun m h => ?_,by simp [World.start],fun id h => ?_,fun f lf => absurd lf (by omega),fun f _ l => ?_,by simp [World.start],fun id f b h => ?_,
    fun f lf => absurd lf (by omega)⟩
  · have := List.eq_of_mem_replicate (List.mem_of_getElem? h); cases this
  · have := absent id _ h; cases this
  · simp [World.start,l]
  · have := absent id _ h; cases this

/-- Options load nothing either. -/
theorem Upto.roots (plain : w.Plain names) {v : View} (h : Upto w names w.objects v) : ∀ {l : List Nat}, (∀ id ∈ l, id ∈ w.roots) → Each (Rooted w) v l v := by
  intro l
  induction l with
  | nil => exact fun _ => .nil _
  | cons id l ih =>
    intro sub
    refine .cons ?_ (ih fun i m => sub i (List.mem_cons_of_mem _ m))
    unfold Rooted
    rcases plain.asked id (sub id (List.mem_cons_self ..)) with e | ⟨f,lf,x,mx,dx,rfl⟩
    · rw [e]; split <;> rfl
    · obtain ⟨g,b,hs⟩ := h.done_ f lf x mx dx
      rw [ite_eq_left (by rw [hs]; rfl)]

end InOrder

/-- **If nothing can load a member, the objects have the order of the command,** in both of wasm-ld's orders, and no name is noted. -/
theorem in_order {w : World} {names : Nat} (plain : w.Plain names) : ∃ v, Follows w 0 (w.start names) ⟨0,0⟩ v ∧ Each (Rooted w) v w.roots v ∧
    v.parsed = List.range w.objects ∧ v.listed = List.range w.objects ∧ v.first = [] ∧ v.unselected = [] := by
  obtain ⟨v,a,b⟩ := InOrder.Upto.follows plain (k := 0) (t := ⟨0,0⟩) rfl (Nat.zero_le _) (InOrder.start w names)
  exact ⟨v,a,b.roots plain fun _ m => m,b.parsed,b.listed,b.first,b.unselected⟩

section
open WasmLink WasmLink.Meaning CoreLink

/-- **Such a link needs no replay:** its files are those of the command in their order. -/
theorem found_in_order {g : Setting} (good : g.Good) (plain : g.w.Plain g.names) {inputs es} (lists : g.Lists inputs 0 0 0 es) (placed : g.w.Placed es 0 0 0)
    {needs : List (Option Nat × String)} (named : ∀ i ∈ needs, g.Named i.1 i.2) (numbers : g.w.roots = needs.filterMap (·.1))
    {multiple : Bool} {pool pool' : Pool Meaning.Task} {work : List (List Meaning.Task)} {s : Loading} (shelved : shelveAll (#[],[]) inputs = .ok (pool,work))
    (run : Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map fun i => .need i.2) = .ok (s,pool'))
    {l : Link} (files : l.files = s.files) (groups : l.groups = s.groups) (chosen : ∀ z, l.chosen[z]? = (s.names.getD z {}).row) (right : Chosen l) :
    g.Found l (List.range g.w.objects) (List.range g.w.objects) [] := by
  obtain ⟨v,follows,rooted,parsed,listed,first,unselected⟩ := in_order plain
  obtain ⟨sim,empty⟩ := same_order good lists placed named numbers follows rooted unselected shelved run
  have := sim.found empty good (fun f lt => by rw [parsed,List.mem_range,← plain.whole]; exact lt) files groups chosen right
  rwa [parsed,listed,first] at this
end

#print axioms in_order
#print axioms found_in_order
end WasmReplay
