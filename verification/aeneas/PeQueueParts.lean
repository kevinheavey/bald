import PeQueue

/-! The steps of the Lean linker's selection besides the queue itself (`Choosing.settle`): names and libraries that it asks for, and what a run adds. -/
open PeLink CoreLink
namespace PeQueue
variable {g : Setting} {M : Member → Prop} {L : Nat → Prop} {libs : Std.HashMap String Nat} {P : ObjectFile → Prop}

/-- **Names are asked for.** -/
theorem Sim.asks (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) {s : State} {c d : Choosing}
    {pool : Pool Task} {work : List Task} (h : Sim g M L libs s c pool work) (filed : Filed P c.resolved) {ids : List Nat} (small : ∀ id ∈ ids, id < g.names)
    {asked : List Nat} (ok : c.ask (ids.map g.spell) = .ok (d,asked)) :
    Sim g M L libs (ids.foldl State.refer s) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ Filed P d.resolved ∧
      d.resolved.files = c.resolved.files ∧ d.alternates = c.alternates := by
  obtain ⟨r,asks,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨filed',files,_⟩ := filed.ask h.named.exact_ asks
  obtain ⟨u,need,asks⟩ := bind_ok.mp asks
  cases asks
  obtain ⟨e,_,has,asks⟩ := need_names (by simp) h.named.exact_ need
  have named := h.named.taken spells (r := ⟨[],ids,[],[],[]⟩) (u := u) (fun id m => small id (by simpa using m)) e (fun n => by rw [has]; simp)
    (fun n => by rw [asks]; simp [Function.comp_def])
  simp only [List.foldl_nil] at named
  obtain ⟨a,b,p,n⟩ := refers_same ids s
  have wants : (ids.map g.spell).flatMap (u.supplier c.suppliers) = ids.flatMap fun id => (s.wants id).map g.place := by
    rw [List.flatMap_map,List.flatMap_def,List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun id m => ?_)
    rw [named.supplier (small id m) fun no => by
      rw [n id (by simp only [State.closed,Bool.or_eq_false_iff] at no; rw [← a]; exact no.1)]; simp [m]]
    simp only [State.wants,State.closed,a,b,p]
    congr
  refine ⟨⟨named,h.pooled.refers placed ids wants,h.libraries,fun n l real there => ?_,?_⟩,filed',files,rfl⟩
  · rw [fold_same State.barred refer_barred]; exact h.bars n l real there
  · rw [fold_same State.declared (f := State.refer) refer_declared]; exact h.alts

/-- **Libraries are asked for.** -/
theorem Sim.shelves (placed : g.Placed) {s : State} {c d : Choosing} {pool : Pool Task} {work : List Task} (h : Sim g M L libs s c pool work)
    {ls : List Nat} (real : ∀ l ∈ ls, L l) {names_ : List String} (is : names_.filterMap (libs[·]?) = ls.map g.shelf)
    {asked : List Nat} (ok : c.step (.libraries names_) = .ok (d,asked)) :
    Sim g M L libs (ls.foldl State.ask s) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ d.resolved.files = c.resolved.files ∧
      d.resolved.table = c.resolved.table ∧ d.alternates = c.alternates := by
  cases ok
  dsimp only
  rw [h.libraries,wanted_same names_ h.bars real is]
  have two := h.pooled.asks placed (ls.filter (!s.barred ·)) (fun l m => real l (List.mem_filter.mp m).1) fun l m => by simpa using (List.mem_filter.mp m).2
  rw [← asks_free] at two
  obtain ⟨a,b,p,n⟩ := asks_same ls s
  refine ⟨⟨⟨h.named.exact_,fun id sm => by simp only [State.closed,a,b]; exact h.named.has id sm,
    fun id sm no => by rw [n]; exact h.named.asks id sm (by simpa only [State.closed,a,b] using no),
    fun id sm m is => h.named.offered id sm m (by rw [← p]; exact is),
    fun id sm none_ => by rw [a]; exact h.named.open_ id sm (by rw [← p]; exact none_)⟩,two,rfl,fun n l real there => ?_,?_⟩,rfl,rfl,rfl⟩
  · rw [fold_same State.barred ask_barred]; exact h.bars n l real there
  · rw [fold_same State.declared (f := State.ask) (fun s l => by unfold State.ask; split <;> rfl)]; exact h.alts

/-! ## What was loaded before does not matter -/

/-- The state with `l` loaded before. -/
def State.after (l : List Job) (s : State) : State := {s with loaded := l ++ s.loaded}

theorem fold_after {α : Type} {f : State → α → State} {l : List Job} (one : ∀ s a, f (s.after l) a = (f s a).after l) (xs : List α) (s : State) :
    xs.foldl f (s.after l) = (xs.foldl f s).after l := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,one,ih,List.foldl_cons]

theorem State.after_refer (l : List Job) (s : State) (id : Nat) : (s.after l).refer id = (s.refer id).after l := by
  unfold State.refer
  change (if s.defined id then _ else _) = _
  split
  · rfl
  · dsimp only [State.after]
    split
    · rfl
    · split <;> rfl

theorem State.after_take (l : List Job) (s : State) (r : Reads) : (s.after l).take r = (s.take r).after l := by
  unfold State.take
  rw [fold_after (f := State.define) (fun _ _ => rfl),fold_after (fun s a => State.after_refer l s a),fold_after (f := State.ask) (fun s a => by
      unfold State.ask; change (if s.read a || s.barred a then _ else _) = _; split <;> rfl),fold_after (f := State.ban) (fun _ _ => rfl),
    fold_after (f := State.declare) (fun s a => by unfold State.declare; change (if s.declared.any (·.1 = a.1) then _ else _) = _; split <;> rfl)]

theorem State.after_step (w : World) (l : List Job) (s : State) (j : Job) : (s.after l).step w j = (s.step w j).after l := by
  cases j with
  | file i =>
    have : ({s.after l with loaded := (s.after l).loaded ++ [Job.file i]} : State) = ({s with loaded := s.loaded ++ [Job.file i]} : State).after l := by
      simp [State.after]
    simp only [State.step]
    rw [this,State.after_take]
  | library k =>
    refine fold_after (fun s x => ?_) _ s
    unfold State.offer
    change (if s.defined x.1 || (s.provider x.1).isSome then _ else _) = _
    split
    · rfl
    · dsimp only [State.after]; split <;> rfl
  | member m a =>
    unfold State.step
    change (if s.pulled m then _ else _) = _
    dsimp only
    split
    · rfl
    · have : ({s.after l with pulled := mark (s.after l).pulled m, loaded := (s.after l).loaded ++ [Job.member m a]} : State) =
          ({s with pulled := mark s.pulled m, loaded := s.loaded ++ [Job.member m a]} : State).after l := by simp [State.after]
      rw [this,State.after_take]

theorem drains_after {w : World} {s t : State} (run : State.Drains w s t) : ∀ {l : List Job} {u : State}, s = u.after l → ∃ v, t = v.after l ∧ State.Drains w u v := by
  induction run with
  | done empty => rintro l u rfl; exact ⟨u,rfl,.done empty⟩
  | @next s t j js front _ ih =>
    rintro l u rfl
    obtain ⟨v,e,run⟩ := ih (l := l) (u := ({u with queue := js}).step w j) (by rw [← State.after_step]; rfl)
    exact ⟨v,e,.next front run⟩

/-- **The queue runs, and the Lean linker loads the same files more.** -/
theorem runs_same (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b)
    (files : ∀ i, g.Describes L libs (g.file i) (g.w.file i)) (members : ∀ m, M m → g.Describes L libs (g.member m) (g.w.member m))
    (index : ∀ l, L l → g.rows l = (g.w.index l).map (fun x => (g.spell x.1,g.place x.2)) ∧ ∀ x ∈ g.w.index l, x.1 < g.names ∧ M x.2)
    (inputs : ∀ j o, g.input j = some (.object o) → P o) (agree : ∀ a b, P a → P b → Agree a b)
    {s t : State} (run : State.Drains g.w s t) {c : Choosing} {pool : Pool Task} {work : List Task} {r : Choosing × Pool Task}
    (sim : Sim g M L libs s c pool work) (filed : Filed P c.resolved) (ran : Runs c pool work r) :
    Sim g M L libs t r.1 r.2 [] ∧ Filed P r.1.resolved ∧ ∃ jobs, t.loaded = s.loaded ++ jobs ∧
      r.1.resolved.files.toList = c.resolved.files.toList ++ g.loads jobs := by
  obtain ⟨v,rfl,go⟩ := drains_after run (l := s.loaded) (u := {s with loaded := []}) (by simp [State.after])
  have sim' : Sim g M L libs {s with loaded := []} c pool work :=
    ⟨⟨sim.named.exact_,sim.named.has,sim.named.asks,sim.named.offered,sim.named.open_⟩,
      ⟨sim.pooled.aliased,sim.pooled.settled,sim.pooled.offered,sim.pooled.members,sim.pooled.shelves,sim.pooled.work,sim.pooled.real⟩,sim.libraries,sim.bars,sim.alts⟩
  obtain ⟨a,b,same⟩ := drains_same placed spells files members index inputs agree go (base := c.resolved.files.toList) sim' filed (by simp [Setting.loads]) ran
  exact ⟨⟨⟨a.named.exact_,a.named.has,a.named.asks,a.named.offered,a.named.open_⟩,
      ⟨a.pooled.aliased,a.pooled.settled,a.pooled.offered,a.pooled.members,a.pooled.shelves,a.pooled.work,a.pooled.real⟩,a.libraries,a.bars,a.alts⟩,b,v.loaded,rfl,same⟩
#print axioms runs_same

end PeQueue
