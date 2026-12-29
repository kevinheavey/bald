import PeQueueOrder

/-! The Lean linker's selection for `lld-link` (`Choosing.settle`) goes through the same rounds as the model's walk. -/
open PeLink
open CoreLink hiding Member
open PeQueueRust hiding bind_ok
namespace PeQueueJoin
open PeQueue (State Setting Named Sim Filed Member Asked Job declares runs_same Runs)

/-- What the join takes for granted of names and files: names have one spelling and one order, and the files say what Bald noted. -/
structure Fair (g : Setting) (M : Member → Prop) (L : Nat → Prop) (libs : Std.HashMap String Nat) (P : ObjectFile → Prop) (key : Nat → List Nat) : Prop where
  placed : g.Placed
  spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b
  ordered : ∀ a < g.names, ∀ b < g.names, (g.spell a < g.spell b ↔ key a < key b)
  files : ∀ i, g.Describes L libs (g.file i) (g.w.file i)
  members : ∀ m, M m → g.Describes L libs (g.member m) (g.w.member m)
  index : ∀ l, L l → g.rows l = (g.w.index l).map (fun x => (g.spell x.1,g.place x.2)) ∧ ∀ x ∈ g.w.index l, x.1 < g.names ∧ M x.2
  inputs : ∀ j o, g.input j = some (.object o) → P o
  agree : ∀ a b, P a → P b → PeQueue.Agree a b
  stands : ∀ a < g.names, ∀ b < g.names, P (alternate (g.spell a,g.spell b))

variable {g : Setting} {M : Member → Prop} {L : Nat → Prop} {libs : Std.HashMap String Nat} {P : ObjectFile → Prop} {key : Nat → List Nat}

/-- A file that the Lean linker makes for an alternate name. -/
def Extra (g : Setting) (f : Loaded) : Prop := ∃ a b, f = .object (alternate (g.spell a,g.spell b))

/-- Files with others among them. -/
inductive Woven (E : Loaded → Prop) : List Loaded → List Loaded → Prop
  | nil : Woven E [] []
  | real {f : Loaded} {fs ls : List Loaded} (rest : Woven E fs ls) : Woven E (f::fs) (f::ls)
  | extra {f : Loaded} {fs ls : List Loaded} (is : E f) (rest : Woven E fs ls) : Woven E (f::fs) ls

theorem Woven.append {E : Loaded → Prop} {a b c d : List Loaded} (h : Woven E a b) (k : Woven E c d) : Woven E (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | real _ ih => exact .real ih
  | extra is _ ih => exact .extra is ih

theorem Woven.all {E : Loaded → Prop} : ∀ l : List Loaded, Woven E l l
  | [] => .nil
  | _::l => .real (.all l)

theorem Woven.extras {E : Loaded → Prop} : ∀ {l : List Loaded}, (∀ f ∈ l, E f) → Woven E l []
  | [], _ => .nil
  | _::_, h => .extra (h _ (by simp)) (.extras fun f m => h f (by simp [m]))

/-- The sorted alternates of the Lean linker are those of the model, each once or more in a row. -/
theorem sorted_is (fair : Fair g M L libs P key) {s : State} {c : Choosing} {pool : Pool Task} {work : List Task} (sim : Sim g M L libs s c pool work)
    {l : List (String × String)} (ok : c.sorted = .ok l) : ∃ all pairs : List (Nat × Nat), c.alternates = all.map (spelled g) ∧ l = pairs.map (spelled g) ∧
      squeeze pairs = sorted key s ∧ (∀ p ∈ all, p.1 < g.names ∧ p.2 < g.names) ∧ (∀ p ∈ pairs, p.1 < g.names ∧ p.2 < g.names) ∧
        (∀ p ∈ all, ∀ q ∈ all, p.1 = q.1 → p = q) ∧ (∀ x, x ∈ sorted key s ↔ x ∈ all) ∧ ∀ x, x ∈ pairs ↔ x ∈ all := by
  obtain ⟨all,is,dec,few⟩ := sim.alts
  have mapped : (all.mergeSort fun a b => !decide (key b.1 < key a.1)).map (spelled g) = c.alternates.mergeSort fun a b => !decide (b.1 < a.1) := by
    rw [is]
    refine List.map_mergeSort fun a ma b mb => ?_
    congr 1
    exact decide_eq_decide.mpr (fair.ordered _ (few b mb).1 _ (few a ma).1).symm
  unfold Choosing.sorted at ok
  dsimp only at ok
  rw [← mapped] at ok
  have small : ∀ p ∈ all.mergeSort (fun a b => !decide (key b.1 < key a.1)), p.1 < g.names ∧ p.2 < g.names := fun p m => few p (List.mem_mergeSort.mp m)
  split at ok
  · cases ok
  rename_i none_
  cases ok
  obtain ⟨sq,one,same⟩ := squeeze_sorted (key := key) (all := all) (small := (· < g.names)) (fun p m => (few p m).1)
    (fun a sa b sb e => fair.spells a sa b sb (by
      have x := (fair.ordered a sa b sb).not.mpr (by rw [e]; exact lt_irrefl _)
      have y := (fair.ordered b sb a sa).not.mpr (by rw [e]; exact lt_irrefl _)
      exact Std.le_antisymm (Std.not_lt.mp y) (Std.not_lt.mp x)))
    (fun a b m e => by
      have ma : a ∈ all.mergeSort (fun a b => !decide (key b.1 < key a.1)) := (List.of_mem_zip m).1
      have mb : b ∈ all.mergeSort (fun a b => !decide (key b.1 < key a.1)) := List.mem_of_mem_tail (List.of_mem_zip m).2
      by_contra ne
      cases find : List.find? (fun x => x.1.1 == x.2.1 && x.1.2 != x.2.2) (((all.mergeSort fun a b => !decide (key b.1 < key a.1)).map (spelled g)).zip
          ((all.mergeSort fun a b => !decide (key b.1 < key a.1)).map (spelled g)).tail) with
      | some y => exact none_ y.1 y.2 find
      | none =>
        refine List.find?_eq_none.mp find (spelled g a,spelled g b) ?_ ?_
        · rw [← List.map_tail,List.zip_map]; exact List.mem_map.mpr ⟨(a,b),m,rfl⟩
        · have : g.spell a.2 ≠ g.spell b.2 := fun h => ne (fair.spells _ (small a ma).2 _ (small b mb).2 h)
          simp [spelled,e,this])
  exact ⟨all,_,is,rfl,by rw [sq]; unfold sorted; rw [dec],few,small,one,by unfold sorted; rw [dec]; exact same,fun x => List.mem_mergeSort⟩

/-- No name gets a second alternate or is imported by itself. -/
structure Plain (c : Choosing) : Prop where
  automatic : c.automatic = false
  guessed : ∀ n, c.guessed n = false

theorem ready_once (s : State) (p : Nat × Nat) (_ : s.ready p.1 p.2 = true) : (s.alias p.1 p.2).ready p.1 p.2 = false := by
  have : (s.alias p.1 p.2).aliased = PeQueue.mark s.aliased p.1 := (PeQueue.refers_same [p.2] _).2.1
  simp [State.ready,State.closed,this,PeQueue.mark]

theorem linked_once (l : List (Nat × Nat)) (s : State) (p : Nat × Nat) (_ : linked l s p = true) : linked l (s.alias p.1 p.2) p = false := by
  have : (s.alias p.1 p.2).aliased = PeQueue.mark s.aliased p.1 := (PeQueue.refers_same [p.2] _).2.1
  simp [linked,State.closed,this,PeQueue.mark]

theorem fell_passes (l : List (Nat × Nat)) : ∀ s : State, fell s l = State.passes (fun s p => s.ready p.1 p.2) s l := by
  induction l with
  | nil => intro s; rfl
  | cons p l ih => intro s; simp only [fell,State.passes,ih]

theorem links_passes (l ps : List (Nat × Nat)) : ∀ s : State, linksAny l s ps = State.passes (linked l) s ps := by
  induction ps with
  | nil => intro s; rfl
  | cons p ps ih => intro s; simp only [linksAny,State.passes,ih]

/-- **`.ready`**: the names whose fallback is there get it. -/
theorem ready_round (fair : Fair g M L libs P key) {s : State} {c d : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task}
    (sim : Sim g M L libs s c pool work) (filed : Filed P c.resolved) {asked : List Nat} (ok : c.step .ready = .ok (d,asked)) :
    Sim g M L libs (s.fallbacks (sorted key s)) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ Filed P d.resolved ∧
      ∃ more, d.resolved.files.toList = c.resolved.files.toList ++ more ∧ (∀ f ∈ more, Extra g f) ∧ (more = [] ↔ fell s (sorted key s) = false) ∧
        (more = [] → s.fallbacks (sorted key s) = s ∧ asked = []) := by
  obtain ⟨l,sort,ok⟩ := bind_ok.mp ok
  obtain ⟨all,pairs,_,rfl,sq,_,small,_⟩ := sorted_is fair sim sort
  obtain ⟨a,b,_,more,same,which,any_,none_⟩ := Sim.pass fair.placed fair.spells fair.stands (there := Choosing.offers) (pick := fun s p => s.ready p.1 p.2)
    (I := fun _ _ => True) pairs small (fun _ n p m => n.ready (small p m).1 (small p m).2) (fun {s _} _ p _ yes => by
      simp only [State.ready,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,Bool.or_eq_true] at yes
      obtain ⟨⟨⟨needed,closed⟩,nobody⟩,there⟩ := yes
      refine ⟨needed,closed,nobody,fun e => ?_⟩
      rw [e,closed,nobody] at there
      simp at there) (fun _ _ _ _ _ => trivial) trivial sim filed ok
  have pass : s.pass (fun s p => s.ready p.1 p.2) pairs = s.fallbacks (sorted key s) := by rw [← sq]; exact (pass_squeeze ready_once pairs s).symm
  have passes : State.passes (fun s p => s.ready p.1 p.2) s pairs = fell s (sorted key s) := by rw [fell_passes,← sq]; exact (passes_squeeze pairs s).symm
  rw [pass] at a none_
  rw [passes] at any_
  exact ⟨a,b,more,same,fun f m => by obtain ⟨p,_,e⟩ := which f m; exact ⟨p.1,p.2,e⟩,any_,none_⟩

/-- The two agree on which names are still open and have no member that could define them. -/
theorem open_same {s : State} {t : Table Claim} {by_ : Suppliers} (h : Named g s t by_) {a : Nat} (small : a < g.names) :
    (t.missing (g.spell a) && !by_.contains (g.spell a)) = (s.needed a && !s.closed a && (s.provider a).isNone) := by
  rw [PeQueue.missing_eq,h.has a small]
  cases k : s.closed a with
  | true => simp
  | false =>
    have : s.defined a = false := by simp only [State.closed,Bool.or_eq_false_iff] at k; exact k.1
    rw [h.asks a small k,h.contains small this]
    cases s.provider a <;> simp

theorem alias_aliased (s : State) (a b : Nat) : (s.alias a b).aliased = PeQueue.mark s.aliased a := (PeQueue.refers_same [b] _).2.1

/-- Names that took their fallbacks still lead somewhere after a round in which only such names get theirs. -/
theorem taken_pass {pick : State → Nat × Nat → Bool} {l : List (Nat × Nat)} (one : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q) (ps : List (Nat × Nat)) :
    ∀ {s : State}, (∀ p ∈ ps, p ∈ l) → (∀ t p, pick t p = true → (∀ id, t.aliased id = true → Leads (there t) (fallbackOf l) id) → Leads (there t) (fallbackOf l) p.2) →
      (∀ id, s.aliased id = true → Leads (there s) (fallbackOf l) id) → ∀ id, (s.pass pick ps).aliased id = true → Leads (there (s.pass pick ps)) (fallbackOf l) id := by
  induction ps with
  | nil => intro s _ _ h; exact h
  | cons p ps ih =>
    intro s sub leads h
    refine ih (s := if pick s p then s.alias p.1 p.2 else s) (fun q m => sub q (by simp [m])) leads ?_
    split
    · rename_i yes
      intro id on
      rw [alias_there]
      rw [alias_aliased] at on
      rcases PeQueue.mark_iff.mp on with rfl | on
      · exact .next ((fallback_iff one).mpr (sub p (by simp))) (leads s p yes h)
      · exact h id on
    · exact h

theorem pass_declared (pick : State → Nat × Nat → Bool) (ps : List (Nat × Nat)) (s : State) : (s.pass pick ps).declared = s.declared :=
  PeQueue.fold_same State.declared (fun s p => by split <;> [exact PeQueue.refer_declared ..; rfl]) ps s

/-- Names that took their fallbacks lead somewhere. -/
def Taken (key : Nat → List Nat) (s : State) : Prop := ∀ id, s.aliased id = true → Leads (there s) (fallbackOf (sorted key s)) id

/-- **`.chains`**: the names from which a chain leads to one that is there get their fallback. -/
theorem chains_round (fair : Fair g M L libs P key) {s : State} {c d : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task}
    (sim : Sim g M L libs s c pool work) (filed : Filed P c.resolved) (taken : Taken key s) {asked : List Nat} (ok : c.step .chains = .ok (d,asked)) :
    Sim g M L libs (chained (sorted key s) s (sorted key s)) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ Filed P d.resolved ∧
      Taken key (chained (sorted key s) s (sorted key s)) ∧
      ∃ more, d.resolved.files.toList = c.resolved.files.toList ++ more ∧ (∀ f ∈ more, Extra g f) ∧
        (more = [] ↔ linksAny (sorted key s) s (sorted key s) = false) ∧ (more = [] → chained (sorted key s) s (sorted key s) = s ∧ asked = []) := by
  obtain ⟨l,sort,ok⟩ := bind_ok.mp ok
  obtain ⟨all,pairs,is,rfl,sq,few,small,one,same_,mem⟩ := sorted_is fair sim sort
  have one' : ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q := fun p m q n => one p ((same_ p).mp m) q ((same_ q).mp n)
  have start : Chained g all (sorted key s) s c := ⟨is,few,one,same_,taken⟩
  obtain ⟨a,b,_,more,same,which,any_,none_⟩ := Sim.pass fair.placed fair.spells fair.stands (there := fun c => c.leads (c.alternates.length+1))
    (pick := linked (sorted key s)) (I := Chained g all (sorted key s)) pairs small (fun {t e} inv n p m => by
      rw [open_same n (small p m).1]
      unfold linked
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact inv.leads fair.spells n (small p m).2) (fun {t e} inv p m yes => by
      simp only [linked,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,decide_eq_true_eq] at yes
      obtain ⟨⟨⟨needed,closed⟩,nobody⟩,leads⟩ := yes
      refine ⟨needed,closed,nobody,fun e => ?_⟩
      -- It would be a cycle.
      have next := (fallback_iff one').mpr ((same_ p).mpr ((mem p).mp m))
      have no : there t p.1 = false := by
        simp only [State.closed,Bool.or_eq_false_iff] at closed
        simp [there,closed.1,nobody]
      rw [e] at next leads
      exact (Path.nil.snoc no next).cycle (by simp) leads) (fun {t e f} inv p m yes alts => by
      refine ⟨alts.trans inv.alternates,inv.few,inv.one,inv.same,fun id on => ?_⟩
      rw [alias_there]
      rw [alias_aliased] at on
      rcases PeQueue.mark_iff.mp on with rfl | on
      · simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at yes
        exact .next ((fallback_iff one').mpr ((same_ p).mpr ((mem p).mp m))) yes.2
      · exact inv.taken id on) start sim filed ok
  have pass : s.pass (linked (sorted key s)) pairs = chained (sorted key s) s (sorted key s) := by
    show _ = s.pass (linked (sorted key s)) (sorted key s)
    rw [← sq]; exact (pass_squeeze (linked_once _) pairs s).symm
  have passes : State.passes (linked (sorted key s)) s pairs = linksAny (sorted key s) s (sorted key s) := by
    rw [links_passes]; rw [← sq]; exact (passes_squeeze pairs s).symm
  rw [pass] at a none_
  rw [passes] at any_
  refine ⟨a,b,?_,more,same,fun f m => by obtain ⟨p,_,e⟩ := which f m; exact ⟨p.1,p.2,e⟩,any_,none_⟩
  have after := taken_pass (pick := linked (sorted key s)) one' (sorted key s) (fun _ m => m) (fun t p yes _ => by
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at yes; exact yes.2) taken
  unfold Taken
  rw [show sorted key (chained (sorted key s) s (sorted key s)) = sorted key s by unfold sorted; rw [chained_declared]]
  exact after

theorem ready_taken {s : State} (one : ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q) (taken : Taken key s) :
    Taken key (s.fallbacks (sorted key s)) := by
  have after := taken_pass (pick := fun s p => s.ready p.1 p.2) one (sorted key s) (fun _ m => m) (fun t p yes h => by
    simp only [State.ready,State.closed,Bool.and_eq_true,Bool.or_eq_true] at yes
    rcases yes.2 with (d | a) | o
    · exact .here (by simp [there,d])
    · exact h _ a
    · exact .here (by simp [there,o])) taken
  unfold Taken
  rw [show sorted key (s.fallbacks (sorted key s)) = sorted key s by
    have e : (s.fallbacks (sorted key s)).declared = s.declared := pass_declared (fun s p => s.ready p.1 p.2) _ s
    unfold sorted at e ⊢; rw [e]]
  exact after

/-- Asking for the optional names that a library has does nothing for the others. -/
theorem wishes_same {q : Nat → Bool} (ids : List Nat) : ∀ {s : State}, (∀ id ∈ ids, s.defined id = false → q id = (s.provider id).isSome) →
    (ids.filter q).foldl State.refer s = ids.foldl wish s := by
  induction ids with
  | nil => intros; rfl
  | cons id ids ih =>
    intro s same_
    have go : ∀ t : State, t.defined = s.defined → t.provider = s.provider → (ids.filter q).foldl State.refer t = ids.foldl wish t := fun t d p =>
      ih fun i m no => by rw [p]; exact same_ i (by simp [m]) (by rw [← d]; exact no)
    obtain ⟨d,_,p,_⟩ := PeQueue.refers_same [id] s
    simp only [List.foldl_cons,List.foldl_nil] at d p
    rw [List.filter_cons,List.foldl_cons,show wish s id = if !s.defined id && (s.provider id).isSome then s.refer id else s from rfl]
    cases k : s.defined id with
    | true =>
      have idle : s.refer id = s := by unfold State.refer; rw [k]; rfl
      split
      · rw [List.foldl_cons,idle]; exact go s rfl rfl
      · exact go s rfl rfl
    | false =>
      rw [same_ id (by simp) k]
      cases s.provider id with
      | none => simpa using go s rfl rfl
      | some m => simpa using go _ d p

/-- **`.offered`**: the optional names that a library has are asked for. -/
theorem offered_round (fair : Fair g M L libs P key) {s : State} {c d : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task}
    (sim : Sim g M L libs s c pool work) (filed : Filed P c.resolved) {optional : List Nat} (small : ∀ id ∈ optional, id < g.names) {asked : List Nat}
    (ok : c.step (.offered (optional.map g.spell)) = .ok (d,asked)) :
    Sim g M L libs (optional.foldl wish s) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ Filed P d.resolved ∧ d.resolved.files = c.resolved.files := by
  replace ok : c.ask ((optional.map g.spell).filter c.suppliers.contains) = .ok (d,asked) := ok
  rw [List.filter_map] at ok
  obtain ⟨a,b,files,_⟩ := sim.asks fair.placed fair.spells filed (fun id m => small id (List.mem_filter.mp m).1) ok
  rw [wishes_same (q := c.suppliers.contains ∘ g.spell) optional fun id m no => sim.named.contains (small id m) no] at a
  exact ⟨a,b,files⟩

/-- The queue only has members, for names that have no definition yet. -/
def Fresh (s : State) : Prop := ∀ j ∈ s.queue, ∃ m id, j = .member m id ∧ s.defined id = false

theorem Fresh.refer {s : State} (h : Fresh s) (id : Nat) : Fresh (s.refer id) := by
  unfold State.refer
  split
  · exact h
  rename_i no
  dsimp only
  split
  · exact h
  · split
    · rename_i m _
      intro j mem
      rcases List.mem_append.mp mem with mem | mem
      · exact h j mem
      · exact ⟨m,id,List.mem_singleton.mp mem,by show s.defined id = false; simpa using no⟩
    · exact h

theorem fold_fresh {α : Type} {f : State → α → State} (one : ∀ {s}, Fresh s → ∀ a, Fresh (f s a)) (l : List α) {s : State} (h : Fresh s) : Fresh (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (one h a)

theorem Fresh.alias {s : State} (h : Fresh s) (a b : Nat) : Fresh (s.alias a b) := 
  Fresh.refer (s := {s with aliased := PeQueue.mark s.aliased a, settled := PeQueue.mark s.settled a}) h b

theorem Fresh.wish {s : State} (h : Fresh s) (id : Nat) : Fresh (wish s id) := by
  unfold PeQueueRust.wish; split
  · exact h.refer id
  · exact h

/-- Then the Lean linker has nothing to do only if the queue is empty: a member that was taken before has defined the name. -/
theorem Fresh.empty {s : State} (h : Fresh s) {W : PeQueue.Member → Prop} (asked : Asked g.w W (fun _ => False) s) {c : Choosing} {pool : Pool PeLink.Task}
    (sim : Sim g M L libs s c pool []) : s.queue = [] := by
  have work := sim.pooled.work
  cases q : s.queue with
  | nil => rfl
  | cons j js =>
    obtain ⟨m,id,rfl,no⟩ := h j (by simp [q])
    rw [q] at work
    cases work with
    | again old _ =>
      obtain ⟨known,plain⟩ := asked.known id m (asked.reasons m id (by simp [q]))
      have := asked.read m old plain (fun h => h) id known
      rw [no] at this; cases this

theorem load_plain {c d : Choosing} {x : Input} {asked : List Nat} (plain : Plain c) (ok : c.load x = .ok (d,asked)) : Plain d := by
  obtain ⟨r,_,ok⟩ := bind_ok.mp ok
  cases x <;> cases ok <;> exact ⟨plain.automatic,plain.guessed⟩

theorem substitute_plain {names_ : List (String × String)} {c d : Choosing} {asked : List Nat} (plain : Plain c) (ok : c.substitute names_ = .ok (d,asked)) : Plain d := by
  induction names_ generalizing c asked with
  | nil => cases ok; exact plain
  | cons a l ih =>
    unfold Choosing.substitute at ok
    split at ok
    · obtain ⟨⟨e,_⟩,one,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,two,ok⟩ := bind_ok.mp ok
      cases ok
      exact ih (load_plain plain one) two
    · exact ih plain ok

theorem substituteReady_plain {there_ : Choosing → String → Bool} {names_ : List (String × String)} {c d : Choosing} {asked : List Nat} (plain : Plain c)
    (ok : c.substituteReady there_ names_ = .ok (d,asked)) : Plain d := by
  induction names_ generalizing c asked with
  | nil => cases ok; exact plain
  | cons a l ih =>
    unfold Choosing.substituteReady at ok
    split at ok
    · obtain ⟨⟨e,_⟩,one,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,two,ok⟩ := bind_ok.mp ok
      cases ok
      exact ih (load_plain plain one) two
    · exact ih plain ok

theorem supply_plain {file : String → ObjectFile} {names_ : List String} {c d : Choosing} {asked : List Nat} (plain : Plain c)
    (ok : c.supply file names_ = .ok (d,asked)) : Plain d := by
  induction names_ generalizing c asked with
  | nil => cases ok; exact plain
  | cons a l ih =>
    obtain ⟨⟨e,_⟩,one,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨f,_⟩,two,ok⟩ := bind_ok.mp ok
    cases ok
    exact ih (load_plain plain one) two

theorem step_plain (c : Choosing) (t : PeLink.Task) (d : Choosing) (asked : List Nat) (plain : Plain c) (ok : c.step t = .ok (d,asked)) : Plain d := by
  cases t with
  | load x => exact load_plain plain ok
  | offer => cases ok; exact ⟨plain.automatic,plain.guessed⟩
  | libraries => cases ok; exact ⟨plain.automatic,plain.guessed⟩
  | ask | offered =>
    obtain ⟨r,_,ok⟩ := bind_ok.mp ok
    cases ok; exact ⟨plain.automatic,plain.guessed⟩
  | ready | chains =>
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    exact substituteReady_plain plain ok
  | guesses => exact substitute_plain plain ok
  | automatic => 
    exact supply_plain (c := {c with resolved := {c.resolved with automatic := c.resolved.automatic.insertMany ((List.range c.importable.length).map (c.resolved.files.size+·))}})
      ⟨plain.automatic,plain.guessed⟩ ok
  | own =>
    simp only [Choosing.step] at ok
    split at ok
    · obtain ⟨r,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨plain.automatic,plain.guessed⟩
    · cases ok; exact plain
  | locals => exact supply_plain plain ok

theorem runs_plain {c : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task} {r : Choosing × Pool PeLink.Task} (ran : Runs c pool work r) (plain : Plain c) :
    Plain r.1 := Walk.run_keep (P := Plain) (s := c) (t := r.1) (pool := pool) (rest := r.2) ran step_plain plain

/-- Neither guesses nor imports of its own. -/
theorem quiet_plain {c : Choosing} (plain : Plain c) {pool : Pool PeLink.Task} {r : Choosing × Pool PeLink.Task} (ran : Runs c pool [.guesses,.automatic] r) :
    r = (c,pool) := by
  obtain ⟨d,asked,one,ran⟩ := ran.step
  have none_ : c.guesses = [] := by
    unfold Choosing.guesses
    rw [show c.guessed = fun _ => false from funext plain.guessed]; simp
  replace one : c.substitute c.guesses = .ok (d,asked) := one
  rw [none_] at one
  cases one
  obtain ⟨d,asked,two,ran⟩ := ran.step
  have none_ : c.importable = [] := by unfold Choosing.importable; rw [plain.automatic]; rfl
  simp only [Choosing.step,none_] at two
  cases two
  cases Runs.done ran
  rfl

/-- What stays true between the rounds. -/
structure Between (g : Setting) (M : PeQueue.Member → Prop) (L : Nat → Prop) (libs : Std.HashMap String Nat) (P : ObjectFile → Prop) (key : Nat → List Nat)
    (W : PeQueue.Member → Prop) (s : State) (c : Choosing) (pool : Pool PeLink.Task) (work : List PeLink.Task) : Prop where
  sim : Sim g M L libs s c pool work
  filed : Filed P c.resolved
  plain : Plain c
  asked : Asked g.w W (fun _ => False) s
  taken : Taken key s

/-- The Lean linker ends with a state that is like the last one of the model, and has loaded the same files, with files for alternate names among them. -/
def Ends (g : Setting) (M : PeQueue.Member → Prop) (L : Nat → Prop) (libs : Std.HashMap String Nat) (P : ObjectFile → Prop) (s r : State) (c : Choosing)
    (res : Resolved) : Prop :=
  ∃ e pool f, Sim g M L libs r e pool [] ∧ Filed P e.resolved ∧ Runs e pool [.own,.locals] f ∧ res = f.1.resolved ∧
    ∃ jobs more, r.loaded = s.loaded ++ jobs ∧ e.resolved.files.toList = c.resolved.files.toList ++ more ∧ Woven (Extra g) more (g.loads jobs)

theorem Ends.after {s t r : State} {c d : Choosing} {res : Resolved} (h : Ends g M L libs P t r d res) {jobs : List Job} {more : List Loaded}
    (loaded : t.loaded = s.loaded ++ jobs) (files : d.resolved.files.toList = c.resolved.files.toList ++ more) (woven : Woven (Extra g) more (g.loads jobs)) :
    Ends g M L libs P s r c res := by
  obtain ⟨e,pool,f,a,b,ran,is,jobs',more',loaded',files',woven'⟩ := h
  refine ⟨e,pool,f,a,b,ran,is,jobs ++ jobs',more ++ more',by rw [loaded',loaded,List.append_assoc],by rw [files',files,List.append_assoc],?_⟩
  rw [show g.loads (jobs ++ jobs') = g.loads jobs ++ g.loads jobs' from List.filterMap_append]
  exact woven.append woven'

/-- A state that knows more names and alternates. -/
structure Grows (s t : State) : Prop where
  there : ∀ id, there s id = true → there t id = true
  declared : ∀ x ∈ s.declared, x ∈ t.declared

theorem Grows.refl (s : State) : Grows s s := ⟨fun _ h => h,fun _ h => h⟩
theorem Grows.trans {s t u : State} (h : Grows s t) (k : Grows t u) : Grows s u := ⟨fun id a => k.there id (h.there id a),fun x a => k.declared x (h.declared x a)⟩

theorem fold_grows {α : Type} {f : State → α → State} (one : ∀ s a, Grows s (f s a)) (l : List α) : ∀ s : State, Grows s (l.foldl f s) := by
  induction l with
  | nil => exact .refl
  | cons a l ih => exact fun s => (one s a).trans (ih _)

theorem same_grows {s t : State} (a : t.defined = s.defined) (b : t.provider = s.provider) (c : t.declared = s.declared) : Grows s t :=
  ⟨fun id h => by unfold PeQueueRust.there at h ⊢; rw [a,b]; exact h,fun x h => by rw [c]; exact h⟩

theorem refer_grows (s : State) (id : Nat) : Grows s (s.refer id) := by
  have := PeQueue.refers_same [id] s
  simp only [List.foldl_cons,List.foldl_nil] at this
  exact same_grows this.1 this.2.2.1 (PeQueue.refer_declared ..)

theorem take_grows (s : State) (r : PeQueue.Reads) : Grows s (s.take r) := by
  unfold State.take
  refine .trans (fold_grows (f := State.define) (fun s id => ⟨fun i h => ?_,fun _ h => h⟩) _ s) <| .trans (fold_grows refer_grows _ _) <|
    .trans (fold_grows (f := State.ask) (fun s l => ?_) _ _) <| .trans (fold_grows (f := State.ban) (fun s l => same_grows rfl rfl rfl) _ _) <|
      fold_grows (f := State.declare) (fun s p => ?_) _ _
  · unfold PeQueueRust.there at h ⊢
    simp only [State.define,PeQueue.mark,Bool.or_eq_true] at h ⊢
    exact h.imp .inr fun x => x
  · unfold State.ask; split
    · exact .refl s
    · exact same_grows rfl rfl rfl
  · unfold State.declare; split
    · exact .refl s
    · exact ⟨fun _ h => h,fun x h => by simp [h]⟩

theorem offer_grows (s : State) (x : Nat × PeQueue.Member) : Grows s (s.offer x) := by
  refine ⟨fun id h => ?_,fun y h => ?_⟩
  · unfold PeQueueRust.there at h ⊢
    rw [PeQueue.State.offer_eq]
    dsimp only
    split
    · rename_i c; simp
    · exact h
  · rw [PeQueue.State.offer_eq]; exact h

theorem step_grows (w : PeQueue.World) (s : State) (j : Job) : Grows s (s.step w j) := by
  cases j with
  | file i => exact (same_grows (s := s) (t := {s with loaded := s.loaded ++ [.file i]}) rfl rfl rfl).trans (take_grows _ _)
  | library l => exact fold_grows offer_grows _ _
  | member m a =>
    unfold State.step
    dsimp only
    split
    · exact .refl s
    · exact (same_grows (s := s) (t := {s with pulled := PeQueue.mark s.pulled m, loaded := s.loaded ++ [.member m a]}) rfl rfl rfl).trans (take_grows _ _)

theorem drains_grows {w : PeQueue.World} {s t : State} (run : State.Drains w s t) : Grows s t := by
  induction run with
  | done => exact .refl _
  | @next s _ _ js _ _ ih => exact ((same_grows (s := s) (t := {s with queue := js}) rfl rfl rfl).trans (step_grows w _ _)).trans ih

theorem drains_empty {w : PeQueue.World} {s t : State} (run : State.Drains w s t) : t.queue = [] := by
  induction run with
  | done empty => exact empty
  | next _ _ ih => exact ih

theorem mem_sorted {s : State} {x : Nat × Nat} : x ∈ sorted key s ↔ x ∈ s.declared := by unfold sorted; exact List.mem_mergeSort

/-- Each name has one alternate. -/
theorem sorted_one {s : State} {c : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task} (sim : Sim g M L libs s c pool work) :
    ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q := by
  obtain ⟨all,_,dec,_⟩ := sim.alts
  have nodup := (declares_names all {} (by simp)).1
  intro p mp q mq e
  rw [mem_sorted,dec] at mp mq
  exact List.inj_on_of_nodup_map nodup mp mq e

theorem Taken.grows {s t : State} (h : Taken key s) (grows : Grows s t) (one : ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q)
    (one' : ∀ p ∈ sorted key t, ∀ q ∈ sorted key t, p.1 = q.1 → p = q) (aliased : t.aliased = s.aliased) : Taken key t := by
  intro id on
  rw [aliased] at on
  have lead := h id on
  clear on
  induction lead with
  | here yes => exact .here (grows.there _ yes)
  | next is _ ih => exact .next ((fallback_iff one').mpr (mem_sorted.mpr (grows.declared _ (mem_sorted.mp ((fallback_iff one).mp is))))) ih

/-- A run of the queue keeps what holds between the rounds. -/
theorem Between.run (fair : Fair g M L libs P key) {W : PeQueue.Member → Prop} (true_ : g.w.True W) {s t : State} {c : Choosing} {pool : Pool PeLink.Task}
    {work : List PeLink.Task} {r : Choosing × Pool PeLink.Task} (h : Between g M L libs P key W s c pool work) (run : State.Drains g.w s t)
    (ran : Runs c pool work r) : Between g M L libs P key W t r.1 r.2 [] ∧ ∃ jobs, t.loaded = s.loaded ++ jobs ∧
      r.1.resolved.files.toList = c.resolved.files.toList ++ g.loads jobs := by
  obtain ⟨sim,filed,more⟩ := runs_same fair.placed fair.spells fair.files fair.members fair.index fair.inputs fair.agree run h.sim h.filed ran
  exact ⟨⟨sim,filed,runs_plain ran h.plain,Asked.drains true_ run h.asked,
    h.taken.grows (drains_grows run) (sorted_one h.sim) (sorted_one sim) (drains_aliased run)⟩,more⟩

theorem wish_loaded (optional : List Nat) (s : State) : (optional.foldl wish s).loaded = s.loaded :=
  PeQueue.fold_same State.loaded (fun s a => by
    unfold wish; split
    · unfold State.refer; split
      · rfl
      · dsimp only; split
        · rfl
        · split <;> rfl
    · rfl) optional s

theorem pass_loaded (pick : State → Nat × Nat → Bool) (ps : List (Nat × Nat)) (s : State) : (s.pass pick ps).loaded = s.loaded :=
  PeQueue.fold_same State.loaded (fun s p => by
    split
    · unfold State.alias State.refer; split
      · rfl
      · dsimp only; split
        · rfl
        · split <;> rfl
    · rfl) ps s

theorem wishes_asked {w : PeQueue.World} {W : PeQueue.Member → Prop} (l : List Nat) {s : State} (h : Asked w W (fun _ => False) s) :
    Asked w W (fun _ => False) (l.foldl wish s) :=
  PeQueue.fold_asked (f := wish) (fun h a => by unfold wish; split <;> [exact h.refer a; exact h]) l h

theorem pass_asked {w : PeQueue.World} {W : PeQueue.Member → Prop} (pick : State → Nat × Nat → Bool) (l : List (Nat × Nat)) {s : State}
    (h : Asked w W (fun _ => False) s) : Asked w W (fun _ => False) (s.pass pick l) :=
  PeQueue.fold_asked (f := fun s p => if pick s p then s.alias p.1 p.2 else s) (fun h p => by split <;> [exact h.alias p.1 p.2; exact h]) l h

theorem Taken.wishes {s : State} (h : Taken key s) (one : ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q) (optional : List Nat) :
    Taken key (optional.foldl wish s) := by
  have declared : (optional.foldl wish s).declared = s.declared :=
    PeQueue.fold_same State.declared (fun s a => by unfold wish; split <;> [exact PeQueue.refer_declared ..; rfl]) optional s
  have same_ : sorted key (optional.foldl wish s) = sorted key s := by unfold sorted; rw [declared]
  exact h.grows (fold_grows (fun s a => by unfold wish; split <;> [exact refer_grows ..; exact .refl s]) optional s) one (by rw [same_]; exact one)
    (PeQueue.fold_same State.aliased wish_aliased optional s)

/-- **The rounds over the chains.** -/
theorem follow_same (fair : Fair g M L libs P key) {W : PeQueue.Member → Prop} (true_ : g.w.True W) {optional : List Nat} (small : ∀ id ∈ optional, id < g.names)
    {fuel : Nat} : ∀ {s r : State} {c : Choosing} {pool : Pool PeLink.Task} {res : Resolved}, Between g M L libs P key W s c pool [] →
      Follow g.w key optional s r → c.settle (optional.map g.spell) fuel true pool [] = .ok res → Ends g M L libs P s r c res := by
  induction fuel with
  | zero => intro s r c pool res _ _ ok; cases ok
  | succ fuel ih =>
    intro s r c pool res h follow ok
    unfold Choosing.settle at ok
    obtain ⟨⟨d,asked⟩,round,ok⟩ := bind_ok.mp ok
    obtain ⟨sim,filed,taken,more,files,extra,any_,none_⟩ := chains_round fair h.sim h.filed h.taken round
    have plain := step_plain _ _ _ _ h.plain round
    have sizes : (d.resolved.files.size != c.resolved.files.size) = !more.isEmpty := by
      have := congrArg List.length files
      simp only [Array.length_toList,List.length_append] at this
      cases more with
      | nil => simp at this; simp [this]
      | cons => simp at this; simp [this]
    dsimp only at ok
    rw [sizes] at ok
    cases more with
    | nil =>
      obtain ⟨still,rfl⟩ := none_ rfl
      have ended := any_.mp rfl
      cases follow with
      | more some_ => rw [ended] at some_; cases some_
      | last _ =>
        rw [still] at sim ⊢
        obtain ⟨f,ran,ok⟩ := bind_ok.mp ok
        cases ok
        exact ⟨d,pool,f,by simpa [Pool.take] using sim,filed,ran,rfl,[],[],by simp,files,.nil⟩
    | cons e more =>
      have some_ : linksAny (sorted key s) s (sorted key s) = true := by
        cases x : linksAny (sorted key s) s (sorted key s) with
        | true => rfl
        | false => cases any_.mpr x
      cases follow with
      | last none__ => rw [some_] at none__; cases none__
      | @more _ t _ _ run rest =>
        replace ok := otherwise (by simp) ok
        obtain ⟨⟨d2,asked2⟩,offered,ok⟩ := bind_ok.mp ok
        obtain ⟨sim2,filed2,files2⟩ := offered_round fair sim filed small offered
        have plain2 := step_plain _ _ _ _ plain offered
        dsimp only at ok
        rw [ite_eq_left (by simp)] at ok
        obtain ⟨⟨d3,pool3⟩,ran,ok⟩ := bind_ok.mp ok
        have before : Between g M L libs P key W (optional.foldl wish (chained (sorted key s) s (sorted key s))) d2 (pool.take (asked ++ asked2)).1
            ([] ++ (pool.take (asked ++ asked2)).2) :=
          ⟨by rw [PeQueue.take_append,← List.append_assoc]; exact sim2,filed2,plain2,wishes_asked _ (pass_asked _ _ h.asked),taken.wishes (sorted_one sim) _⟩
        obtain ⟨after,jobs,loaded,files3⟩ := before.run fair true_ run ran
        have quiet : d3.guesses.isEmpty = true := by
          unfold Choosing.guesses
          rw [show d3.guessed = fun _ => false from funext after.plain.guessed]; simp
        rw [after.plain.automatic,quiet] at ok
        refine (ih after rest ok).after (jobs := jobs) (more := e :: more ++ g.loads jobs) ?_ ?_ ?_
        · rw [loaded,wish_loaded]; exact congrArg (· ++ jobs) (pass_loaded _ _ s)
        · rw [files3,files2,files,List.append_assoc]
        · exact (Woven.extras extra).append (.all _)

theorem turn_fresh {s : State} (h : Fresh s) (l : List (Nat × Nat)) (optional : List Nat) : Fresh (turn s [] l optional) := by
  unfold turn
  exact fold_fresh (fun h a => h.wish a) _ (fold_fresh (f := fun s (p : Nat × Nat) => if s.ready p.1 p.2 then s.alias p.1 p.2 else s) (fun h p => by
    split <;> [exact h.alias p.1 p.2; exact h]) l h)

/-- **All rounds.** Bald's walk and the Lean linker's selection go through the same ones, and load the same files in the same order. -/
theorem rounds_same (fair : Fair g M L libs P key) {W : PeQueue.Member → Prop} (true_ : g.w.True W) {optional : List Nat} (small : ∀ id ∈ optional, id < g.names)
    {fuel : Nat} : ∀ {s v r : State} {c : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task} {res : Resolved}, Between g M L libs P key W s c pool work →
      Fresh s → Settles g.w key optional s v → Follow g.w key optional v r → c.settle (optional.map g.spell) fuel false pool work = .ok res →
        Ends g M L libs P s r c res := by
  induction fuel with
  | zero => intro s v r c pool work res _ _ _ _ ok; cases ok
  | succ fuel ih =>
    intro s v r c pool work res h fresh settles follow ok
    unfold Choosing.settle at ok
    obtain ⟨⟨d,asked⟩,round,ok⟩ := bind_ok.mp ok
    obtain ⟨sim,filed,more,files,extra,any_,none_⟩ := ready_round fair h.sim h.filed round
    have plain := step_plain _ _ _ _ h.plain round
    have taken := ready_taken (sorted_one h.sim) h.taken
    have sizes : (d.resolved.files.size != c.resolved.files.size) = !more.isEmpty := by
      have := congrArg List.length files
      simp only [Array.length_toList,List.length_append] at this
      cases more with
      | nil => simp at this; simp [this]
      | cons => simp at this; simp [this]
    dsimp only at ok
    rw [sizes] at ok
    replace ok := otherwise (by simp) ok
    obtain ⟨⟨d2,asked2⟩,offered,ok⟩ := bind_ok.mp ok
    obtain ⟨sim2,filed2,files2⟩ := offered_round fair sim filed small offered
    have plain2 := step_plain _ _ _ _ plain offered
    dsimp only at ok
    have before : Between g M L libs P key W (turn s [] (sorted key s) optional) d2 (pool.take (asked ++ asked2)).1 (work ++ (pool.take (asked ++ asked2)).2) :=
      ⟨by rw [PeQueue.take_append,← List.append_assoc]; exact sim2,filed2,plain2,wishes_asked _ (pass_asked (fun s p => s.ready p.1 p.2) _ h.asked),
        taken.wishes (sorted_one sim) _⟩
    have turned : (turn s [] (sorted key s) optional).loaded = s.loaded := by
      unfold turn; rw [wish_loaded]; exact pass_loaded (fun s p => s.ready p.1 p.2) _ s
    have fresh := turn_fresh fresh (sorted key s) optional
    generalize (pool.take (asked ++ asked2)).1 = pool2 at before ok
    generalize work ++ (pool.take (asked ++ asked2)).2 = todo at before ok
    split at ok
    · rename_i busy
      cases settles with
      | last none__ empty =>
        exfalso
        cases any_.mpr none__
        have work_ := before.sim.pooled.work
        rw [empty] at work_
        cases work_
        simp at busy
      | @more _ t _ _ run rest =>
        obtain ⟨⟨d3,pool3⟩,ran,ok⟩ := bind_ok.mp ok
        obtain ⟨after,jobs,loaded,files3⟩ := before.run fair true_ run ran
        refine (ih after (fun j m => by rw [drains_empty run] at m; cases m) rest follow ok).after (jobs := jobs) (more := more ++ g.loads jobs) ?_ ?_ ?_
        · rw [loaded,turned]
        · rw [files3,files2,files,List.append_assoc]
        · exact (Woven.extras extra).append (.all _)
    · rename_i idle
      have go := ok
      clear ok
      simp only [Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,not_or,not_not] at idle
      obtain ⟨rfl,rfl⟩ := idle
      have empty := fresh.empty before.asked before.sim
      cases settles with
      | more some_ => exact absurd some_ (by rw [any_.mp rfl,empty]; simp)
      | last _ _ =>
        obtain ⟨⟨e,pool3⟩,ran,go⟩ := bind_ok.mp go
        cases quiet_plain plain2 ran
        refine (follow_same fair true_ small before follow (by simpa using go)).after (jobs := []) (more := []) (by rw [turned]; simp) (by rw [files2,files]) .nil
#print axioms rounds_same

theorem asks_plain {l : List Nat} {s : State} (h : Taken key s) (one : ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q) : Taken key (l.foldl State.ask s) := by
  have declared : (l.foldl State.ask s).declared = s.declared := PeQueue.fold_same State.declared (fun s a => by unfold State.ask; split <;> rfl) l s
  have same_ : sorted key (l.foldl State.ask s) = sorted key s := by unfold sorted; rw [declared]
  exact h.grows (fold_grows (fun s a => by unfold State.ask; split <;> [exact .refl s; exact same_grows rfl rfl rfl]) l s) one (by rw [same_]; exact one)
    (PeQueue.asks_same l s).2.1

theorem refers_taken {l : List Nat} {s : State} (h : Taken key s) (one : ∀ p ∈ sorted key s, ∀ q ∈ sorted key s, p.1 = q.1 → p = q) : Taken key (l.foldl State.refer s) := by
  have declared : (l.foldl State.refer s).declared = s.declared := PeQueue.fold_same State.declared (f := State.refer) PeQueue.refer_declared l s
  have same_ : sorted key (l.foldl State.refer s) = sorted key s := by unfold sorted; rw [declared]
  exact h.grows (fold_grows refer_grows l s) one (by rw [same_]; exact one) (PeQueue.refers_same l s).2.1

/-- What `Resolved.run` does once the command line is read: `work` are the files and libraries that it names. -/
def selects (q : Request) (c : Choosing) (pool : Pool PeLink.Task) (work : List PeLink.Task) : CoreLink.Result Resolved := do
  let (c,pool) ← Choosing.walk.run c pool work
  let (c,pool) ← Choosing.walk.run c pool [.libraries q.defaults]
  let (c,asked) ← c.step (.ask q.entry)
  let (pool,work) := pool.take asked
  c.settle q.offered 1024 false pool work

/-- **The Lean linker loads what Bald's walk loads.** From a state in which both know the same, the Lean linker's selection loads the files of the
model's walk, which are those that Bald loads (`walk_ok`), in the same order. Its own files for alternate names are among them. -/
theorem selects_same (fair : Fair g M L libs P key) {W : PeQueue.Member → Prop} (true_ : g.w.True W) {q : Request} {x : Rest}
    (entry : q.entry = x.late.map g.spell) (offered : q.offered = x.optional.map g.spell) (defaults : q.defaults.filterMap (libs[·]?) = x.deferred.map g.shelf)
    (late : ∀ id ∈ x.late, id < g.names) (optional : ∀ id ∈ x.optional, id < g.names) (deferred : ∀ l ∈ x.deferred, L l)
    {s r : State} (walks : Walks g.w key x s r) {c : Choosing} {pool : Pool PeLink.Task} {work : List PeLink.Task} {res : Resolved}
    (h : Between g M L libs P key W s c pool work) (ok : selects q c pool work = .ok res) : Ends g M L libs P s r c res := by
  obtain ⟨files,libraries,rounds,chains⟩ := walks
  unfold selects at ok
  obtain ⟨⟨c1,pool1⟩,ran1,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨c2,pool2⟩,ran2,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨c3,asked⟩,asks,ok⟩ := bind_ok.mp ok
  obtain ⟨one,jobs1,loaded1,files1⟩ := h.run fair true_ files ran1
  obtain ⟨d,asked2,shelf,ran2⟩ := Runs.step ran2
  obtain ⟨sim,same_files,table,_⟩ := one.sim.shelves fair.placed deferred defaults shelf
  have filed : Filed P d.resolved := by
    refine ⟨by rw [table,same_files]; exact one.filed.size,by rw [table,same_files]; exact one.filed.led,by rw [table,same_files]; exact one.filed.has,
      by rw [same_files]; exact one.filed.among⟩
  have two : Between g M L libs P key W (x.deferred.foldl State.ask _) d (pool1.take asked2).1 ([] ++ (pool1.take asked2).2) :=
    ⟨sim,filed,step_plain _ _ _ _ one.plain shelf,asks_asked _ one.asked,asks_plain one.taken (sorted_one one.sim)⟩
  obtain ⟨three,jobs2,loaded2,files2⟩ := two.run fair true_ libraries ran2
  replace asks : c2.ask (x.late.map g.spell) = .ok (c3,asked) := entry ▸ asks
  obtain ⟨sim,filed,files3,_⟩ := three.sim.asks fair.placed fair.spells three.filed late asks
  have four : Between g M L libs P key W (x.late.foldl State.refer _) c3 (pool2.take asked).1 ([] ++ (pool2.take asked).2) :=
    ⟨sim,filed,step_plain _ (.ask (x.late.map g.spell)) _ _ three.plain asks,PeQueue.fold_asked (f := State.refer) (fun h a => h.refer a) _ three.asked,
      refers_taken three.taken (sorted_one three.sim)⟩
  have fresh : Fresh (x.late.foldl State.refer _) := fold_fresh (f := State.refer) (fun h a => h.refer a) x.late (s := _)
    (fun j m => by rw [drains_empty libraries] at m; cases m)
  dsimp only at ok
  rw [offered] at ok
  refine (rounds_same fair true_ optional four fresh rounds chains ok).after (jobs := jobs1 ++ jobs2) (more := g.loads jobs1 ++ g.loads jobs2) ?_ ?_ ?_
  · rw [PeQueue.fold_same State.loaded (f := State.refer) (fun s a => by
      unfold State.refer; split
      · rfl
      · dsimp only; split
        · rfl
        · split <;> rfl),loaded2,PeQueue.fold_same State.loaded (f := State.ask) (fun s a => by unfold State.ask; split <;> rfl),loaded1,List.append_assoc]
  · rw [files3,files2,same_files,files1,List.append_assoc]
  · rw [show g.loads (jobs1 ++ jobs2) = g.loads jobs1 ++ g.loads jobs2 from List.filterMap_append]; exact .all _
#print axioms selects_same

end PeQueueJoin
