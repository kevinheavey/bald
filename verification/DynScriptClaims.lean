import IndexedList
import DynScriptImage

namespace Relr.Dynamic.Script

def distribution : List Action → List Merge.Input → List Merge.Input
  | [],_ => []
  | a::as,xs => takeInputs a xs ++ distribution as (skipInputs a xs)

theorem conservation (as : List Action) (xs : List Merge.Input) :
    (distribution as xs ++ leftover as xs).Perm xs := by
  induction as generalizing xs with
  | nil => simp [distribution,leftover]
  | cons a as ih =>
    rw [distribution,leftover,List.append_assoc]
    exact ((ih (skipInputs a xs)).append_left (takeInputs a xs)).trans
      (((sorted_perm a _).append_right _).trans (List.filter_append_perm (fun x => accepts x a) xs))

theorem unselected (as : List Action) (xs : List Merge.Input) (x : Merge.Input) :
    x ∈ leftover as xs ↔ x ∈ xs ∧ ∀ a ∈ as, accepts x a = false := by
  induction as generalizing xs with
  | nil => simp [leftover]
  | cons a as ih =>
    rw [leftover,ih]
    simp [skipInputs,and_assoc]

theorem first_match (as : List Action) (a : Action) (xs : List Merge.Input) (x : Merge.Input) :
    x ∈ takeInputs a (leftover as xs) ↔
      x ∈ xs ∧ (∀ b ∈ as, accepts x b = false) ∧ accepts x a = true := by
  rw [takeInputs,(sorted_perm ..).mem_iff,List.mem_filter,unselected,and_assoc]

theorem sequence (as bs : List Action) (xs : List Merge.Input) :
    leftover (as ++ bs) xs = leftover bs (leftover as xs) := by
  induction as generalizing xs with
  | nil => rfl
  | cons a as ih => rw [List.cons_append,leftover,leftover,ih]

theorem consume_left {objs : List ByteArray} {w w' : Work} {xs : List Merge.Input}
    (ok : xs.foldlM (consume objs) w = some w') : w'.left = w.left := by
  induction xs generalizing w with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u,h,ok⟩ := bind_ok.mp ok
    rw [ih ok]
    unfold consume at h
    dsimp only at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h
    rfl

theorem action_left {objs : List ByteArray} {w w' : Work} {a : Action}
    (ok : act objs w a = some w') : w'.left = skipInputs a w.left := by
  cases a with
  | assign n t =>
    rw [act] at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | bytes _ t | fill t =>
    rw [act] at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | check t =>
    rw [act] at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | select sel =>
    rw [act] at ok
    exact consume_left ok

theorem body_left {objs : List ByteArray} {w w' : Work} {as : List Action}
    (ok : as.foldlM (act objs) w = some w') : w'.left = leftover as w.left := by
  induction as generalizing w with
  | nil => cases ok; rfl
  | cons a as ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,h,ok⟩ := bind_ok.mp ok
    rw [ih ok,action_left h,leftover]

theorem allocated_inputs {objs : List ByteArray} {s t : State} {cs : List Command}
    (ok : walk objs s cs = some t) : t.left = leftover (selectors cs) s.left := by
  induction cs generalizing s with
  | nil => cases ok; rfl
  | cons c cs ih =>
    rw [walk] at ok
    obtain ⟨_,h,ok⟩ := bind_ok.mp ok
    rw [ih ok]
    unfold execute at h
    split at h
    · rename_i _ he
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
      simp [selectors,he]
    · rename_i he
      split at h
      · cases h; simp [selectors,he,sequence]
      dsimp only at h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,hb,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      split at h
      · cases h; simp [selectors,he,sequence,body_left hb]
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
      simp [selectors,he,sequence,body_left hb]

theorem wellformed {k : Nat} {ts : Words} {cs : List Command}
    (ok : commands k ts = some cs) : ∀ c ∈ cs, c.assignment = none ∨ c.body = [] := by
  induction k generalizing ts cs with
  | zero => contradiction
  | succ k ih =>
    unfold commands at ok
    split at ok <;> try contradiction
    · cases ok; simp
    · rename_i e
      cases Nat.succ.inj e
      exact ih ok
    · rename_i e
      cases Nat.succ.inj e
      simp only [bind_ok,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,_,_,_,h,rfl⟩ := ok
      exact List.forall_mem_cons.mpr ⟨Or.inr rfl,ih h⟩
    · rename_i e
      cases Nat.succ.inj e
      dsimp only at ok
      split at ok
      · simp only [bind_ok,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,_,_,_,_,h,rfl⟩ := ok
        exact List.forall_mem_cons.mpr ⟨Or.inr rfl,ih h⟩
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      split at ok
      · obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨_,h,ok⟩ := bind_ok.mp ok
        cases ok
        exact List.forall_mem_cons.mpr ⟨Or.inl rfl,ih h⟩
      · contradiction

theorem body_mem {c : Command} {cs : List Command}
    (hc : c ∈ cs) (ha : c.assignment = none) {a : Action} (hm : a ∈ c.body) :
    a ∈ selectors cs := by
  induction cs with
  | nil => contradiction
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with eq | mem
    · subst d; simp [selectors,ha,hm]
    · cases he : d.assignment <;> simp [selectors,he,ih mem]

/-- Orphan insertion guarantees coverage even before layout and its final empty-list check. -/
theorem expanded {paths count} (lld : Bool) (src : String) (cs : List Command) (xs : List Merge.Input)
    (ok : scriptFor paths count src = some cs) : leftover (selectors (expand lld cs xs)) xs = [] := by
  have wf : ∀ c ∈ cs, c.assignment = none ∨ c.body = [] := by
    unfold scriptFor at ok
    obtain ⟨parsed,h,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    have forms : ∀ c ∈ parsed, c.assignment = none ∨ c.body = [] := by
      have ok := h
      unfold script at ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,read,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok
      intro c hc
      obtain ⟨d,m,rfl⟩ := List.mem_map.mp hc
      exact Banks.formed _ d (wellformed read d m)
    unfold withOrigins
    split
    · exact forms
    intro c hc
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp hc
    rcases forms d m with a|empty
    · exact .inl a
    · simp [empty]
  obtain ⟨_,p⟩ := inventory lld (cs.map (describe xs)) ((unclaimed cs xs).map (orphan (residual cs (unclaimed cs xs))))
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x h
  obtain ⟨hx,skipped⟩ := (unselected ..).mp h
  have hu : x ∈ unclaimed cs xs := by
    apply (omitted ..).mpr
    refine ⟨hx,?_⟩
    intro c hc a ha
    have mem : describe xs c ∈ expand lld cs xs :=
      p.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    rcases wf c hc with e | e
    · exact skipped a (body_mem mem e ha)
    · simp [e] at ha
  let scope := residual cs (unclaimed cs xs)
  have mem : orphan scope x ∈ expand lld cs xs :=
    p.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨x,hu,rfl⟩))
  have bad := skipped (.select (fallback scope x)) (body_mem mem rfl (by simp [orphan]))
  have site : (x.file,x.index) ∈ (unclaimed cs xs).map (fun y => (y.file,y.index)) :=
    List.mem_map_of_mem hu
  by_cases h : qualified cs <;>
    simp [accepts,acceptsName,Pattern.test,fallback,exactName,scope,residual,h,site] at bad

theorem covered {paths count} (lld : Bool) (src : String) (cs : List Command) (xs : List Merge.Input)
    (ok : scriptFor paths count src = some cs) : (distribution (selectors (expand lld cs xs)) xs).Perm xs := by
  simpa [expanded lld src cs xs ok] using conservation (selectors (expand lld cs xs)) xs

theorem exhausted {paths count} {lld : Bool} {objs : List ByteArray} {src : String} {cs : List Command}
    {xs : List Merge.Input} {t : State} (ok : scriptFor paths count src = some cs)
    (run : walk objs ⟨initial lld (configured cs),xs,[]⟩ (expand lld cs xs) = some t) :
    t.left = [] := (allocated_inputs run).trans (expanded lld src cs xs ok)

def nodeId (x : Merge.Input) := Gc.node x.file x.index

def withRoots (g : Gc.Graph) (cs : List Command) (xs : List Merge.Input) : Gc.Graph :=
  let removed := (omissions none cs xs).map nodeId
  let roots := (xs.filter (kept cs)).map nodeId ++ g.roots
  ⟨roots.filter (fun v => !removed.contains v),g.edges.filter (fun e => !removed.contains e.2)⟩

def collect (g : Gc.Graph) (cs : List Command) (xs : List Merge.Input) :=
  let live := Gc.mark (withRoots g cs xs)
  xs.filter fun x => live.contains (nodeId x)

theorem retained (g : Gc.Graph) (cs : List Command) (xs : List Merge.Input) (x : Merge.Input) :
    x ∈ collect g cs xs ↔ x ∈ xs ∧ Gc.Reach (withRoots g cs xs) (nodeId x) := by
  simp [collect,(Gc.fixed (withRoots g cs xs)).2]

theorem discarded_dead {g : Gc.Graph} {cs : List Command} {xs : List Merge.Input} {x : Merge.Input}
    (lost : x ∈ omissions none cs xs) : x ∉ collect g cs xs := by
  intro mem
  let removed := (omissions none cs xs).map nodeId
  have closed : Gc.Closed (withRoots g cs xs) (fun n => n ∉ removed) := by
    constructor
    · intro v h
      simpa [removed] using (List.mem_filter.mp h).2
    · intro u v _ edge
      simpa [removed] using (List.mem_filter.mp edge).2
  exact Gc.least closed ((retained ..).mp mem).2 (List.mem_map_of_mem lost)

theorem keep_root {g : Gc.Graph} {cs : List Command} {xs : List Merge.Input} {x : Merge.Input}
    (mem : x ∈ xs) {sel : Selector} (a : .select sel ∈ selectors cs) (k : sel.keep)
    (hit : accepts x (.select sel))
    (allowed : nodeId x ∉ (omissions none cs xs).map nodeId) : x ∈ collect g cs xs := by
  apply (retained ..).mpr
  refine ⟨mem,.root (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨x,?_,rfl⟩),
    by simpa using allowed⟩)⟩
  exact List.mem_filter.mpr ⟨mem,List.any_eq_true.mpr ⟨.select sel,a,by simp [k,hit]⟩⟩

def graph (objs : List ByteArray) (p : Gc.Policy) : Option Gc.Graph := do
  let units ← objs.indexed.mapM fun (i,b) => (Gc.readUnit b i true).toOption
  return Gc.derive units p

def gcPlan (p : Gc.Policy) (objs : List ByteArray) (src : String) (paths : Origins := #[]) :
    Option State := do
  let cs ← scriptFor paths objs.length src
  let xs ← (Merge.inputs objs).toOption
  let live := collect (← graph objs p) cs xs
  walk objs ⟨initial p.lld (configured cs),live,[]⟩ (expand p.lld cs live)

def gcVerify (p : Gc.Policy) (objs : List ByteArray) (src : String) (b : ByteArray) (paths : Origins := #[]) :
    Option (State × Gc.UnitFile × Shdr) := do
  let s ← gcPlan p objs src paths
  let u ← (Gc.readUnit b 0 false).toOption
  let table ← (Flow.Input.find u.headers ".symtab" 2).toOption
  guard (acceptsImage s u table)
  return (s,u,table)

theorem gcVerified {paths : Origins} {p : Gc.Policy} {objs : List ByteArray} {src : String} {b : ByteArray}
    {s : State} {u : Gc.UnitFile} {table : Shdr} (ok : gcVerify p objs src b paths = some (s,u,table)) :
    s.left = [] ∧ Ordered 0 s.rows s.env.dot ∧
    (Gc.readUnit b 0 false).toOption = some u ∧
    (Flow.Input.find u.headers ".symtab" 2).toOption = some table ∧
    s.rows.length = (allocated u).length ∧
    (∀ row ∈ s.rows.zip (allocated u), rowAt u.b row.1 row.2) ∧
    (∀ sym ∈ s.env.symbols, symbolAt u table sym) ∧
    ∃ cs xs g, scriptFor paths objs.length src = some cs ∧ (Merge.inputs objs).toOption = some xs ∧
      graph objs p = some g ∧
      let live := collect g cs xs
      (distribution (selectors (expand p.lld cs live)) live).Perm live ∧
      (∀ x, x ∈ live ↔ x ∈ xs ∧ Gc.Reach (withRoots g cs xs) (nodeId x)) ∧
      walk objs ⟨initial p.lld (configured cs),live,[]⟩ (expand p.lld cs live) = some s := by
  unfold gcVerify at ok
  obtain ⟨_,hp,ok⟩ := bind_ok.mp ok
  obtain ⟨_,hu,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ht,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ha,ok⟩ := bind_ok.mp ok
  cases ok
  have facts := guard_ok ha
  simp only [acceptsImage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at facts
  unfold gcPlan at hp
  obtain ⟨cs,hc,hp⟩ := bind_ok.mp hp
  obtain ⟨xs,hx,hp⟩ := bind_ok.mp hp
  obtain ⟨g,hg,hp⟩ := bind_ok.mp hp
  exact ⟨exhausted hc hp,ordered (by simp [initial,Ordered,Place.bound]) hp,hu,ht,facts.1.1,facts.1.2,
    facts.2,cs,xs,g,hc,hx,hg,covered _ _ _ _ hc,retained g cs xs,hp⟩

end Relr.Dynamic.Script
