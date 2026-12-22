import DynNamespaceWorld
import DynNamespaceContinuity

/-! Isolation and reuse for the checked interleaving. Each accepted
operation is an ordinary namespace transition. Other spaces retain
the entire state, including prior handles, unique data and PLT words. -/
namespace Relr.Dynamic.Namespace.World
variable {inv : Inventory} {id j : Nat} {w u : Table inv} {s t : Space inv id}
    {op : Op} {e : Event} {cmd : Command} {r : Reply inv}

theorem putSame (w : Table inv) (s : Space inv id) : put w s id = some s := by
  simp [put]

theorem putOther (w : Table inv) (s : Space inv id) (different : id ≠ j) :
    put w s j = w j := by simp [put,different]

theorem moved (ok : s.step op = .ok (e,t)) :
    ∃ st, Transition s.state op e st ∧ ∃ ready : Valid st,
      t = {s with state := st,valid := ready} := by
  unfold Space.step at ok
  split at ok
  · contradiction
  · rename_i _ _ step
    cases ok
    exact ⟨_,(validated step).1,_,rfl⟩

theorem localStep (ok : step w cmd = .ok (.localResult id e t,u)) :
    ∃ op s, route w cmd = .localOp id op ∧ current w id = .ok s ∧
      s.step op = .ok (e,t) ∧ u = finish w e t := by
  unfold step at ok
  cases path : route w cmd with
  | denied => rw [path] at ok; cases ok
  | localOp n k =>
    rw [path,dispatch] at ok
    obtain ⟨s,old,ok⟩ := Dir.bound ok
    obtain ⟨⟨e',t'⟩,run,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨k,s,rfl,old,run,rfl⟩

theorem denied {reason : String} (ok : step w cmd = .ok (.denied reason,u)) :
    u = w ∧ route w cmd = .denied reason := by
  unfold step at ok
  cases path : route w cmd with
  | denied => rw [path] at ok; cases ok; exact ⟨rfl,rfl⟩
  | localOp =>
    rw [path,dispatch] at ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Dir.bound ok
    cases ok

theorem failed {reason : String} (ok : step w cmd = .ok (.localResult id (.failed reason) t,u)) :
    u = w := by
  obtain ⟨_,_,_,_,_,eq⟩ := localStep ok
  exact eq

theorem isolated (ok : step w cmd = .ok (.localResult id e t,u)) (different : id ≠ j) :
    u j = w j := by
  obtain ⟨_,_,_,_,_,rfl⟩ := localStep ok
  cases e <;> simp [finish,putOther _ _ different]

def serial (w : Table inv) (id : Nat) := ((w id).map (·.state.serial)).getD 0

private theorem clock (old : current w id = .ok s) : s.state.serial = serial w id := by
  unfold current at old
  cases h : w id with
  | some v => rw [h] at old; cases old; simp [serial,h]
  | none =>
    rw [h] at old
    unfold prepare at old
    obtain ⟨⟨_,_,_,_⟩,_,rest⟩ := Dir.bound old
    dsimp only at rest
    split at rest <;> try contradiction
    cases rest
    simp [serial,h]

theorem monotone (ok : step w cmd = .ok (r,u)) (n : Nat) : serial w n ≤ serial u n := by
  cases r with
  | denied => rw [(denied ok).1]; exact Nat.le_refl _
  | localResult i event next =>
    by_cases eq : i = n
    · subst n
      obtain ⟨op,old,_,read,run,rfl⟩ := localStep ok
      obtain ⟨st,move,ready,rfl⟩ := moved run
      have le := move.clock
      rw [clock read] at le
      cases event <;> simp [finish,serial,putSame] at le ⊢ <;> assumption
    · simp [serial,isolated ok eq]

theorem reusable {key : NameBytes} {flags : Flags}
    (ok : step w (.create key flags) = .ok (.localResult id .opened t,u)) :
    id ≠ 0 ∧ id < limit ∧ active w id = false ∧ u id = some t ∧
    t.state.serial = serial w id+1 ∧ ∀ f ∈ t.state.frames, f.generation = serial w id+1 := by
  obtain ⟨op,s,choice,old,h,rfl⟩ := localStep ok
  have free : available w = some id ∧ op = .load key flags := by
    cases hp : flags.publish <;> cases hav : available w <;> simp [route,hp,hav] at choice
    exact ⟨congrArg some choice.1,choice.2.symm⟩
  have range := List.mem_range.mp (List.mem_of_find?_eq_some free.1)
  have good := List.find?_some free.1
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
  have vacant : s.state.frames = [] := by
    have unused := good.2
    unfold active at unused
    unfold current at old
    cases h : w id with
    | some b => rw [h] at old; cases old; simpa [h] using unused
    | none =>
      rw [h] at old
      unfold prepare at old
      obtain ⟨⟨_,_,_,_⟩,_,rest⟩ := Dir.bound old
      dsimp only at rest
      split at rest <;> try contradiction
      cases rest
      rfl
  refine ⟨good.1,range,good.2,putSame _ _,?_⟩
  obtain ⟨_,rfl⟩ := free
  obtain ⟨st,move,_,rfl⟩ := moved h
  cases move with
  | load added =>
    have previous := clock old
    simp only [added.result,State.add,State.reused,vacant,List.any_nil,Bool.false_eq_true,
      ↓reduceIte,List.map_nil,List.nil_append,previous,true_and]
    intro f hf
    simpa [previous] using (added.born f hf).1

/-- A new mapping receives the first group's scope only in a nonempty
secondary space, for its initial relocations and subsequent lookups. -/
theorem opening {key : NameBytes} {flags : Flags} (ok : s.step (.load key flags) = .ok (.opened,t)) :
    ∃ (next : State s.files) (ready : Valid next), t = {s with state := next,valid := ready} ∧
      ∀ f ∈ next.frames, f.key ∉ s.state.keys →
        f.origin.key = key ∧ f.initial = f.scope s.state.globals ∧
        f.locals = (if id = 0 then [f.origin] else match s.state.frames with
          | [] => [f.origin]
          | first::_ => [first.own,f.origin]) := by
  obtain ⟨next,move,ready,rfl⟩ := moved ok
  refine ⟨next,ready,rfl,?_⟩
  cases move with
  | @load g xs _ _ added =>
    intro f mem fresh
    rw [added.result] at mem
    rcases List.mem_append.mp mem with old|new
    · exact False.elim (fresh (by
        rw [← (reused s.state g).1]
        exact List.mem_map_of_mem old))
    obtain ⟨_,init,_,groups,_,_,_,orig⟩ := added.born _ new
    rw [orig,groups,init,Frame.scope,groups,State.opening,s.number]
    refine ⟨rfl,rfl,?_⟩
    split <;> cases s.state.frames <;> rfl

/-- The only group that can be searched without containing the caller
is the current first map's group, at the very front of a secondary scope. -/
theorem inherited (s : Space inv id) {f : Frame s.files} (mem : f ∈ s.state.frames)
    {g : Group s.files} (has : g ∈ f.locals) (external : f.key ∉ g.search) :
    id ≠ 0 ∧ s.state.keys.head? = some g.key ∧ (f.locals.map Group.key).head? = some g.key := by
  obtain ⟨other,head,atFront⟩ :=
    ((s.valid.listed.2.2.2 f mem).2.2.2.2.2 _ has).2.1.resolve_left external
  exact ⟨s.number ▸ other,head,atFront⟩

/-- Every byte of every mapped LOAD is in the namespace's own range.
The same file and the same st_value can appear in two different spaces. -/
theorem addressBand (s : Space inv id) {f : Frame s.files} (_mem : f ∈ s.state.frames)
    {p : Relr.Mapping.Segment} (seg : p ∈ f.obj.dir.ss) (load : p.kind = 1)
    {k : Nat} (inside : k < p.memsz) :
    id*width inv ≤ f.obj.src.bias+p.vaddr+k ∧
    f.obj.src.bias+p.vaddr+k < (id+1)*width inv := by
  obtain ⟨lo,hi,small⟩ := s.separate.2 f.obj f.home.present
  have := small p seg load
  omega

theorem separate {a : Space inv id} {b : Space inv j} (lt : id < j)
    {f : Frame a.files} {g : Frame b.files} (fa : f ∈ a.state.frames) (gb : g ∈ b.state.frames)
    {p q : Relr.Mapping.Segment} (hp : p ∈ f.obj.dir.ss) (hq : q ∈ g.obj.dir.ss)
    (lp : p.kind = 1) (lq : q.kind = 1) {x y : Nat} (hx : x < p.memsz) (hy : y < q.memsz) :
    f.obj.src.bias+p.vaddr+x < g.obj.src.bias+q.vaddr+y :=
  Nat.lt_of_lt_of_le (addressBand a fa hp lp hx).2 <|
    Nat.le_trans (Nat.mul_le_mul_right _ lt) (addressBand b gb hq lq hy).1

end Relr.Dynamic.Namespace.World
