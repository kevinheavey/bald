import Std

/-! Reachability for a finite, directed multigraph. Parallel workers can discover
vertices in any order. An independent executable drain reconstructs the least
closed set from the roots, with a fuel bound derived from the graph itself. -/
namespace Relr.Dynamic.Gc

structure Graph where
  roots : List Nat
  edges : List (Nat × Nat)
  deriving Repr

inductive Reach (g : Graph) : Nat → Prop where
  | root {x} : x ∈ g.roots → Reach g x
  | edge {x y} : Reach g x → (x,y) ∈ g.edges → Reach g y

def Closed (g : Graph) (live : Nat → Prop) :=
  (∀ x ∈ g.roots, live x) ∧ (∀ x y, live x → (x,y) ∈ g.edges → live y)

theorem least {g : Graph} {p : Nat → Prop} (h : Closed g p) {x : Nat}
    (r : Reach g x) : p x := by
  induction r with
  | root e => exact h.1 _ e
  | edge _ e ih => exact h.2 _ _ ih e

def Graph.destinations (g : Graph) := g.roots ++ g.edges.map Prod.snd

def Graph.expand (g : Graph) (x : Nat) :=
  g.edges.filterMap fun e => if e.1 == x then some e.2 else none

theorem expands (g : Graph) (x y : Nat) : y ∈ g.expand x ↔ (x,y) ∈ g.edges := by
  rw [Graph.expand,List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b⟩,e,h⟩
    split at h
    · rename_i ha
      simp at ha h
      subst x y
      exact e
    · contradiction
  · intro e; exact ⟨(x,y),e,by simp⟩

def fresh (done : List Nat) (x : Nat) := !(done.contains x)

def drain (g : Graph) : Nat → List Nat → List Nat → List Nat
  | 0,done,_ => done
  | fuel+1,done,q =>
    match q.find? (fresh done) with
    | none => done
    | some x => drain g fuel (x::done) (g.expand x ++ q)

def mark (g : Graph) := drain g g.destinations.length [] g.roots

private structure Inv (g : Graph) (done q : List Nat) : Prop where
  unique : done.Nodup
  sound : ∀ x ∈ done, Reach g x
  ready : ∀ x ∈ q, Reach g x
  roots : g.roots ⊆ q
  pushed : ∀ x ∈ done, g.expand x ⊆ q

private theorem Inv.extend {g : Graph} {done q : List Nat} {x : Nat}
    (h : Inv g done q) (next : q.find? (fresh done) = some x) :
    Inv g (x::done) (g.expand x ++ q) := by
  have hit := h.ready x (List.mem_of_find?_eq_some next)
  have new : x ∉ done := by simpa [fresh] using List.find?_some next
  refine ⟨List.nodup_cons.mpr ⟨new,h.unique⟩,List.forall_mem_cons.mpr ⟨hit,h.sound⟩,
    ?_,fun _ e => List.mem_append_right _ (h.roots e),?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with e|e
    · exact .edge hit ((expands ..).mp e)
    · exact h.ready _ e
  · intro y hy z hz
    rcases List.mem_cons.mp hy with rfl | e
    · exact List.mem_append_left _ hz
    · exact List.mem_append_right _ (h.pushed _ e hz)

private theorem seen {g : Graph} {x : Nat} (h : Reach g x) :
    x ∈ g.destinations := by
  cases h with
  | root e => exact List.mem_append_left _ e
  | edge _ e => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,e,rfl⟩)

private theorem progress {g : Graph} {done q : List Nat} {x : Nat}
    (h : Inv g done q) (next : q.find? (fresh done) = some x) :
    (g.destinations.filter (fresh (x::done))).length <
      (g.destinations.filter (fresh done)).length := by
  have eq : g.destinations.filter (fresh (x::done)) =
      (g.destinations.filter (fresh done)).filter (fun y => y != x) := by
    rw [List.filter_filter]
    congr 1
    funext y
    simp [fresh,Bool.and_comm]
  rw [eq,List.length_filter_lt_length_iff_exists]
  exact ⟨x,List.mem_filter.mpr ⟨seen (h.ready _ (List.mem_of_find?_eq_some next)),
    List.find?_some next⟩,by simp⟩

private theorem finish {g : Graph} {done q : List Nat}
    (h : Inv g done q) (next : q.find? (fresh done) = none) :
    done.Nodup ∧ ∀ x, x ∈ done ↔ Reach g x := by
  have sub : q ⊆ done := by
    intro x hx
    simpa [fresh] using List.find?_eq_none.mp next x hx
  have fixed : Closed g (· ∈ done) :=
    ⟨fun _ e => sub (h.roots e),fun x y hx he => sub (h.pushed x hx ((expands ..).mpr he))⟩
  exact ⟨h.unique,fun x => ⟨h.sound x,least fixed⟩⟩

private theorem drained (g : Graph) (fuel : Nat) (done q : List Nat) (h : Inv g done q)
    (bound : (g.destinations.filter (fresh done)).length ≤ fuel) :
    (drain g fuel done q).Nodup ∧ ∀ x, x ∈ drain g fuel done q ↔ Reach g x := by
  induction fuel generalizing done q with
  | zero =>
    apply finish h
    cases he : q.find? (fresh done) with
    | none => rfl
    | some x => have p := progress h he; omega
  | succ fuel ih =>
    rw [drain]
    cases he : q.find? (fresh done) with
    | none => exact finish h he
    | some x =>
      have p := progress h he
      exact ih _ _ (h.extend he) (by omega)

theorem fixed (g : Graph) : (mark g).Nodup ∧ ∀ x, x ∈ mark g ↔ Reach g x := by
  exact drained _ _ _ _ ⟨by simp,by simp,fun _ h => .root h,fun _ e => e,by simp⟩
    (List.length_filter_le ..)

/-- Each successful atomic transition has a root or an already live source.
Failed marks, scheduling and prefetch do not change the live set. -/
inductive History (g : Graph) : List Nat → Prop where
  | empty : History g []
  | discover {xs x} : History g xs → x ∉ xs →
      (x ∈ g.roots ∨ ∃ p ∈ xs, (p,x) ∈ g.edges) → History g (x::xs)

theorem history {g : Graph} {xs : List Nat} (h : History g xs) :
    xs.Nodup ∧ ∀ x ∈ xs, Reach g x := by
  induction h with
  | empty => simp
  | discover _ freshX why ih =>
    refine ⟨List.nodup_cons.mpr ⟨freshX,ih.1⟩,List.forall_mem_cons.mpr ⟨?_,ih.2⟩⟩
    rcases why with root | ⟨p,hp,e⟩
    · exact .root root
    · exact .edge (ih.2 p hp) e

theorem schedule {g : Graph} {xs : List Nat} (h : History g xs)
    (joined : Closed g (· ∈ xs)) (x : Nat) :
    x ∈ xs ↔ x ∈ mark g := by
  rw [(fixed g).2]
  exact ⟨(history h).2 x,least joined⟩

/-- A late-root phase may start with the closed early set. All earlier edges
are kept. Replacing an edge requires a different graph for the second phase. -/
def staged (early late : Graph) : Graph :=
  ⟨mark early ++ late.roots,early.edges ++ late.edges⟩

theorem stages (early late : Graph) (x : Nat) :
    x ∈ mark (staged early late) ↔
    x ∈ mark ⟨early.roots ++ late.roots,early.edges ++ late.edges⟩ := by
  rw [(fixed _).2,(fixed _).2]
  constructor
  · apply least
    refine ⟨?_,fun _ _ hr he => .edge hr he⟩
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · exact least ⟨fun _ r => .root (List.mem_append_left _ r),
        fun _ _ hr he => .edge hr (List.mem_append_left _ he)⟩ ((fixed early).2 _ |>.mp e)
    · exact .root (List.mem_append_right _ e)
  · apply least
    refine ⟨?_,fun _ _ hr he => .edge hr he⟩
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · exact .root (List.mem_append_left _ ((fixed early).2 _ |>.mpr (.root e)))
    · exact .root (List.mem_append_right _ e)

/-- The same test-and-set contract for the fast load path and the racing RMW.
A stale zero is allowed. An observed one cannot be lost before the RMW. -/
def probe (w bit : Nat) := (w &&& 2^bit) != 0

theorem bitProbe (w i : Nat) : probe w i = w.testBit i := by
  by_cases h : w.testBit i
  · have t : (w &&& 2^i).testBit i := by simp [Nat.testBit_and,h,Nat.testBit_two_pow]
    have nz : w &&& 2^i ≠ 0 := by intro hz; simp [hz] at t
    simp [probe,h,nz]
  · have zero : w &&& 2^i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases e : i = j
      · subst j; simp [Nat.testBit_and,h]
      · simp [Nat.testBit_and,Nat.testBit_two_pow,e]
    simp [probe,h,zero]

def testSet (observed current bit : Nat) :=
  if probe observed bit then (current,false)
  else (current ||| 2^bit,!(probe current bit))

theorem atomic {observed current i : Nat}
    (monotone : observed.testBit i → current.testBit i) (j : Nat) :
    (testSet observed current i).2 = !current.testBit i ∧
    (testSet observed current i).1.testBit j = (current.testBit j || decide (j = i)) := by
  by_cases h : observed.testBit i
  · have hit := monotone h
    by_cases e : j = i
    · simp [testSet,bitProbe,h,e,hit]
    · simp [testSet,bitProbe,h,e,hit]
  · simp [testSet,bitProbe,h,Nat.testBit_or,Nat.testBit_two_pow,eq_comm]

theorem wordIndex (a b : Nat) : (a/64 = b/64 ∧ a%64 = b%64) ↔ a = b := by omega

def same [BEq α] (xs ys : List α) := xs.all ys.contains && ys.all xs.contains

theorem same_iff [BEq α] [LawfulBEq α] {xs ys : List α} :
    same xs ys ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  simp [same,List.all_eq_true]
  exact ⟨fun h x => ⟨h.1 x,h.2 x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

/-- The two stages can even have different target tables after alias rewriting.
Prior masks include COMDAT losses and any pre-sweep metadata policy. -/
structure Snapshot where
  early : Graph
  late : Graph
  first : List Nat
  live : List Nat
  transitions : List Nat
  nodes : List Nat
  eligible : List Nat
  prior : List Nat
  swept : List Nat
  links : List (Nat × Nat)
  discarded : List Nat

def combined (s : Snapshot) : Graph := ⟨mark s.early ++ s.late.roots,s.late.edges⟩

def sweep (s : Snapshot) :=
  s.prior ++ s.eligible.filter fun x => !s.live.contains x

def losers (s : Snapshot) : Graph := ⟨sweep s,s.links⟩

def accept (s : Snapshot) :=
  let allNodes := s.eligible ++ s.prior ++ s.early.destinations ++ s.early.edges.map Prod.fst ++
    s.late.destinations ++ s.late.edges.map Prod.fst ++ s.links.map Prod.fst ++ s.links.map Prod.snd
  allNodes.all s.nodes.contains && decide s.nodes.Nodup &&
    same s.first (mark s.early) && same s.live (mark (combined s)) &&
    same s.live s.transitions && decide s.transitions.Nodup &&
    same s.swept (sweep s) && same s.discarded (mark (losers s))

structure Exact (s : Snapshot) : Prop where
  early : ∀ x, x ∈ s.first ↔ Reach s.early x
  alive : ∀ x, x ∈ s.live ↔ Reach (combined s) x
  unique : s.transitions.Nodup
  marked : ∀ x, x ∈ s.transitions ↔ Reach (combined s) x
  swept : ∀ x, x ∈ s.swept ↔ x ∈ s.prior ∨ (x ∈ s.eligible ∧ ¬Reach (combined s) x)
  dropped : ∀ x, x ∈ s.discarded ↔ Reach (losers s) x

theorem certificate {s : Snapshot} (ok : accept s) : Exact s := by
  simp only [accept,Bool.and_eq_true,same_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,e⟩,l⟩,t⟩,u⟩,w⟩,d⟩ := ok
  have a := fun x => (l x).trans ((fixed _).2 _)
  refine ⟨fun x => (e x).trans ((fixed _).2 _),a,u,fun x => (t x).symm.trans (a x),?_,
    fun x => (d x).trans ((fixed _).2 _)⟩
  intro x
  rw [w]
  simp [sweep,a]

theorem earlyKept {s : Snapshot} (ok : accept s) {x : Nat} (h : x ∈ s.first) : x ∈ s.live := by
  have c := certificate ok
  exact (c.alive x).mpr (.root (List.mem_append_left _ ((fixed _).2 _ |>.mpr ((c.early x).mp h))))

end Relr.Dynamic.Gc
