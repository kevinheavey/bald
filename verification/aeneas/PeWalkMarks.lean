/-! Workers that mark sections and names together mark all that their start leads to, in whatever order their steps come.

No order of the steps appears here. Two facts are enough, and any order has them: whoever is the first to set a mark queues the section, and a
worker hears that a mark is set only if somebody has set it. -/
namespace PeWalkMarks
variable {Node Name : Type}

/-- What a worker can set. -/
inductive Mark (Node Name : Type) where
  | node (n : Node)
  | name (n : Name)

/-- What a node refers to: another node, or a name that may lead to one. -/
inductive Edge (Node Name : Type) where
  | node (n : Node)
  | name (n : Name)

/-- One node's turn: the marks that the worker tried to set, with whether each was new, and the nodes that it queued. -/
structure Turn (Node Name : Type) where
  node : Node
  asked : List (Mark Node Name × Bool)
  queued : List Node

/-- The worker marks a node, and queues it if that is new. -/
def Turn.Passes (t : Turn Node Name) (n : Node) : Prop := ∃ new, (.node n,new) ∈ t.asked

/-- What a turn does for the edges of its node. `leads` says where names lead. -/
structure Turn.Right (edges : Node → Edge Node Name → Prop) (leads : Name → Option Node) (t : Turn Node Name) : Prop where
  nodes : ∀ n, edges t.node (.node n) → t.Passes n
  names : ∀ k, edges t.node (.name k) → ∃ new, (.name k,new) ∈ t.asked
  /-- The first that refers to a name follows it. -/
  follows : ∀ k, (.name k,true) ∈ t.asked → ∀ n, leads k = some n → t.Passes n
  queues : ∀ n, (.node n,true) ∈ t.asked → n ∈ t.queued

/-- **All that the workers did.** `turns` are those of every worker. -/
structure Work (edges : Node → Edge Node Name → Prop) (leads : Name → Option Node) (start : List Node) (turns : List (Turn Node Name)) : Prop where
  right : ∀ t ∈ turns, t.Right edges leads
  /-- Whatever is queued has its turn. -/
  started : ∀ n ∈ start, ∃ t ∈ turns, t.node = n
  taken : ∀ t ∈ turns, ∀ n ∈ t.queued, ∃ u ∈ turns, u.node = n
  /-- Before the work only the start was marked. A mark that a worker finds set was set by one of them, or then. -/
  honest : ∀ t ∈ turns, ∀ m, (m,false) ∈ t.asked → (∃ u ∈ turns, (m,true) ∈ u.asked) ∨ ∃ n ∈ start, m = .node n

/-- What is marked in the end. -/
def Marked (start : List Node) (turns : List (Turn Node Name)) (n : Node) : Prop := n ∈ start ∨ ∃ t ∈ turns, (.node n,true) ∈ t.asked

variable {edges : Node → Edge Node Name → Prop} {leads : Name → Option Node} {start : List Node} {turns : List (Turn Node Name)}

private theorem passed (w : Work edges leads start turns) {t : Turn Node Name} (mem : t ∈ turns) {n : Node} (h : t.Passes n) :
    Marked start turns n := by
  obtain ⟨new,h⟩ := h
  cases new with
  | true => exact .inr ⟨t,mem,h⟩
  | false =>
    rcases w.honest t mem _ h with ⟨u,mu,h⟩ | ⟨s,ms,e⟩
    · exact .inr ⟨u,mu,h⟩
    · cases e; exact .inl ms

/-- **The marks are closed.** -/
theorem closed (w : Work edges leads start turns) {n : Node} (h : Marked start turns n) :
    (∀ m, edges n (.node m) → Marked start turns m) ∧ ∀ k, edges n (.name k) → ∀ m, leads k = some m → Marked start turns m := by
  obtain ⟨t,mem,rfl⟩ : ∃ t ∈ turns, t.node = n := by
    rcases h with h | ⟨t,mem,h⟩
    · exact w.started n h
    · exact w.taken t mem n ((w.right t mem).queues n h)
  have right := w.right t mem
  refine ⟨fun m e => passed w mem (right.nodes m e),fun k e m to => ?_⟩
  obtain ⟨new,h⟩ := right.names k e
  cases new with
  | true => exact passed w mem (right.follows k h m to)
  | false =>
    rcases w.honest t mem _ h with ⟨u,mu,h⟩ | ⟨_,_,e⟩
    · exact passed w mu ((w.right u mu).follows k h m to)
    · cases e

/-- Two workers and three nodes: the assumptions hold together. The second worker finds the name set. -/
theorem example_holds : ∃ (start : List Nat) (turns : List (Turn Nat Unit)),
    Work (fun n e => n = 0 ∧ e = .node 1 ∨ n < 2 ∧ e = .name ()) (fun _ => some 2) start turns ∧
      Marked start turns 2 := by
  refine ⟨[0],[⟨0,[(.node 1,true),(.name (),false)],[1]⟩,⟨1,[(.name (),true),(.node 2,true)],[2]⟩,⟨2,[],[]⟩],⟨?_,?_,?_,?_⟩,?_⟩
  · intro t mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> constructor <;> simp [Turn.Passes]
  · simp
  · simp
  · simp
  · simp [Marked]

#print axioms closed
end PeWalkMarks
