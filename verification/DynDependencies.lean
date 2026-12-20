import RelrDynamic

/-!
Breadth-first global scope for an already located set of DSOs. Identity is
the exact byte name. A missing reachable dependency or a duplicate identity
prevents certification. Duplicate requests do not enqueue a second copy.
-/
namespace Relr.Dynamic

structure Node where
  soname : NameBytes
  needed : List NameBytes
  deriving Repr, DecidableEq

/-- The supplied nodes are not assumed to be in scope order. -/
inductive Reach (root : Node) (libs : List Node) : NameBytes → Prop
  | start : Reach root libs root.soname
  | edge {n : Node} {x : NameBytes} (known : n ∈ root :: libs)
      (parent : Reach root libs n.soname) (needed : x ∈ n.needed) : Reach root libs x

/-- Independent bound on the number of dynamic dependencies traversed. -/
def Within (root : Node) (libs : List Node) : Nat → NameBytes → Prop
  | 0, x => x = root.soname
  | k+1, x => x = root.soname ∨ ∃ n ∈ root :: libs, Within root libs k n.soname ∧ x ∈ n.needed

namespace Dependencies

abbrev Names := List NameBytes

/-- Concatenate DT_NEEDED entries in parent order, then in file order. -/
def requests (nodes : List Node) (parents : Names) : Names :=
  (parents.map fun p => ((nodes.filter fun n => n.soname == p).map Node.needed).flatten).flatten

private theorem requests_mem {nodes : List Node} {ps : Names} {x : NameBytes} :
    x ∈ requests nodes ps ↔ ∃ n ∈ nodes, n.soname ∈ ps ∧ x ∈ n.needed := by
  simp only [requests, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
    simp only [List.mem_flatten, List.mem_map, List.mem_filter, beq_iff_eq] at h
    obtain ⟨_,⟨n,⟨hn,rfl⟩,rfl⟩,hx⟩ := h
    exact ⟨n,hn,hp,hx⟩
  · rintro ⟨n,hn,hp,hx⟩
    refine ⟨_,⟨_,hp,rfl⟩,?_⟩
    simp only [List.mem_flatten, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨_,⟨n,⟨hn,rfl⟩,rfl⟩,hx⟩

private theorem more (nodes : List Node) (ps qs : Names) :
    requests nodes (ps ++ qs) = requests nodes ps ++ requests nodes qs := by
  simp only [requests, List.map_append, List.flatten_append]

private def fresh : Names → Names → Names
  | _, [] => []
  | seen, x :: xs =>
    if x ∈ seen then fresh seen xs else x :: fresh (seen ++ [x]) xs

private def scan (seen xs : Names) := seen ++ fresh seen xs

private theorem scan_cons (seen : Names) (x : NameBytes) (xs : Names) :
    scan seen (x :: xs) = scan (if x ∈ seen then seen else seen ++ [x]) xs := by
  by_cases h : x ∈ seen <;> simp [scan, fresh, h]

private theorem scan_append (seen xs ys : Names) :
    scan seen (xs ++ ys) = scan (scan seen xs) ys := by
  induction xs generalizing seen with
  | nil => simp [scan, fresh]
  | cons x xs ih => rw [List.cons_append, scan_cons, ih, scan_cons seen x xs]

private theorem scan_mem {seen xs : Names} {p : NameBytes} :
    p ∈ scan seen xs ↔ p ∈ seen ∨ p ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [scan, fresh]
  | cons x xs ih =>
    rw [scan_cons, ih, List.mem_cons]
    by_cases h : x ∈ seen
    · rw [ite_eq_left h]
      refine ⟨fun z => z.imp_right Or.inr, ?_⟩
      rintro (a | rfl | b)
      · exact .inl a
      · exact .inl h
      · exact .inr b
    · simp [h, or_assoc]

private theorem scan_unique {seen : Names} (hu : seen.Nodup) (xs : Names) :
    (scan seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simpa [scan, fresh] using hu
  | cons x xs ih =>
    rw [scan_cons]
    apply ih
    split
    · exact hu
    · rename_i hn
      refine List.pairwise_append.mpr ⟨hu, by simp, ?_⟩
      intro a ha b hb eq
      simp only [List.mem_singleton] at hb
      exact hn ((eq.trans hb) ▸ ha)

private def walk (nodes : List Node) : Nat → Names → Names → Option Names
  | _, done, [] => some done
  | 0, _, _ :: _ => none
  | fuel+1, done, x :: xs =>
    walk nodes fuel (done ++ [x]) (xs ++ fresh (done ++ x :: xs) (requests nodes [x]))

/-- At every pop the distinct names already requested are precisely
the processed prefix followed by the FIFO queue. -/
private structure State (r : Node) (ls : List Node) (done queue : Names) : Prop where
  sequence : scan [] (r.soname :: requests (r :: ls) done) = done ++ queue
  live : ∀ x ∈ done ++ queue, Reach r ls x

variable {r : Node} {ls : List Node} {done queue : Names} {fuel : Nat} {x : NameBytes}

private theorem initial (r : Node) (ls : List Node) : State r ls [] [r.soname] := by
  constructor
  · simp [requests, scan, fresh]
  · simp only [List.nil_append, List.mem_singleton]
    rintro _ rfl
    exact .start

private theorem State.next (s : State r ls done (x :: queue)) :
    State r ls (done ++ [x]) (queue ++ fresh (done ++ x :: queue) (requests (r :: ls) [x])) := by
  have eq : (done ++ [x]) ++ (queue ++ fresh (done ++ x :: queue) (requests (r :: ls) [x])) =
      scan (done ++ x :: queue) (requests (r :: ls) [x]) := by simp [scan]
  constructor
  · rw [eq, more, ← List.cons_append, scan_append, s.sequence]
  · rw [eq]
    intro y hy
    rcases scan_mem.mp hy with old | new
    · exact s.live y old
    obtain ⟨n,hn,hx,hy⟩ := requests_mem.mp new
    have h := List.mem_singleton.mp hx
    exact .edge hn (s.live _ (by simp [h])) hy

private theorem terminal {out : Names} (s : State r ls done queue)
    (ok : walk (r :: ls) fuel done queue = some out) : State r ls out [] := by
  induction fuel generalizing done queue with
  | zero =>
    cases queue with
    | nil => simp [walk] at ok; exact ok ▸ s
    | cons => simp [walk] at ok
  | succ fuel ih =>
    cases queue with
    | nil => simp [walk] at ok; exact ok ▸ s
    | cons y ys => exact ih s.next ok

private theorem size_bound {xs ys : Names} (hu : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp hu
    have ha := sub (show a ∈ a :: as by simp)
    have bound := ih tail (ys := ys.erase a) (by
      intro b hb
      have ne : b ≠ a := fun h => absent (h ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem ha] at bound
    cases ys with
    | nil => simp at ha
    | cons => simp at bound ⊢; omega

private theorem enough (supplied : ∀ x, Reach r ls x → x ∈ (r :: ls).map Node.soname)
    (s : State r ls done queue) (room : (r :: ls).length ≤ done.length + fuel) :
    ∃ out, walk (r :: ls) fuel done queue = some out := by
  induction fuel generalizing done queue with
  | zero =>
    cases queue with
    | nil => exact ⟨done,rfl⟩
    | cons y ys =>
      have hu := scan_unique (seen := []) (by simp) (r.soname :: requests (r :: ls) done)
      rw [s.sequence] at hu
      have bound := size_bound hu (ys := (r :: ls).map Node.soname)
        (by intro z h; exact supplied z (s.live z h))
      simp only [List.length_append, List.length_cons, List.length_map] at bound room
      omega
  | succ fuel ih =>
    cases queue with
    | nil => exact ⟨done,rfl⟩
    | cons y ys =>
      rw [walk]
      apply ih s.next
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega

end Dependencies
open Dependencies

/-- Supply exactly one record per file identity. Unreachable files do not
enter the search scope and their dependencies need not be present. -/
def discover (root : Node) (libs : List Node) : Except String (List NameBytes) :=
  let nodes := root :: libs
  let names := nodes.map Node.soname
  if names.Nodup then
    match walk nodes nodes.length [] [root.soname] with
    | none => .error "unresolved dependency queue"
    | some out =>
      if out.all (fun x => decide (x ∈ names)) then .ok out else .error "missing dependency"
  else .error "ambiguous dependency name"

/-- The first occurrence of a request determines the precise set of
objects placed before it. This characterizes ties within a BFS level. -/
def RequestOrder (r : Node) (ls : List Node) (out : Names) : Prop :=
  ∀ pre x post, r.soname :: requests (r :: ls) out = pre ++ x :: post → x ∉ pre →
    ∃ left right, out = left ++ x :: right ∧ ∀ y, y ∈ left ↔ y ∈ pre

structure Discovery (root : Node) (libs : List Node) (out : Names) : Prop where
  unique : out.Nodup
  rootFirst : out.head? = some root.soname
  identities : ((root :: libs).map Node.soname).Nodup
  available : ∀ x ∈ out, x ∈ (root :: libs).map Node.soname
  closure : ∀ n ∈ root :: libs, n.soname ∈ out → ∀ x ∈ n.needed, x ∈ out
  exact : ∀ x, x ∈ out ↔ Reach root libs x
  depth : ∀ k, ∃ pre : Names, pre <+: out ∧ ∀ x, x ∈ pre ↔ Within root libs k x
  order : RequestOrder root libs out

namespace Dependencies

variable {r : Node} {ls : List Node} {out : Names}

private theorem before {stream : Names} (fixed : scan [] stream = out)
    {pre post : Names} {x : NameBytes} (eq : stream = pre ++ x :: post) (h : x ∉ pre) :
    ∃ left right, out = left ++ x :: right ∧ ∀ y, y ∈ left ↔ y ∈ pre := by
  have miss : x ∉ scan [] pre := by simp [scan_mem, h]
  rw [eq, scan_append, scan_cons, ite_eq_right miss] at fixed
  refine ⟨scan [] pre, fresh (scan [] pre ++ [x]) post, ?_, ?_⟩
  · rw [← fixed]; simp [scan]
  · intro y; simp [scan_mem]

private theorem levels (fixed : scan [] (r.soname :: requests (r :: ls) out) = out)
    (k : Nat) : ∃ pre : Names, pre <+: out ∧ ∀ x, x ∈ pre ↔ Within r ls k x := by
  induction k with
  | zero =>
    refine ⟨[r.soname], ?_, by simp [Within]⟩
    rw [← fixed, scan_cons, ite_eq_right (by simp)]
    exact List.prefix_append _ _
  | succ k ih =>
    obtain ⟨pre, ⟨tail,eq⟩, correct⟩ := ih
    refine ⟨scan [] (r.soname :: requests (r :: ls) pre), ?_, ?_⟩
    · conv at fixed => lhs; rw [← eq, more, ← List.cons_append, scan_append]
      rw [← fixed]
      exact List.prefix_append _ _
    · intro y
      simp [scan_mem, Within, requests_mem, correct]

private theorem conclude (ident : ((r :: ls).map Node.soname).Nodup)
    (supplied : ∀ x ∈ out, x ∈ (r :: ls).map Node.soname) (s : State r ls out []) :
    Discovery r ls out := by
  have fixed := s.sequence
  rw [List.append_nil] at fixed
  have hu := scan_unique (seen := []) (by simp) (r.soname :: requests (r :: ls) out)
  rw [fixed] at hu
  have mem (x : NameBytes) : x ∈ out ↔
      x = r.soname ∨ ∃ n ∈ r :: ls, n.soname ∈ out ∧ x ∈ n.needed := by
    conv => lhs; rw [← fixed]
    simp [scan_mem, requests_mem]
  refine ⟨hu, ?_, ident, supplied, ?_, ?_, levels fixed, ?_⟩
  · rw [← fixed, scan_cons, ite_eq_right (by simp)]
    simp [scan]
  · intro n hn parent x needed
    exact (mem x).mpr (.inr ⟨n,hn,parent,needed⟩)
  · intro x
    refine ⟨fun h => s.live x (by simpa), ?_⟩
    intro h
    induction h with
    | start => exact (mem _).mpr (.inl rfl)
    | edge hn _ needed parent => exact (mem _).mpr (.inr ⟨_,hn,parent,needed⟩)
  · intro pre x post eq h
    exact before fixed eq h

end Dependencies

theorem discover_sound {root : Node} {libs : List Node} {out : List NameBytes}
    (h : discover root libs = .ok out) : Discovery root libs out := by
  unfold discover at h
  dsimp only at h
  split at h
  · rename_i ids
    split at h
    · contradiction
    · rename_i xs ok
      split at h
      · rename_i good
        cases h
        simp only [List.all_eq_true, decide_eq_true_eq] at good
        exact conclude ids good (terminal (initial root libs) ok)
      · contradiction
  · contradiction

theorem discover_complete {root : Node} {libs : List Node}
    (ids : ((root :: libs).map Node.soname).Nodup)
    (supplied : ∀ x, Reach root libs x → x ∈ (root :: libs).map Node.soname) :
    ∃ out, discover root libs = .ok out := by
  obtain ⟨out,ok⟩ := enough (fuel := (root :: libs).length) supplied (initial root libs) (by simp)
  have final := terminal (initial root libs) ok
  have live (x : NameBytes) (h : x ∈ out) := supplied x (final.live x (by simpa))
  refine ⟨out,?_⟩
  unfold discover
  dsimp only
  rw [ite_eq_left ids, ok]
  simp only [List.all_eq_true, decide_eq_true_eq, ite_eq_left live]

end Relr.Dynamic

namespace Relr.Dynamic

/-- Rejection is exact, including a missing name behind a cycle. -/
theorem discover_iff (root : Node) (libs : List Node) :
    (∃ out, discover root libs = .ok out) ↔
    ((root :: libs).map Node.soname).Nodup ∧
      ∀ x, Reach root libs x → x ∈ (root :: libs).map Node.soname := by
  constructor
  · rintro ⟨out,ok⟩
    have d := discover_sound ok
    exact ⟨d.identities, fun x hx => d.available x ((d.exact x).mpr hx)⟩
  · exact fun h => discover_complete h.1 h.2

namespace Dependencies

private def file (name : Nat) (needed : List Nat) : Node :=
  ⟨[name], needed.map (fun n => [n])⟩

private def names (root : Node) (libs : List Node) : Option Names :=
  (discover root libs).toOption

-- Root requests 2 twice. Objects 2 and 1 share child 4. The back edge
-- 5 → 0 closes a cycle. Extra object 6 has its own missing dependency.
example : names (file 0 [2,1,2])
    [file 1 [4,3], file 3 [], file 4 [], file 2 [5,4], file 5 [0], file 6 [7]] =
    some [[0],[2],[1],[5],[4],[3]] := by decide

-- Moving the first parent moves the shared child ahead of 5.
example : names (file 0 [1,2])
    [file 1 [4,3], file 3 [], file 4 [], file 2 [5,4], file 5 [0]] =
    some [[0],[1],[2],[4],[3],[5]] := by decide

example : names (file 0 [0,0]) [] = some [[0]] := by decide
example : names (file 0 [1]) [file 1 [0,2]] = none := by decide
example : names (file 0 [1]) [file 1 [], file 1 []] = none := by decide
example : names (file 0 []) [file 0 []] = none := by decide

end Dependencies
end Relr.Dynamic
