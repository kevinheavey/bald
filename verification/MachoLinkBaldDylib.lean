import MachoLinkReadDylib

/-! What an export trie says, as the tree that it is. Bald's reader and the Lean linker's go through it in different orders. -/
namespace MachoLink.Bald
open CoreLink Read

mutual
/-- The exports in the subtree of the node at `p`, whose name so far is `name`: its own first, then those of its children in the file's order. `k` counts the nodes. -/
inductive Node (b : ByteArray) : Nat → ByteArray → Nat → List Exported → Prop
  | mk {p : Nat} {name : ByteArray} {found start n k outs} : readTerminal b p name = .ok (found,start) → field b start 1 = .ok n → Edges b (start+1) n name k outs →
      Node b p name (k+1) (found.toList ++ outs)
/-- The same for the `n` children whose edges begin at `q`. -/
inductive Edges (b : ByteArray) : Nat → Nat → ByteArray → Nat → List Exported → Prop
  | nil {q name} : Edges b q 0 name 0 []
  | cons {q n name child next k l o o'} : findZero b q b.size < b.size → getUnsigned 64 b (findZero b q b.size+1) = .ok (child,next) →
      Node b child (name++b.extract q (findZero b q b.size)) k o → Edges b next n name l o' → Edges b q (n+1) name (k+l) (o++o')
end

/-- The edges alone: the children and their names. -/
inductive Links (b : ByteArray) (name : ByteArray) : Nat → Nat → List (Nat × ByteArray) → Prop
  | nil {q} : Links b name q 0 []
  | cons {q n child next l} : findZero b q b.size < b.size → getUnsigned 64 b (findZero b q b.size+1) = .ok (child,next) →
      Links b name next n l → Links b name q (n+1) ((child,name++b.extract q (findZero b q b.size))::l)

/-- The trees of a list of nodes, one after the other. -/
inductive Forest (b : ByteArray) : List (Nat × ByteArray) → Nat → List Exported → Prop
  | nil : Forest b [] 0 []
  | cons {p name l k m o o'} : Node b p name k o → Forest b l m o' → Forest b ((p,name)::l) (k+m) (o++o')

theorem Forest.split {b : ByteArray} {l r : List (Nat × ByteArray)} : ∀ {k o}, Forest b (l++r) k o → ∃ k1 k2 o1 o2, Forest b l k1 o1 ∧ Forest b r k2 o2 ∧ k = k1+k2 ∧ o = o1++o2 := by
  induction l with
  | nil => intro k o h; exact ⟨0,k,[],o,.nil,h,by omega,rfl⟩
  | cons x l ih =>
    intro k o h
    cases h with
    | cons node rest =>
      obtain ⟨k1,k2,o1,o2,a,c,rfl,rfl⟩ := ih rest
      exact ⟨_,_,_,_,.cons node a,c,by omega,by rw [List.append_assoc]⟩

/-- Only the order depends on which child comes first. -/
theorem Forest.turned {b : ByteArray} {l : List (Nat × ByteArray)} : ∀ {k o}, Forest b l.reverse k o → ∃ o', Forest b l k o' ∧ o.Perm o' := by
  induction l with
  | nil => intro k o h; exact ⟨o,h,.refl _⟩
  | cons x l ih =>
    intro k o h
    rw [List.reverse_cons] at h
    obtain ⟨k1,k2,o1,o2,a,c,rfl,rfl⟩ := h.split
    obtain ⟨o',a,same⟩ := ih a
    cases c with
    | @cons _ _ _ k' _ _ _ node none_ =>
      cases none_
      have node := Forest.cons node a
      rw [show k'+k1 = k1+(k'+0) by omega] at node
      refine ⟨_,node,?_⟩
      rw [List.append_nil]
      exact List.perm_append_comm.trans (same.append_left _)

theorem Links.edges {b name q n l} (h : Links b name q n l) : ∀ {k o}, Forest b l k o → Edges b q n name k o := by
  induction h with
  | nil => intro k o f; cases f; exact .nil
  | cons inside read _ ih => intro k o f; cases f with | cons node rest => exact .cons inside read node (ih rest)

abbrev Work := List (Nat × ByteArray)

def edgeStep (b name : ByteArray) (s : Work × Nat) : Result (ForInStep (Work × Nat)) := do
  require (decide (findZero b s.snd b.size < b.size)) "unterminated edge in export trie"
  let x ← getUnsigned 64 b (findZero b s.snd b.size + 1)
  require (decide (x.fst < b.size)) "export trie refers past its end"
  pure (ForInStep.yield ((x.fst, name ++ b.extract s.snd (findZero b s.snd b.size)) :: s.fst, x.snd))

theorem edges_read {b name : ByteArray} : ∀ (L : List Nat) (s r : Work × Nat), forIn L s (fun _ s => edgeStep b name s) = .ok r → ∃ l, Links b name s.2 L.length l ∧ r.1 = l.reverse ++ s.1 := by
  intro L
  induction L with
  | nil => intro s r h; cases h; exact ⟨[],.nil,rfl⟩
  | cons x L ih =>
    intro s r h
    rw [List.forIn_cons] at h
    obtain ⟨y,step,h⟩ := bind_ok.mp h
    unfold edgeStep at step
    obtain ⟨_,inside,step⟩ := bind_ok.mp step
    obtain ⟨⟨child,next⟩,read,step⟩ := bind_ok.mp step
    obtain ⟨_,_,step⟩ := bind_ok.mp step
    cases step
    obtain ⟨l,links,same⟩ := ih _ _ h
    refine ⟨_,.cons (by simpa using require_ok.mp inside) read links,?_⟩
    rw [same]; simp

abbrev State := Option (Array Exported) × Work × Std.HashSet Nat × Array Exported

def nodeStep (b : ByteArray) (s : State) : Result (ForInStep State) :=
  match s.snd.fst with
  | (p, name) :: rest => do
    require (!s.snd.snd.fst.contains p) "export trie is not a tree"
    let x ← readTerminal b p name
    match x.fst with
      | some e => do
        let n ← field b x.snd 1
        let r ← forIn (List.range' 0 ((n - 0 + 1 - 1) / 1)) (rest, x.snd + 1) fun _ s => edgeStep b name s
        pure (ForInStep.yield (none, r.fst, s.snd.snd.fst.insert p, s.snd.snd.snd.push e))
      | _ => do
        let n ← field b x.snd 1
        let r ← forIn (List.range' 0 ((n - 0 + 1 - 1) / 1)) (rest, x.snd + 1) fun _ s => edgeStep b name s
        pure (ForInStep.yield (none, r.fst, s.snd.snd.fst.insert p, s.snd.snd.snd))
  | _ => pure (ForInStep.done (some s.snd.snd.snd, s.snd.fst, s.snd.snd.fst, s.snd.snd.snd))

theorem nodes_read {b : ByteArray} : ∀ (L : List Nat) (s r : State), s.1 = none → forIn L s (fun _ s => nodeStep b s) = .ok r → ∀ found, r.1 = some found →
    ∃ k outs, Forest b s.2.1 k outs ∧ found.toList.Perm (s.2.2.2.toList ++ outs) := by
  intro L
  induction L with
  | nil => intro s r none_ h found e; cases h; rw [none_] at e; cases e
  | cons x L ih =>
    intro s r none_ h found e
    rw [List.forIn_cons] at h
    obtain ⟨y,step,h⟩ := bind_ok.mp h
    obtain ⟨o,work,seen,out⟩ := s
    unfold nodeStep at step
    dsimp only at step none_ ⊢
    cases work with
    | nil => cases step; cases h; cases e; exact ⟨0,[],.nil,by simp⟩
    | cons w rest =>
      obtain ⟨p,name⟩ := w
      dsimp only at step
      obtain ⟨_,_,step⟩ := bind_ok.mp step
      obtain ⟨⟨f,start⟩,term,step⟩ := bind_ok.mp step
      dsimp only at step
      -- Both cases go on alike.
      have both : ∃ n r', field b start 1 = .ok n ∧ forIn (List.range' 0 ((n - 0 + 1 - 1) / 1)) (rest, start + 1) (fun _ s => edgeStep b name s) = .ok r' ∧
          y = .yield (none,r'.1,seen.insert p,out ++ f.toArray) := by
        cases f with
        | none =>
          obtain ⟨n,count,step⟩ := bind_ok.mp step
          obtain ⟨r',edges,step⟩ := bind_ok.mp step
          cases step; exact ⟨n,r',count,edges,by simp⟩
        | some e =>
          obtain ⟨n,count,step⟩ := bind_ok.mp step
          obtain ⟨r',edges,step⟩ := bind_ok.mp step
          cases step; exact ⟨n,r',count,edges,by simp⟩
      obtain ⟨n,r',count,edges,rfl⟩ := both
      obtain ⟨k,outs,forest,same⟩ := ih _ _ rfl h found e
      obtain ⟨l,links,r_⟩ := edges_read _ _ _ edges
      dsimp only at forest same links r_
      rw [r_] at forest
      obtain ⟨k1,k2,o1,o2,a,c,rfl,rfl⟩ := forest.split
      obtain ⟨o',a,turned⟩ := a.turned
      have edges := links.edges a
      rw [List.length_range',show (n-0+1-1)/1 = n by omega] at edges
      refine ⟨_,_,.cons (.mk term count edges) c,same.trans ?_⟩
      rw [Array.toList_append,List.append_assoc]
      refine List.Perm.append_left _ ?_
      cases f with
      | none => simpa using turned.append_right o2
      | some e => simpa using turned.append_right o2

/-- What the Lean linker reads from a trie are the exports of its tree, in another order. -/
theorem trie_ok {b : ByteArray} {found : Array Exported} (ok : readTrie b = .ok found) (some_ : b.size ≠ 0) : ∃ k outs, Node b 0 .empty k outs ∧ found.toList.Perm outs := by
  unfold readTrie at ok
  rw [show b.isEmpty = false by simpa [ByteArray.isEmpty] using some_] at ok
  simp only [Bool.false_eq_true,ite_false,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at ok
  obtain ⟨r,run,ok⟩ := bind_ok.mp ok
  have run : forIn (List.range' 0 ((b.size + 1 - 0 + 1 - 1) / 1)) ((none, [(0, ByteArray.empty)], ∅, #[]) : State) (fun _ s => nodeStep b s) = .ok r := run
  cases e : r.1 with
  | none => rw [e] at ok; cases ok
  | some f =>
    rw [e] at ok
    cases ok
    obtain ⟨k,outs,forest,same⟩ := nodes_read _ _ _ rfl run found e
    cases forest with
    | cons node rest =>
      cases rest
      exact ⟨_,_,node,by simpa using same⟩

#print axioms trie_ok
end MachoLink.Bald
