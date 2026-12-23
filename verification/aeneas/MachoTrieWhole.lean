import MachoTrieLayout

/-! A whole export trie of Bald's, as the reference reads it. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (Trie Holds holds_append file)
open MachoLink.Tables.Trie (leafBytes visit walk names)
open MachoOctets (octet octets)
open MachoTrieNodes MachoTrieSizes MachoTrieRead MachoTrieLayout
open bald_macho_trie_node (Node)
namespace MachoTrieWhole
set_option linter.unusedSimpArgs false

/-- The nodes that `edges` lead to make up the trie `f` of the reference. -/
def Tree (nodes : List Node) : Trie → List Edge → Prop
  | .nil, edges => edges = []
  | .edge _ _ _ _, [] => False
  | .edge l t c s, e :: r =>
    l = octets e.1.val ∧ t = leaf nodes e.2.val ∧ Tree nodes c (below nodes e.2.val) ∧ Tree nodes s r

/-- What the format can hold: labels without NUL and at most 255 nodes below. -/
def Fits (nodes : List Node) (i : Nat) : Prop :=
  (below nodes i).length < 256 ∧ ∀ e ∈ below nodes i, ∀ c ∈ octets e.1.val, c ≠ 0

theorem leaf_some (nodes : List Node) (i : Nat) : leaf nodes i ≠ some [] := by
  unfold leaf
  cases nodes[i]?.bind (·.terminal) with
  | none => simp
  | some t =>
    simp only [Option.map_some,ne_eq,Option.some.injEq,payload,List.append_eq_nil_iff,not_and]
    intro h
    simp [MachoLink.Tables.uleb,CoreLink.padded] at h
    cases k : MachoLink.Tables.spare t.flags.val <;> rw [k] at h <;> simp [CoreLink.padded] at h

theorem visited {b : ByteArray} {nodes : List Node} {ps : List Std.Usize} {i q : Nat} {wide : Bool} (path : List UInt8)
    (fits : Fits nodes i) (narrow : wide → ∀ e ∈ below nodes i, spot ps e.2.val < 2 ^ 35) (small : b.size < 2 ^ 64)
    (h : Holds b q (bytes wide (leaf nodes i) (placed ps (below nodes i)))) :
    visit b path q = .ok ((leaf nodes i).map fun l => (path,file l),
      (below nodes i).map fun e => (path ++ octets e.1.val,spot ps e.2.val)) := by
  have long := h.end
  simp only [bytes,List.length_append] at long
  have := node_reads path (l := placed ps (below nodes i)) (fun x m => by
      obtain ⟨e,k,rfl⟩ := List.mem_map.mp m
      exact ⟨fits.2 e k,spot_small ..,fun w => narrow w e k⟩)
    (by simpa [placed] using fits.1) (leaf_some nodes i) (by omega) h
  rw [this]; simp [placed]

theorem walk_tree {b : ByteArray} {nodes : List Node} {ps order : List Std.Usize} (small : b.size < 2 ^ 64)
    (all : ∀ i ∈ order, Holds b (spot ps i.val) (nodeBytes nodes ps i.val) ∧ Fits nodes i.val ∧
      ∀ e ∈ below nodes i.val, e.2 ∈ order) :
    ∀ (f : Trie) (edges : List Edge) (path : List UInt8) (k : Nat) (r found), Tree nodes f edges → (∀ e ∈ edges, e.2 ∈ order) →
      walk b (f.nodes + k) ((edges.map fun e => (path ++ octets e.1.val,spot ps e.2.val)) ++ r) found =
        walk b k r (((names path f).map fun x => (x.1,file x.2)).reverse ++ found)
  | .nil, edges, path, k, r, found, tree, _ => by
    obtain rfl : edges = [] := tree
    simp [Trie.nodes,names]
  | .edge l t c s, [], _, _, _, _, tree, _ => tree.elim
  | .edge l t c s, e :: es, path, k, r, found, ⟨hl,ht,hc,hs⟩, known => by
    have ⟨holds,fits,kids⟩ := all _ (known e (List.mem_cons_self ..))
    have here := visited (wide := false) (path ++ l) fits (by simp) small holds
    have down := walk_tree small all c _ (path ++ l) (s.nodes + k)
      ((es.map fun e => (path ++ octets e.1.val,spot ps e.2.val)) ++ r)
      ((t.map fun l' => (path ++ l,file l')).toList ++ found) hc kids
    have beside := walk_tree small all s es path k r
      (((names (path ++ l) c).map fun x => (x.1,file x.2)).reverse ++ ((t.map fun l' => (path ++ l,file l')).toList ++ found))
      hs (fun e m => known e (List.mem_cons_of_mem _ m))
    rw [show (Trie.edge l t c s).nodes + k = (c.nodes + (s.nodes + k)) + 1 by simp only [Trie.nodes]; omega]
    rw [← ht] at here
    simp only [List.map_cons,List.cons_append,walk,← hl,here,Bind.bind,Except.bind]
    rw [down,beside]
    cases t <;> simp [names]

theorem holds_each {b : ByteArray} {nodes : List Node} {ps : List Std.Usize} : ∀ (order : List Std.Usize) {start stop : Nat},
    Laid nodes ps order start stop → Holds b start (order.flatMap fun i => nodeBytes nodes ps i.val) →
    ∀ i ∈ order, Holds b (spot ps i.val) (nodeBytes nodes ps i.val)
  | [], _, _, _, _, i, m => by simp at m
  | a :: r, start, stop, ⟨here,laid⟩, h, i, m => by
    rw [List.flatMap_cons] at h
    have ⟨h1,h2⟩ := holds_append.mp h
    rcases List.mem_cons.mp m with rfl | m
    · rw [here]; exact h1
    · exact holds_each r laid h2 i m

theorem kids_listed {nodes : List Node} : ∀ (order done : List Std.Usize), Ordered nodes done order →
    ∀ i ∈ order, ∀ e ∈ below nodes i.val, e.2 ∈ done ∨ e.2 ∈ order
  | [], _, _, i, m, _, _ => by simp at m
  | a :: r, done, ⟨_,_,kids,later⟩, i, m, e, me => by
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl (kids e me)
    · rcases kids_listed r (a :: done) later i m e me with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (h ▸ List.mem_cons_self ..)
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- The reference reads every name of a trie whose root is at the start and whose other nodes
`put_nodes` wrote where `lay_out` placed them. -/
theorem trie_reads {b : ByteArray} {nodes : List Node} {ps order : List Std.Usize} {start stop : Nat} {wide : Bool} {f : Trie}
    (ordered : Ordered nodes [] order) (laid : Laid nodes ps order start stop)
    (tree : Tree nodes f (below nodes 0)) (top : ∀ e ∈ below nodes 0, e.2 ∈ order) (few : f.nodes ≤ order.length)
    (fits : Fits nodes 0 ∧ ∀ i ∈ order, Fits nodes i.val) (small : b.size < 2 ^ 64) (narrow : wide → b.size < 2 ^ 35)
    (root : Holds b 0 (bytes wide (leaf nodes 0) (placed ps (below nodes 0))))
    (rest : Holds b start (order.flatMap fun i => nodeBytes nodes ps i.val)) :
    Trie.read b = .ok ((((leaf nodes 0).map fun l => (([] : List UInt8),l)).toList ++ names [] f).map fun (x : List UInt8 × List UInt8) => (x.1,file x.2)) := by
  have each := holds_each order laid rest
  have all : ∀ i ∈ order, Holds b (spot ps i.val) (nodeBytes nodes ps i.val) ∧ Fits nodes i.val ∧
      ∀ e ∈ below nodes i.val, e.2 ∈ order := fun i m =>
    ⟨each i m,fits.2 i m,fun e me => (kids_listed order [] ordered i m e me).resolve_left (by simp)⟩
  have here := visited [] fits.1 (fun w e m => Nat.lt_of_le_of_lt (each _ (top e m)).start (narrow w)) small root
  have room : order.length ≤ b.size := by
    have := rest.end
    have : order.length ≤ (order.flatMap fun i => nodeBytes nodes ps i.val).length := by
      generalize order = l
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,nodeBytes,bytes,List.length_singleton] at ih ⊢; omega
    omega
  obtain ⟨k,e⟩ : ∃ k, b.size = f.nodes + k := ⟨_,(Nat.add_sub_of_le (Nat.le_trans few room)).symm⟩
  have down := walk_tree small all f _ [] k [] ((leaf nodes 0).map fun l => ([],file l)).toList tree top
  simp only [Trie.read,walk,here,Bind.bind,Except.bind,List.append_nil,List.nil_append] at down ⊢
  rw [e,down]
  cases leaf nodes 0 <;> cases k <;> simp [walk]

#print axioms trie_reads

end MachoTrieWhole
