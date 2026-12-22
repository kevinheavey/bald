import MachoLinkTables

/-! The export trie. Names that start alike share a path from the root.
Each node holds the export whose name ends there, if any, and the labels
and positions of the nodes below it. -/
namespace MachoLink.Tables
open CoreLink

/-- The nodes under one parent. `edge` is the first of them: the label on
the way there, its export, the nodes below it, and the nodes beside it. -/
inductive Trie where
  | nil
  | edge (label : List UInt8) (leaf : Option (List UInt8)) (below beside : Trie)
  deriving Inhabited

namespace Trie

/-- Each name with its export. `path` leads to the parent. -/
def names (path : List UInt8) : Trie → List (List UInt8 × List UInt8)
  | nil => []
  | edge l t c s => (t.map (path ++ l,·)).toList ++ names (path ++ l) c ++ names path s

/-- Add a name, one byte to an edge. -/
def insert : List UInt8 → List UInt8 → Trie → Result Trie
  | [], _, _ => .error "an exported name is empty"
  | [a], v, nil => .ok (edge [a] (some v) nil nil)
  | a :: x :: r, v, nil => do return edge [a] none (← insert (x :: r) v nil) nil
  | a :: r, v, edge l t c s =>
    if l = [a] then
      match r, t with
      | [], none => .ok (edge l (some v) c s)
      | [], some _ => .error "a name is exported twice"
      | x :: r, t => do return edge l t (← insert (x :: r) v c) s
    else do return edge l t c (← insert (a :: r) v s)
termination_by n _ f => (n.length,f)

/-- Join an edge to the only one below it when no name ends between them. -/
def squeeze : Trie → Trie
  | nil => nil
  | edge l t c s =>
    match t, squeeze c with
    | none, edge m u d nil => edge (l ++ m) u d (squeeze s)
    | t, d => edge l t d (squeeze s)

/-! Layout. A node comes before the nodes below it, and those come in
order. Positions take `w+1` bytes each. -/

def leafBytes : Option (List UInt8) → List UInt8
  | none => uleb 0
  | some l => uleb l.length ++ l

def count : Trie → Nat
  | nil => 0
  | edge _ _ _ s => count s+1

def nodes : Trie → Nat
  | nil => 0
  | edge _ _ c s => nodes c+nodes s+1

def headSize (w : Nat) : Trie → Nat
  | nil => 0
  | edge l _ _ s => l.length+w+2+headSize w s

def nodeSize (w : Nat) (t : Option (List UInt8)) (c : Trie) : Nat :=
  (leafBytes t).length+1+headSize w c

def size (w : Nat) : Trie → Nat
  | nil => 0
  | edge _ t c s => nodeSize w t c+size w c+size w s

/-- The labels of some nodes, the first of which is at `p`. -/
def heads (w p : Nat) : Trie → List UInt8
  | nil => []
  | edge l t c s => (l ++ [0]) ++ (padded (w+1) p ++ heads w (p+nodeSize w t c+size w c) s)

/-- A node whose first child is at `p`. -/
def node (w p : Nat) (t : Option (List UInt8)) (c : Trie) : List UInt8 :=
  leafBytes t ++ (le 1 (count c) ++ heads w p c)

def body (w p : Nat) : Trie → List UInt8
  | nil => []
  | edge _ t c s =>
    let q := p+nodeSize w t c
    node w q t c ++ (body w q c ++ body w (q+size w c) s)

/-- What the format can hold: labels without NUL, at most 255 children,
and no empty export. -/
def sound : Trie → Bool
  | nil => true
  | edge l t c s => l.all (· != 0) && count c < 256 && t != some [] && sound c && sound s

def write (f : Trie) : Result ByteArray := do
  let whole := fun w => nodeSize w none f+size w f
  let some w := (List.range 5).find? fun w => whole w < 128^(w+1) | .error "the export trie is too large"
  require (count f < 256 && sound f) "the export trie has a node that cannot be stored"
  return file (node w (nodeSize w none f) none f ++ body w (nodeSize w none f) f)

/-! Reading -/

/-- The labels of a node's children, as the path to each and its position. -/
def children (b : ByteArray) (path : List UInt8) : Nat → Nat → Result (List (List UInt8 × Nat))
  | 0, _ => .ok []
  | k+1, p => do
    let (l,q) ← readName b p
    let (child,q) ← readUleb b q
    return (path ++ l,child) :: (← children b path k q)

/-- A node's own export, and its children. -/
def visit (b : ByteArray) (path : List UInt8) (p : Nat) :
    Result (Option (List UInt8 × ByteArray) × List (List UInt8 × Nat)) := do
  let (n,q) ← readUleb b p
  let leaf ← slice b q n
  let k ← field b (q+n) 1
  let below ← children b path k (q+n+1)
  return (if n = 0 then none else some (path,leaf),below)

/-- Visit nodes in order. A file has fewer nodes than bytes, so running
out of `fuel` means that nodes lead back to each other. -/
def walk (b : ByteArray) : Nat → List (List UInt8 × Nat) → List (List UInt8 × ByteArray) →
    Result (List (List UInt8 × ByteArray))
  | _, [], found => .ok found.reverse
  | 0, _, _ => .error "the export trie visits too many nodes"
  | fuel+1, (path,p) :: r, found => do
    let (here,below) ← visit b path p
    walk b fuel (below ++ r) (here.toList ++ found)

def read (b : ByteArray) : Result (List (List UInt8 × ByteArray)) :=
  walk b (b.size+1) [([],0)] []

/-! Proofs -/

theorem names_insert {n v f g} (h : insert n v f = .ok g) (path : List UInt8) :
    (names path g).Perm ((path ++ n,v) :: names path f) := by
  induction n, v, f using insert.induct generalizing g path with
  | case1 => simp [insert] at h
  | case2 a v => simp only [insert,Except.ok.injEq] at h; subst h; simp [names]
  | case3 a x r v ih =>
    simp only [insert,bind_ok,pure_ok] at h
    obtain ⟨d,hd,rfl⟩ := h
    simpa [names] using ih hd (path ++ [a])
  | case4 a v c s => simp only [insert,ite_true,Except.ok.injEq] at h; subst h; simp [names]
  | case5 a v c s w => simp [insert] at h
  | case6 a v c s x r t ih =>
    simp only [insert,ite_true,bind_ok,pure_ok] at h
    obtain ⟨d,hd,rfl⟩ := h
    have := ih hd (path ++ [a])
    simp only [names,List.append_assoc,List.cons_append,List.nil_append] at this ⊢
    refine ((this.append_right _).append_left _).trans ?_
    exact List.perm_middle
  | case7 a r v l t c s ne ih =>
    unfold insert at h
    simp only [ne,ite_false,bind_ok,pure_ok] at h
    obtain ⟨d,hd,rfl⟩ := h
    simp only [names]
    exact ((ih hd path).append_left _).trans List.perm_middle

theorem names_squeeze : ∀ (f : Trie) (path), names path (squeeze f) = names path f
  | nil, _ => rfl
  | edge l t c s, path => by
    have below := names_squeeze c (path ++ l)
    have beside := names_squeeze s path
    unfold squeeze
    split
    · next m u d e =>
      rw [e] at below
      simp only [names,List.append_nil,List.append_assoc] at below
      simp [names,beside,← below]
    · simp [names,beside,below]

theorem heads_length (w : Nat) : ∀ (f : Trie) (p), (heads w p f).length = headSize w f
  | nil, _ => rfl
  | edge l t c s, p => by simp [heads,headSize,heads_length w s]; omega

theorem node_length : (node w p t c).length = nodeSize w t c := by
  simp [node,nodeSize,heads_length]; omega

theorem body_length (w : Nat) : ∀ (f : Trie) (p), (body w p f).length = size w f
  | nil, _ => rfl
  | edge l t c s, p => by simp [body,size,node_length,body_length w c,body_length w s]; omega

theorem nodes_le (w : Nat) : ∀ f : Trie, nodes f ≤ size w f
  | nil => Nat.le_refl _
  | edge l t c s => by
    have := nodes_le w c; have := nodes_le w s; simp only [nodes,size,nodeSize]; omega

/-- What a parent's labels lead to when the first child is at `p`. -/
def targets (w : Nat) (path : List UInt8) (p : Nat) : Trie → List (List UInt8 × Nat)
  | nil => []
  | edge l t c s => (path ++ l,p) :: targets w path (p+nodeSize w t c+size w c) s

theorem children_heads (small : w < 5) (path : List UInt8) : ∀ (f : Trie) {q p}, sound f →
    p+size w f < 128^(w+1) → Holds b q (heads w p f) →
    children b path (count f) q = .ok (targets w path p f)
  | nil, _, _, _, _, _ => rfl
  | edge l t c s, q, p, ok, fit, h => by
    simp only [sound,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at ok
    simp only [size] at fit
    have ⟨name,h⟩ := holds_append.mp h
    have ⟨pos,h⟩ := holds_append.mp h
    have less : 128^(w+1) ≤ 128^5 := Nat.pow_le_pow_right (by omega) (by omega)
    have next := readUleb_padded pos (by omega) (by omega) (by omega) (by omega)
    simp only [List.length_append,List.length_singleton,padded_length,← Nat.add_assoc] at next h
    have rest := children_heads small path s ok.2 (by omega) h
    simp only [count,children,readName_holds name ok.1.1.1.1,bind_ok,pure_ok,targets]
    exact ⟨_,rfl,_,next,_,rest,by simp⟩

theorem visit_node (small : w < 5) (path : List UInt8) (ok : sound c) (many : count c < 256)
    (leaf : t ≠ some []) (fit : p+size w c < 128^(w+1)) (short : (leafBytes t).length < 2^64)
    (h : Holds b q (node w p t c)) :
    visit b path q = .ok (t.map fun l => (path,file l),targets w path p c) := by
  have ⟨a,h⟩ := holds_append.mp h
  have ⟨k,h⟩ := holds_append.mp h
  have k := field_le k (by simpa using many)
  simp only [le_length] at h
  have kids := children_heads small path c ok fit h
  cases t with
  | none =>
    have n := readUleb_uleb a (by omega)
    have e : (leafBytes none).length = (uleb 0).length := rfl
    have s := slice_holds (b := b) (p := q+(uleb 0).length) (l := []) (by simpa [Holds,e] using a.end)
    simp only [visit,n,bind_ok,pure_ok]
    exact ⟨_,rfl,_,s,_,by simpa [e] using k,_,by simpa [e] using kids,by simp⟩
  | some l =>
    have ⟨a,s⟩ := holds_append.mp a
    simp only [leafBytes,List.length_append] at k kids short
    have n := readUleb_uleb a (by omega)
    have : l.length ≠ 0 := by simpa using leaf
    simp only [visit,n,bind_ok,pure_ok]
    refine ⟨_,rfl,_,slice_holds s,_,by simpa [Nat.add_assoc] using k,_,by simpa [Nat.add_assoc] using kids,?_⟩
    simp [this]

theorem walk_body (small : w < 5) : ∀ (f : Trie) {p path k r found}, sound f →
    p+size w f < 128^(w+1) → Holds b p (body w p f) →
    walk b (nodes f+k) (targets w path p f ++ r) found =
      walk b k r (((names path f).map fun x => (x.1,file x.2)).reverse ++ found)
  | nil, p, path, k, r, found, _, _, _ => by simp [nodes,targets,names]
  | edge l t c s, p, path, k, r, found, ok, fit, h => by
    simp only [sound,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    simp only [size] at fit
    have less : 128^(w+1) ≤ 128^5 := Nat.pow_le_pow_right (by omega) (by omega)
    have ⟨a,h⟩ := holds_append.mp h
    have ⟨d,h⟩ := holds_append.mp h
    rw [node_length] at d h
    rw [body_length] at h
    have here := visit_node small (path ++ l) ok.1.2 ok.1.1.1.2 ok.1.1.2 (by omega)
      (by simp only [nodeSize] at fit; omega) a
    have below := walk_body small c (path := path ++ l) (k := nodes s+k)
      (r := targets w path (p+nodeSize w t c+size w c) s ++ r)
      (found := (t.map fun l' => (path ++ l,file l')).toList ++ found) ok.1.2 (by omega) d
    have beside := walk_body small s (path := path) (k := k) (r := r)
      (found := ((names (path ++ l) c).map fun x => (x.1,file x.2)).reverse ++
        ((t.map fun l' => (path ++ l,file l')).toList ++ found)) ok.2 (by omega) h
    rw [show nodes (edge l t c s)+k = (nodes c+(nodes s+k))+1 by simp only [nodes]; omega]
    simp only [targets,List.cons_append,walk,here,bind,Except.bind]
    rw [below,beside]
    cases t <;> simp [names]

theorem read_write (h : write f = .ok b) :
    read b = .ok ((names [] f).map fun x => (x.1,file x.2)) := by
  simp only [write] at h
  split at h
  · next w found =>
    simp only [bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,⟨many,ok⟩,rfl⟩ := h
    have small := List.mem_of_find?_eq_some found
    have fit := List.find?_some found
    simp only [List.mem_range,decide_eq_true_eq] at small fit
    have all := holds_file (node w (nodeSize w none f) none f ++ body w (nodeSize w none f) f)
    have ⟨root,rest⟩ := holds_append.mp all
    rw [node_length,Nat.zero_add] at rest
    have here := visit_node small [] ok many (by simp) fit (by decide) root
    have few := nodes_le w f
    simp only [read,file_size,List.length_append,node_length,body_length,walk,here,bind,
      Except.bind,Option.map_none,Option.toList_none,List.append_nil]
    obtain ⟨k,e⟩ : ∃ k, nodeSize w none f+size w f = nodes f+k := ⟨_,(Nat.add_sub_of_le (by omega)).symm⟩
    have := walk_body small f (path := []) (k := k) (r := []) (found := []) ok fit rest
    rw [List.append_nil] at this
    rw [e,this]
    cases k <;> simp [walk]
  · simp at h

end Trie
end MachoLink.Tables
