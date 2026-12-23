import MachoTrieRead

/-! Where Bald puts the nodes of an export trie, and what the reference reads there. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (uleb Holds holds_append file)
open MachoLink.Tables.Trie (leafBytes visit walk names)
open MachoOctets (octet octets step next_some next_none)
open MachoTrieWrite MachoTrieNodes MachoTrieSizes MachoTrieRead
open bald_macho_trie_node (Terminal Node)
namespace MachoTrieLayout
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The edges of a node, or none if it does not exist. -/
def below (nodes : List Node) (i : Nat) : List Edge := (nodes[i]?.map (·.edges.val)).getD []

def leaf (nodes : List Node) (i : Nat) : Option (List UInt8) := (nodes[i]?.bind (·.terminal)).map payload

/-- The bytes of node `i` when the nodes are at `ps`. -/
def nodeBytes (nodes : List Node) (ps : List Std.Usize) (i : Nat) : List UInt8 :=
  bytes false (leaf nodes i) (placed ps (below nodes i))

/-- The nodes of `order` follow each other from `start` to `stop`. -/
def Laid (nodes : List Node) (ps : List Std.Usize) : List Std.Usize → Nat → Nat → Prop
  | [], start, stop => stop = start
  | i :: r, start, stop => spot ps i.val = start ∧ Laid nodes ps r (start + (nodeBytes nodes ps i.val).length) stop

/-- Every node of `order` comes once, after the nodes below it. -/
def Ordered (nodes : List Node) : List Std.Usize → List Std.Usize → Prop
  | _, [] => True
  | done, i :: r => i.val < nodes.length ∧ i ∉ done ∧ (∀ e ∈ below nodes i.val, e.2 ∈ done) ∧ Ordered nodes (i :: done) r

/-- Enough room for a node wherever the nodes below it are. -/
def bound (nodes : List Node) (i : Nat) : Nat :=
  (leafBytes (leaf nodes i)).length + 1 + ((below nodes i).map fun e => e.1.val.length + 11).sum

private theorem uleb_short {n : Nat} (h : n < 2 ^ 64) : (uleb n).length ≤ 10 := by
  have := (MachoLink.Tables.spare_fits h).2
  simp only [uleb,CoreLink.padded_length]; omega

theorem spot_small (ps : List Std.Usize) (i : Nat) : spot ps i < 2 ^ 64 := by
  unfold spot
  cases ps[i]? with
  | none => simp
  | some p => simp only [Option.map_some,Option.getD_some]; rw [← wide64]; exact (UScalar.cast .U64 p).hBounds

theorem nodeBytes_short (nodes : List Node) (ps : List Std.Usize) (i : Nat) :
    (nodeBytes nodes ps i).length ≤ bound nodes i := by
  simp only [nodeBytes,bound,bytes,List.length_append,List.length_singleton,labels_length]
  have : ∀ l : List Edge, (l.map fun e => e.1.val.length + 1).sum + (l.map fun e => (place false (spot ps e.2.val)).length).sum ≤
      (l.map fun e => e.1.val.length + 11).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e r ih =>
      have := uleb_short (spot_small ps e.2.val)
      simp only [place,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons] at ih ⊢; omega
  have := this (below nodes i)
  omega

theorem node_run {nodes : Slice Node} {i : Std.Usize} (h : i.val < nodes.val.length) :
    ∃ n, Slice.index_usize nodes i = ok n ∧ below nodes.val i.val = n.edges.val ∧ leaf nodes.val i.val = n.terminal.map payload := by
  obtain ⟨n,run,e⟩ := Straight.result (Slice.index_usize_spec nodes i (by simpa using h))
  refine ⟨n,run,?_,?_⟩ <;> simp [below,leaf,e,h]

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

private theorem node_size {nodes : Slice Node} {i : Std.Usize} {ps : Slice Std.Usize} (h : i.val < nodes.val.length)
    (real : ∀ e ∈ below nodes.val i.val, e.2.val < ps.val.length) (fit : bound nodes.val i.val ≤ Std.Usize.max) :
    ∃ z, bald_macho_trie_node.node_size nodes i ps = ok z ∧ z.val = (nodeBytes nodes.val ps.val i.val).length := by
  obtain ⟨n,run,b,t⟩ := node_run h
  have short := nodeBytes_short nodes.val ps.val i.val
  simp only [nodeBytes,b,t] at short ⊢
  rw [b] at real
  rw [← deref_val] at short real ⊢
  obtain ⟨x,y,x1,y1,sum,_⟩ := sizes n.terminal (alloc.vec.Vec.deref n.edges) ps real (by omega)
  obtain ⟨z,z1,z2,z3⟩ := sum_fits sum (by omega)
  refine ⟨z,?_,z1⟩
  unfold bald_macho_trie_node.node_size
  first
    | (simp only [run,bind_ok,x1,y1,z2]; done)
    | simp only [run,bind_ok,x1,y1,z3,lift]

theorem spot_set {ps : List Std.Usize} {i : Nat} {p : Std.Usize} (h : i < ps.length) (j : Nat) :
    spot (ps.set i p) j = if j = i then p.val else spot ps j := by
  unfold spot
  rw [List.getElem?_set]
  split
  · rename_i e; subst e; simp [h]
  · rename_i e; rw [ite_eq_right (Ne.symm e)]

theorem same_bytes {nodes : List Node} {ps qs : List Std.Usize} {i : Nat}
    (h : ∀ e ∈ below nodes i, spot ps e.2.val = spot qs e.2.val) : nodeBytes nodes ps i = nodeBytes nodes qs i := by
  have : placed ps (below nodes i) = placed qs (below nodes i) := by
    apply List.map_congr_left
    intro e m; rw [h e m]
  rw [nodeBytes,nodeBytes,this]

private theorem lay_loop (nodes : Slice Node) (s : Slice Std.Usize) : ∀ (rest done : List Std.Usize) (n : Nat)
    (ps : Slice Std.Usize) (at_ : Std.Usize), s.val.drop n = rest → Ordered nodes.val done rest →
    ps.val.length = nodes.val.length → at_.val + (rest.map fun i => bound nodes.val i.val).sum ≤ Std.Usize.max →
    (∀ i ∈ done, i.val < nodes.val.length) →
    ∃ stop qs, bald_macho_trie_node.lay_out_loop ⟨s,n⟩ nodes ps at_ = ok (stop,qs) ∧ qs.val.length = nodes.val.length ∧
      Laid nodes.val qs.val rest at_.val stop.val ∧ ∀ j, (∀ i ∈ rest, i.val ≠ j) → spot qs.val j = spot ps.val j
  | [], done, n, ps, at_, h, _, long, _, _ => by
    refine ⟨at_,ps,?_,long,rfl,fun _ _ => rfl⟩
    rw [bald_macho_trie_node.lay_out_loop,loop.eq_def]
    simp only [bald_macho_trie_node.lay_out_loop.body,next_none h,bind_ok,uncurry_apply_pair]
  | i :: rest, done, n, ps, at_, h, ⟨exists_,new,kids,later⟩, long, fit, old => by
    have ⟨next,drop⟩ := next_some h
    simp only [List.map_cons,List.sum_cons] at fit
    obtain ⟨p1,up,is⟩ := Straight.result (Slice.update_spec ps i at_ (by simpa [long] using exists_))
    have is : p1.val = ps.val.set i.val at_ := by rw [is]; simp
    have long1 : p1.val.length = nodes.val.length := by rw [is]; simpa using long
    obtain ⟨z,z1,z2⟩ := node_size (ps := p1) exists_ (fun e m => by rw [long1]; exact old _ (kids e m)) (by omega)
    have small := nodeBytes_short nodes.val p1.val i.val
    obtain ⟨e,e1,e2,e3⟩ := sum_fits (x := at_) (y := z) rfl (by omega)
    obtain ⟨stop,qs,run,len,laid,same⟩ := lay_loop nodes s rest (i :: done) (n+1) p1 e drop later long1 (by omega)
      (by intro j m; rcases List.mem_cons.mp m with rfl | m; exact exists_; exact old j m)
    have fresh : ∀ (r d : List Std.Usize), Ordered nodes.val d r → ∀ x ∈ d, x ∉ r := by
      intro r
      induction r with
      | nil => intro d _ x _; simp
      | cons a r ih =>
        intro d o x m mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact o.2.1 m
        · exact ih _ o.2.2.2 x (List.mem_cons_of_mem _ m) mem
    have apart : ∀ x ∈ i :: done, ∀ j ∈ rest, j.val ≠ x.val := by
      intro x m j mem e
      have : j = x := UScalar.eq_of_val_eq e
      subst this; exact fresh _ _ later j m mem
    have here : spot qs.val i.val = at_.val := by
      rw [same _ (apart i (List.mem_cons_self ..)),is,spot_set (by omega)]; simp
    have bytes_ : nodeBytes nodes.val qs.val i.val = nodeBytes nodes.val p1.val i.val :=
      same_bytes fun e m => same _ (apart _ (List.mem_cons_of_mem _ (kids e m)))
    refine ⟨stop,qs,?_,len,⟨here,?_⟩,?_⟩
    · rw [bald_macho_trie_node.lay_out_loop,loop.eq_def]
      unfold bald_macho_trie_node.lay_out_loop at run
      first
        | simpa only [bald_macho_trie_node.lay_out_loop.body,next,bind_ok,uncurry_apply_pair,up,z1,e2] using run
        | simpa only [bald_macho_trie_node.lay_out_loop.body,next,bind_ok,uncurry_apply_pair,up,z1,lift,e3] using run
    · rw [bytes_,← z2,← e1]; exact laid
    · intro j far
      rw [same j (fun x m => far x (List.mem_cons_of_mem _ m)),is,spot_set (by omega),
        ite_eq_right (Ne.symm (far i (List.mem_cons_self ..)))]

/-- `lay_out` puts each node after the one before, and each at the position that the nodes above it hold. -/
theorem lay_out {nodes : Slice Node} {order ps : Slice Std.Usize} {start : Std.Usize}
    (ordered : Ordered nodes.val [] order.val) (long : ps.val.length = nodes.val.length)
    (fit : start.val + (order.val.map fun i => bound nodes.val i.val).sum ≤ Std.Usize.max) :
    ∃ stop qs, bald_macho_trie_node.lay_out nodes order ps start = ok (stop,qs) ∧ qs.val.length = nodes.val.length ∧
      Laid nodes.val qs.val order.val start.val stop.val := by
  obtain ⟨stop,qs,run,len,laid,_⟩ := lay_loop nodes order order.val [] 0 ps start rfl ordered long fit (by simp)
  exact ⟨stop,qs,by simpa [bald_macho_trie_node.lay_out,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run,len,laid⟩

private theorem put_loop (nodes : Slice Node) (ps s : Slice Std.Usize) : ∀ (rest : List Std.Usize) (n : Nat)
    (out r : Slice Std.U8) (at_ q : Std.Usize), s.val.drop n = rest → at_.val ≤ out.val.length →
    bald_macho_trie_node.put_nodes_loop ⟨s,n⟩ out nodes ps at_ = ok (q,r) →
    Wrote out.val r.val at_.val q.val (rest.flatMap fun i => nodeBytes nodes.val ps.val i.val)
  | [], n, out, r, at_, q, h, room, run => by
    rw [bald_macho_trie_node.put_nodes_loop,loop.eq_def] at run
    simp only [bald_macho_trie_node.put_nodes_loop.body,next_none h,bind_ok,uncurry_apply_pair] at run
    obtain ⟨rfl,rfl⟩ : at_ = q ∧ out = r := by simpa using run
    exact .none _ _ room
  | i :: rest, n, out, r, at_, q, h, room, run => by
    have ⟨next,later⟩ := next_some h
    rw [bald_macho_trie_node.put_nodes_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change bald_macho_trie_node.put_nodes_loop.body nodes ps ⟨s,n⟩ out at_ = _ at turn
    simp only [bald_macho_trie_node.put_nodes_loop.body,next,bind_ok,uncurry_apply_pair] at turn
    obtain ⟨⟨a,o⟩,h1,turn⟩ := step turn
    obtain rfl : .cont (⟨s,n+1⟩,o,a) = c := by simpa using turn
    unfold bald_macho_trie_node.put_one at h1
    obtain ⟨x,h0,h1⟩ := step h1
    have less : i.val < nodes.val.length := by
      by_contra g
      have : nodes.val[i.val]? = none := List.getElem?_eq_none (Nat.not_lt.mp g)
      simp [Slice.index_usize,this] at h0
    obtain ⟨y,run',b,t⟩ := node_run less
    obtain rfl : y = x := by rw [run'] at h0; simpa using h0
    have w1 := put_node h1
    have w2 := put_loop nodes ps s rest (n+1) o r a q later (by rw [w1.same]; exact w1.room) run
    have := w1.trans w2
    rw [List.flatMap_cons,nodeBytes,b,t]
    rw [deref_val] at this
    exact this

/-- `put_nodes` writes the nodes one after another. -/
theorem put_nodes {nodes : Slice Node} {ps run_ : Slice Std.Usize} {out r : Slice Std.U8} {q : Std.Usize}
    (run : bald_macho_trie_node.put_nodes out nodes run_ ps = ok (q,r)) :
    Wrote out.val r.val 0 q.val (run_.val.flatMap fun i => nodeBytes nodes.val ps.val i.val) :=
  put_loop nodes ps run_ run_.val 0 out r 0#usize q rfl (Nat.zero_le _)
    (by simpa [bald_macho_trie_node.put_nodes,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run)

#print axioms lay_out
#print axioms put_nodes

end MachoTrieLayout
