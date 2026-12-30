import MachoDylibCombine

/-! A weak library weakens those that only it passes on, and nothing else changes. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
open MachoDylibCombine (step got rounds indexed at_ at_mut pushed useOf)
namespace MachoDylibSpread
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Request `n` is for a library that nobody named, and the one that passes it on. -/
def Passes (requests : List bald_macho_core.DylibUse) (places : List Std.Usize) (parent child : Nat) : Prop :=
  ∃ n r p, n < places.length ∧ requests[n]? = some r ∧ r.autolinked = true ∧ r.reexport_parent = some p ∧
    (places[p.val]?).map (·.val) = some parent ∧ (places[n]?).map (·.val) = some child

/-- What such steps lead to from the weak libraries. -/
inductive Weakened (requests : List bald_macho_core.DylibUse) (places : List Std.Usize) (uses : List bald_macho_core.DylibUse) : Nat → Prop where
  | own {k u} (h : uses[k]? = some u) (weak : u.weak = true) : Weakened requests places uses k
  | passed {p k} (h : Weakened requests places uses p) (edge : Passes requests places p k) : Weakened requests places uses k

def weakAs (x : bald_macho_core.DylibUse) (w : Bool) : bald_macho_core.DylibUse := { x with weak := w }

/-- Apart from weakness, two lists of uses are the same. -/
def Alike (a b : List bald_macho_core.DylibUse) : Prop :=
  a.length = b.length ∧ ∀ (k : Nat) x y, a[k]? = some x → b[k]? = some y → weakAs x y.weak = y ∧ (x.weak = true → y.weak = true)

theorem Alike.refl (a : List bald_macho_core.DylibUse) : Alike a a :=
  ⟨rfl,fun k x y h g => by rw [h] at g; cases g; exact ⟨rfl,id⟩⟩

theorem Alike.weaken {a b : List bald_macho_core.DylibUse} (h : Alike a b) {k : Nat} {u} (at_ : b[k]? = some u) : Alike a (b.set k { u with weak := true }) := by
  refine ⟨by rw [List.length_set]; exact h.1,fun j x y hx hy => ?_⟩
  rw [List.getElem?_set] at hy
  split at hy
  · rename_i e
    subst e
    split at hy
    · cases hy
      have := h.2 k x u hx at_
      refine ⟨?_,fun _ => rfl⟩
      have := this.1
      cases x; cases u; simp_all [weakAs]
    · cases hy
  · exact h.2 j x y hx hy

/-! ## The graph -/

def last : Std.Usize := core.num.Usize.MAX

/-- The edges of each parent are linked from its head, and lead to older ones. `par e` is the parent of edge `e`. -/
structure Graph (requests : List bald_macho_core.DylibUse) (places : List Std.Usize) (heads : List Std.Usize) (edges : List (Std.Usize × Std.Usize)) (par : Nat → Nat) : Prop where
  heads : ∀ p h, heads[p]? = some h → h = last ∨ h.val < edges.length ∧ par h.val = p
  edges : ∀ e c next, edges[e]? = some (c,next) → Passes requests places (par e) c.val ∧ (next = last ∨ next.val < e ∧ par next.val = par e)

theorem edges_loop {requests : Slice bald_macho_core.DylibUse} {places : Slice Std.Usize} {heads : alloc.vec.Vec Std.Usize} {edges : alloc.vec.Vec (Std.Usize × Std.Usize)}
    (blank : ∀ h ∈ heads.val, h = last) (none_ : edges.val = []) {heads' edges'}
    (run : spread_weak_loop0 requests places heads edges 0#usize = ok (heads',edges')) : ∃ par, Graph requests.val places.val heads'.val edges'.val par := by
  unfold spread_weak_loop0 at run
  refine rounds (left := fun x => requests.val.length - x.2.2.val) (keeps := fun x => ∃ par, Graph requests.val places.val x.1.val x.2.1.val par)
    (post := fun r => ∃ par, Graph requests.val places.val r.1.val r.2.val par) ?_ ?_ _ (heads',edges')
    ⟨fun _ => 0,fun p h hh => .inl (blank h (List.mem_of_getElem? hh)),fun e c n h => by simp [none_] at h⟩ run
  · rintro ⟨heads,edges,index⟩ y ⟨par,g⟩ body
    dsimp only at *
    unfold spread_weak_loop0.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i less
    have less : index.val < requests.val.length := by simpa using less
    have top : requests.val.length ≤ Std.Usize.max := requests.property
    split at body
    rotate_left
    · simp at body
    rename_i inside
    have inside : index.val < places.val.length := by simpa using inside
    obtain ⟨u,u_,body⟩ := step body
    have u_ := indexed u_
    obtain ⟨⟨h1,e1⟩,put,body⟩ := step body
    obtain ⟨next,add,body⟩ := step body
    obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize index 1#usize (by change index.val+1 ≤ _; omega)
    have j_ : j.val = index.val+1 := j_
    obtain rfl : j = next := by
      simp only [add',wadd,lift] at add
      exact got add
    obtain rfl : (h1,e1,j) = y := by simpa using body
    refine ⟨?_,by dsimp only; omega⟩
    dsimp only
    have same : ∀ {a : Bool}, (h1,e1) = (heads,edges) → ∃ par, Graph requests.val places.val h1.val e1.val par := fun e => by cases e; exact ⟨par,g⟩
    cases auto : u.autolinked with
    | false => rw [auto] at put; exact same (a := true) (got put).symm
    | true =>
      rw [auto,ite_eq_left rfl] at put
      cases parent : u.reexport_parent with
      | none => rw [parent] at put; exact same (a := true) (got put).symm
      | some q =>
        rw [parent] at put
        dsimp only at put
        split at put
        rotate_left
        · exact same (a := true) (got put).symm
        rename_i known
        have known : q.val < places.val.length := by simpa using known
        obtain ⟨p1,p1_,put⟩ := step put
        have p1_ := indexed p1_
        obtain ⟨c1,c1_,put⟩ := step put
        have c1_ := indexed c1_
        obtain ⟨h0,h0_,put⟩ := step put
        have h0_ := at_ h0_
        obtain ⟨e2,e2_,put⟩ := step put
        have e2_ := pushed e2_
        have here : ∃ h2 : alloc.vec.Vec Std.Usize, ∃ l : Std.Usize, h2.val = heads.val.set p1.val l ∧ l.val = edges.val.length ∧ (h2,e2) = (h1,e1) := by
          have long : (alloc.vec.Vec.len e2).val = edges.val.length+1 := by simp [e2_]
          obtain ⟨l,sub,wsub,l_⟩ := Straight.minusSize (alloc.vec.Vec.len e2) 1#usize (by rw [long]; change 1 ≤ _; omega)
          have l_ : l.val = edges.val.length := by rw [l_,long]; rfl
          first
          | (simp only [sub,bind_ok] at put
             obtain ⟨⟨x,back⟩,m,put⟩ := step put
             exact ⟨back l,l,(at_mut m).2 l,l_,got put⟩)
          | (obtain ⟨⟨x,back⟩,m,put⟩ := step put
             simp only [wsub,lift,bind_ok] at put
             exact ⟨back l,l,(at_mut m).2 l,l_,got put⟩)
        obtain ⟨h2,l,h2_,l_,eq⟩ := here
        obtain ⟨rfl,rfl⟩ : h2 = h1 ∧ e2 = e1 := by simpa using eq
        have pass : Passes requests.val places.val p1.val c1.val := ⟨index.val,u,q,inside,u_,auto,parent,by rw [p1_]; rfl,by rw [c1_]; rfl⟩
        have small : ∀ e c n, edges.val[e]? = some (c,n) → e < edges.val.length := fun e c n h => (List.getElem?_eq_some_iff.mp h).1
        have not_last : l ≠ last := by
          intro e
          have : l.val < Std.Usize.max := by
            have := e2.property; rw [e2_] at this; simp at this; omega
          rw [e] at this
          exact absurd this (by simp [last,core.num.Usize.MAX])
        refine ⟨fun e => if e = edges.val.length then p1.val else par e,fun p h hh => ?_,fun e c n h => ?_⟩
        · rw [h2_,List.getElem?_set] at hh
          rw [e2_,List.length_append]
          split at hh
          · rename_i is
            split at hh
            · cases hh; exact .inr ⟨by rw [l_]; simp,by rw [l_,ite_eq_left rfl]; exact is⟩
            · cases hh
          · rcases g.heads p h hh with e | ⟨a,b⟩
            · exact .inl e
            · exact .inr ⟨by omega,by rw [ite_eq_right (by omega)]; exact b⟩
        · rw [e2_,List.getElem?_append] at h
          split at h
          · rename_i old
            obtain ⟨a,b⟩ := g.edges e c n h
            rw [ite_eq_right (by omega)]
            refine ⟨a,b.imp id fun ⟨x,y⟩ => ⟨x,by rw [ite_eq_right (by omega)]; exact y⟩⟩
          · rename_i new
            have e_ : e = edges.val.length := by
              have := (List.getElem?_eq_some_iff.mp h).1
              simp at this; omega
            subst e_
            simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl⟩ := h
            rw [ite_eq_left rfl]
            refine ⟨pass,?_⟩
            rcases g.heads p1.val h0 h0_ with e | ⟨a,b⟩
            · exact .inl e
            · exact .inr ⟨a,by rw [ite_eq_right (by omega)]; exact b⟩
  · rintro ⟨heads,edges,index⟩ r ⟨par,g⟩ body
    dsimp only at *
    unfold spread_weak_loop0.body at body
    dsimp only at body
    split at body
    · split at body
      · obtain ⟨_,_,body⟩ := step body
        obtain ⟨⟨_,_⟩,_,body⟩ := step body
        obtain ⟨_,_,body⟩ := step body
        simp at body
      · obtain rfl : (heads,edges) = r := by simpa using body
        exact ⟨par,g⟩
    · obtain rfl : (heads,edges) = r := by simpa using body
      exact ⟨par,g⟩

theorem queue_loop {uses : Slice bald_macho_core.DylibUse} {queue : alloc.vec.Vec Std.Usize} (none_ : queue.val = []) {queue'}
    (run : spread_weak_loop1 uses queue 0#usize = ok queue') : ∀ q ∈ queue'.val, ∃ u, uses.val[q.val]? = some u ∧ u.weak = true := by
  unfold spread_weak_loop1 at run
  refine rounds (left := fun x => uses.val.length - x.2.val) (keeps := fun x => ∀ q ∈ x.1.val, ∃ u, uses.val[q.val]? = some u ∧ u.weak = true)
    (post := fun r => ∀ q ∈ r.val, ∃ u, uses.val[q.val]? = some u ∧ u.weak = true) ?_ ?_ _ queue' (by simp [none_]) run
  · rintro ⟨queue,index⟩ y k body
    dsimp only at *
    unfold spread_weak_loop1.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i less
    have less : index.val < uses.val.length := by simpa using less
    have top : uses.val.length ≤ Std.Usize.max := uses.property
    obtain ⟨u,u_,body⟩ := step body
    have u_ := indexed u_
    obtain ⟨q1,put,body⟩ := step body
    obtain ⟨next,add,body⟩ := step body
    obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize index 1#usize (by change index.val+1 ≤ _; omega)
    have j_ : j.val = index.val+1 := j_
    obtain rfl : j = next := by
      simp only [add',wadd,lift] at add
      exact got add
    obtain rfl : (q1,j) = y := by simpa using body
    refine ⟨?_,by dsimp only; omega⟩
    dsimp only
    split at put
    · rename_i weak
      rw [pushed put]
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact k q hq
      · obtain rfl := List.mem_singleton.mp hq; exact ⟨u,u_,weak⟩
    · obtain rfl := got put; exact k
  · rintro ⟨queue,index⟩ r k body
    dsimp only at *
    unfold spread_weak_loop1.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      simp at body
    · obtain rfl : queue = r := by simpa using body
      exact k

/-- Those that are not weak yet. -/
def strong (l : List bald_macho_core.DylibUse) : Nat := l.countP (!·.weak)

theorem strong_set {l : List bald_macho_core.DylibUse} {k : Nat} {u} (h : l[k]? = some u) (s : u.weak = false) : strong (l.set k (weakAs u true)) + 1 = strong l := by
  induction l generalizing k with
  | nil => simp at h
  | cons x l ih =>
    cases k with
    | zero =>
      obtain rfl : x = u := by simpa using h
      simp [strong,weakAs,s]
    | succ k =>
      have := ih (k := k) (by simpa using h)
      simp only [strong,List.set_cons_succ,List.countP_cons] at this ⊢
      omega

/-- What is true of the uses at each time. -/
structure Sound (requests : List bald_macho_core.DylibUse) (places : List Std.Usize) (first uses : List bald_macho_core.DylibUse) (queue : List Std.Usize) : Prop where
  alike : Alike first uses
  weak : ∀ (k : Nat) u, uses[k]? = some u → u.weak = true → Weakened requests places first k
  queue : ∀ q ∈ queue, Weakened requests places first q.val

theorem children_loop {requests : List bald_macho_core.DylibUse} {places heads : List Std.Usize} {first : List bald_macho_core.DylibUse}
    {edges : alloc.vec.Vec (Std.Usize × Std.Usize)} {par} (g : Graph requests places heads edges.val par) {parent : Nat} (weak : Weakened requests places first parent)
    {uses : Slice bald_macho_core.DylibUse} {queue : alloc.vec.Vec Std.Usize} {edge : Std.Usize} (at_ : edge = last ∨ edge.val < edges.val.length ∧ par edge.val = parent)
    (k : Sound requests places first uses.val queue.val) {uses' queue'} (run : spread_weak_loop2_loop0 uses edges queue edge = ok (uses',queue')) :
    Sound requests places first uses'.val queue'.val ∧ queue'.val.length + strong uses'.val = queue.val.length + strong uses.val := by
  unfold spread_weak_loop2_loop0 at run
  refine rounds (left := fun x => if x.2.2 = last then 0 else x.2.2.val+1)
    (keeps := fun x => (x.2.2 = last ∨ x.2.2.val < edges.val.length ∧ par x.2.2.val = parent) ∧ Sound requests places first x.1.val x.2.1.val ∧
      x.2.1.val.length + strong x.1.val = queue.val.length + strong uses.val)
    (post := fun r => Sound requests places first r.1.val r.2.val ∧ r.2.val.length + strong r.1.val = queue.val.length + strong uses.val)
    ?_ ?_ _ (uses',queue') ⟨at_,k,rfl⟩ run
  · rintro ⟨u1,q1,e⟩ y ⟨here,k,count⟩ body
    dsimp only at *
    unfold spread_weak_loop2_loop0.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i more
    have more : e ≠ last := by simpa [last] using more
    obtain ⟨inside,mine⟩ := here.resolve_left more
    obtain ⟨⟨child,next⟩,c_,body⟩ := step body
    have c_ := MachoDylibCombine.at_ c_
    obtain ⟨pass,older⟩ := g.edges _ _ _ c_
    rw [mine] at pass older
    have reached : Weakened requests places first child.val := .passed weak pass
    obtain ⟨du,du_,body⟩ := step body
    have du_ := indexed du_
    have next_ : next = last ∨ next.val < edges.val.length ∧ par next.val = parent := older.imp id fun ⟨a,b⟩ => ⟨by omega,b⟩
    have less : (if next = last then 0 else next.val+1) < (if e = last then 0 else e.val+1) := by
      rw [ite_eq_right more]
      split
      · omega
      · rename_i no; have := (older.resolve_left no).1; omega
    split at body
    · obtain rfl : (u1,q1,next) = y := by simpa using body
      exact ⟨⟨next_,k,count⟩,less⟩
    · rename_i notWeak
      have notWeak : du.weak = false := by simpa using notWeak
      obtain ⟨⟨du1,back⟩,m,body⟩ := step body
      obtain ⟨q2,q2_,body⟩ := step body
      have q2_ := pushed q2_
      obtain ⟨x,x_,m⟩ := step m
      have x_ := indexed x_
      obtain ⟨rfl,rfl⟩ : x = du1 ∧ Slice.set u1 child = back := by simpa using m
      obtain rfl : x = du := by rw [x_] at du_; exact Option.some.inj du_
      obtain rfl : (Slice.set u1 child (weakAs x true),q2,next) = y := by simpa [weakAs] using body
      have value : (Slice.set u1 child (weakAs x true)).val = u1.val.set child.val (weakAs x true) := by simp
      refine ⟨⟨next_,⟨?_,?_,?_⟩,?_⟩,less⟩
      · dsimp only; rw [value]; exact k.alike.weaken x_
      · dsimp only; rw [value]
        intro j u hu w
        rw [List.getElem?_set] at hu
        split at hu
        · rename_i e; exact e ▸ reached
        · exact k.weak j u hu w
      · dsimp only; rw [q2_]
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact k.queue q hq
        · obtain rfl := List.mem_singleton.mp hq; exact reached
      · dsimp only; rw [value,q2_,List.length_append]
        have := strong_set x_ notWeak
        simp only [List.length_cons,List.length_nil]; omega
  · rintro ⟨u1,q1,e⟩ r ⟨here,k,count⟩ body
    dsimp only at *
    unfold spread_weak_loop2_loop0.body at body
    dsimp only at body
    split at body
    · obtain ⟨⟨_,_⟩,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      split at body
      · simp at body
      · obtain ⟨⟨_,_⟩,_,body⟩ := step body
        obtain ⟨_,_,body⟩ := step body
        simp at body
    · obtain rfl : (u1,q1) = r := by simpa using body
      exact ⟨k,count⟩

/-- **Weakness spreads only along what weak libraries pass on**, and no other option changes. -/
theorem spread_is {uses requests : Slice bald_macho_core.DylibUse} {places : Slice Std.Usize} {uses'} (run : spread_weak uses requests places = ok uses') :
    Alike uses.val uses'.val ∧ ∀ (k : Nat) u, uses'.val[k]? = some u → u.weak = true → Weakened requests.val places.val uses.val k := by
  unfold spread_weak at run
  obtain ⟨heads,heads_,run⟩ := step run
  obtain ⟨⟨h1,edges⟩,edges_,run⟩ := step run
  obtain ⟨queue,queue_,run⟩ := step run
  have blank : ∀ h ∈ heads.val, h = last := by
    obtain ⟨v,v_,is⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneUsize core.num.Usize.MAX (Slice.len uses) (by simp [core.clone.CloneUsize]))
    rw [v_] at heads_
    obtain rfl := got heads_
    intro h hh
    simp only [is] at hh
    exact (List.mem_replicate.mp hh).2
  obtain ⟨par,g⟩ := edges_loop blank (by simp) edges_
  have weak := queue_loop (by simp) queue_
  suffices last_ : Sound requests.val places.val uses.val uses'.val [] from ⟨last_.alike,last_.weak⟩
  unfold spread_weak_loop2 at run
  refine rounds (left := fun x => x.2.1.val.length + strong x.1.val - x.2.2.val) (keeps := fun x => Sound requests.val places.val uses.val x.1.val x.2.1.val)
    (post := fun r => Sound requests.val places.val uses.val r.val []) ?_ ?_ _ uses'
    ⟨.refl _,fun k u h w => .own h w,fun q hq => by obtain ⟨u,h,w⟩ := weak q hq; exact .own h w⟩ run
  · rintro ⟨u1,q1,cursor⟩ y k body
    dsimp only at *
    unfold spread_weak_loop2.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i less
    have less : cursor.val < q1.val.length := by simpa using less
    have top : q1.val.length ≤ Std.Usize.max := q1.property
    obtain ⟨p,p_,body⟩ := step body
    have p_ := MachoDylibCombine.at_ p_
    obtain ⟨e,e_,body⟩ := step body
    have e_ := MachoDylibCombine.at_ e_
    obtain ⟨next,add,body⟩ := step body
    obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize cursor 1#usize (by change cursor.val+1 ≤ _; omega)
    have j_ : j.val = cursor.val+1 := j_
    obtain rfl : j = next := by
      simp only [add',wadd,lift] at add
      exact got add
    obtain ⟨⟨u2,q2⟩,looped,body⟩ := step body
    obtain rfl : (u2,q2,j) = y := by simpa using body
    obtain ⟨k',count⟩ := children_loop g (k.queue p (List.mem_of_getElem? p_)) (g.heads _ _ e_) k looped
    exact ⟨k',by dsimp only; omega⟩
  · rintro ⟨u1,q1,cursor⟩ r k body
    dsimp only at *
    unfold spread_weak_loop2.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      simp at body
    · obtain rfl : u1 = r := by simpa using body
      exact ⟨k.alike,k.weak,by simp⟩

#print axioms spread_is

end MachoDylibSpread
