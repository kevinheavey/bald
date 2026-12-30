import MachoDylibSpread

/-! `spread_weak` weakens everything that weak libraries pass on, directly or through others. `MachoDylibSpread` says that it weakens nothing else. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
open MachoDylibCombine (step got rounds indexed at_mut pushed)
open MachoDylibSpread
namespace MachoDylibReach
set_option linter.unusedSimpArgs false
-- The overflow mode decides which form of a step applies.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The edges that a list of them leads through. -/
inductive Chain (edges : List (Std.Usize × Std.Usize)) : Std.Usize → Nat → Prop where
  | here {h} (some_ : h ≠ last) : Chain edges h h.val
  | on {h c next e} (at_ : edges[h.val]? = some (c,next)) (rest : Chain edges next e) : Chain edges h e

theorem Chain.more {edges : List (Std.Usize × Std.Usize)} (x : List (Std.Usize × Std.Usize)) {h e} (c : Chain edges h e) : Chain (edges ++ x) h e := by
  induction c with
  | here s => exact .here s
  | on at_ _ ih => exact .on (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_) ih

theorem Chain.none {edges : alloc.vec.Vec (Std.Usize × Std.Usize)} {e} (c : Chain edges.val last e) : False := by
  cases c with
  | here s => exact s rfl
  | on at_ _ =>
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := edges.property
    simp only [last,core.num.Usize.MAX] at *
    scalar_tac

/-- The graph has a step from `p` to `c`. -/
def Leads (heads : List Std.Usize) (edges : List (Std.Usize × Std.Usize)) (p : Nat) (c : Std.Usize) : Prop :=
  ∃ h e next, heads[p]? = some h ∧ Chain edges h e ∧ edges[e]? = some (c,next)

/-- It has one for request `n`, if a library passes that on. -/
def Has (requests : List bald_macho_core.DylibUse) (places heads : List Std.Usize) (edges : List (Std.Usize × Std.Usize)) (n : Nat) : Prop :=
  ∀ r p P, n < places.length → requests[n]? = some r → r.autolinked = true → r.reexport_parent = some p → places[p.val]? = some P →
    ∃ c, places[n]? = some c ∧ Leads heads edges P.val c

theorem edges_all {requests : Slice bald_macho_core.DylibUse} {places : Slice Std.Usize} {heads : alloc.vec.Vec Std.Usize} {edges : alloc.vec.Vec (Std.Usize × Std.Usize)}
    {heads' edges'} (run : spread_weak_loop0 requests places heads edges 0#usize = ok (heads',edges')) : ∀ n, Has requests.val places.val heads'.val edges'.val n := by
  unfold spread_weak_loop0 at run
  refine rounds (left := fun x => requests.val.length - x.2.2.val) (keeps := fun x => ∀ n < x.2.2.val, Has requests.val places.val x.1.val x.2.1.val n)
    (post := fun r => ∀ n, Has requests.val places.val r.1.val r.2.val n) ?_ ?_ _ (heads',edges')
    (fun n h => absurd h (Nat.not_lt_zero _)) run
  · rintro ⟨heads,edges,index⟩ y k body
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
    -- Requests that nobody passes on add nothing.
    have same : (h1,e1) = (heads,edges) → (∀ p P, u.autolinked = true → u.reexport_parent = some p → places.val[p.val]? = some P → False) →
        ∀ n < j.val, Has requests.val places.val h1.val e1.val n := by
      intro e no n less'
      cases e
      by_cases mine : n = index.val
      · intro r p P _ r_ auto parent P_
        rw [mine,u_] at r_
        obtain rfl := Option.some.inj r_
        exact (no p P auto parent P_).elim
      · exact k n (by omega)
    cases auto : u.autolinked with
    | false => rw [auto] at put; exact same (got put).symm (by simp [auto])
    | true =>
      rw [auto,ite_eq_left rfl] at put
      cases parent : u.reexport_parent with
      | none => rw [parent] at put; exact same (got put).symm (by simp [parent])
      | some q =>
        rw [parent] at put
        dsimp only at put
        split at put
        rotate_left
        · rename_i no
          refine same (got put).symm fun p P _ e P_ => no ?_
          rw [parent] at e
          obtain rfl := Option.some.inj e
          have := (List.getElem?_eq_some_iff.mp P_).1
          simpa using this
        obtain ⟨p1,p1_,put⟩ := step put
        have p1_ := indexed p1_
        obtain ⟨c1,c1_,put⟩ := step put
        have c1_ := indexed c1_
        obtain ⟨h0,h0_,put⟩ := step put
        have h0_ := MachoDylibCombine.at_ h0_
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
        have not_last : l ≠ last := by
          intro e
          have : l.val < Std.Usize.max := by
            have := e2.property; rw [e2_] at this; simp at this; omega
          rw [e] at this
          exact absurd this (by simp [last,core.num.Usize.MAX])
        have head : h2.val[p1.val]? = some l := by rw [h2_]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h0_).1
        have added : e2.val[l.val]? = some (c1,h0) := by rw [e2_,l_]; simp
        intro n less'
        by_cases mine : n = index.val
        · intro r p P _ r_ _ parent' P_
          rw [mine,u_] at r_
          obtain rfl := Option.some.inj r_
          rw [parent] at parent'
          obtain rfl := Option.some.inj parent'
          rw [p1_] at P_
          obtain rfl := Option.some.inj P_
          exact ⟨c1,mine ▸ c1_,l,l.val,h0,head,.here not_last,added⟩
        · intro r p P a b c d f
          obtain ⟨x,x_,h,e,next,h_,chain,e_⟩ := k n (by omega) r p P a b c d f
          have e_ : e2.val[e]? = some (x,next) := by rw [e2_,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e_).1]; exact e_
          have chain : Chain e2.val h e := by rw [e2_]; exact chain.more _
          refine ⟨x,x_,?_⟩
          by_cases own : P.val = p1.val
          · rw [own] at h_ ⊢
            rw [h0_] at h_
            obtain rfl := Option.some.inj h_
            exact ⟨l,e,next,head,.on added chain,e_⟩
          · exact ⟨h,e,next,by rw [h2_,List.getElem?_set_ne (Ne.symm own)]; exact h_,chain,e_⟩
  · rintro ⟨heads,edges,index⟩ r k body
    dsimp only at *
    unfold spread_weak_loop0.body at body
    dsimp only at body
    have out : (index.val < requests.val.length → ¬ index.val < places.val.length) ∧ (heads,edges) = r := by
      split at body
      · split at body
        · obtain ⟨_,_,body⟩ := step body
          obtain ⟨⟨_,_⟩,_,body⟩ := step body
          obtain ⟨_,_,body⟩ := step body
          simp at body
        · rename_i no
          exact ⟨fun _ => by simpa using no,by simpa using body⟩
      · rename_i no
        exact ⟨fun yes => absurd yes (by simpa using no),by simpa using body⟩
    obtain ⟨ends,rfl⟩ := out
    intro n r p P a b c d f
    refine k n ?_ r p P a b c d f
    have := (List.getElem?_eq_some_iff.mp b).1
    by_contra no
    exact ends (by omega) (by omega)

/-- A weak library is in the queue. -/
def Queued (uses : List bald_macho_core.DylibUse) (queue : List Std.Usize) (n : Nat) : Prop :=
  ∀ k < n, ∀ u, uses[k]? = some u → u.weak = true → ∃ q ∈ queue, q.val = k

theorem queue_all {uses : Slice bald_macho_core.DylibUse} {queue queue' : alloc.vec.Vec Std.Usize} (run : spread_weak_loop1 uses queue 0#usize = ok queue') :
    ∀ n, Queued uses.val queue'.val n := by
  unfold spread_weak_loop1 at run
  refine rounds (left := fun x => uses.val.length - x.2.val) (keeps := fun x => Queued uses.val x.1.val x.2.val)
    (post := fun r => ∀ n, Queued uses.val r.val n) ?_ ?_ _ queue' (fun k h => absurd h (Nat.not_lt_zero _)) run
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
    intro n less' v v_ w
    split at put
    · rw [pushed put]
      by_cases mine : n = index.val
      · exact ⟨index,by simp,mine.symm⟩
      · obtain ⟨q,hq,e⟩ := k n (by omega) v v_ w
        exact ⟨q,by simp [hq],e⟩
    · rename_i no
      obtain rfl := got put
      by_cases mine : n = index.val
      · rw [mine,u_] at v_
        obtain rfl := Option.some.inj v_
        exact absurd w no
      · exact k n (by omega) v v_ w
  · rintro ⟨queue,index⟩ r k body
    dsimp only at *
    unfold spread_weak_loop1.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      simp at body
    · rename_i no
      obtain rfl : queue = r := by simpa using body
      intro n i _ u u_ w
      have := (List.getElem?_eq_some_iff.mp u_).1
      have no : ¬ index.val < uses.val.length := by simpa using no
      exact k i (by omega) u u_ w

def Weak (uses : List bald_macho_core.DylibUse) (k : Nat) : Prop := ∃ u, uses[k]? = some u ∧ u.weak = true

theorem Weak.set {l : List bald_macho_core.DylibUse} {k j : Nat} {u} (h : Weak l k) : Weak (l.set j (weakAs u true)) k := by
  obtain ⟨x,x_,w⟩ := h
  by_cases e : j = k
  · exact ⟨weakAs u true,by rw [e,List.getElem?_set_self (List.getElem?_eq_some_iff.mp x_).1],rfl⟩
  · exact ⟨x,by rw [List.getElem?_set_ne e]; exact x_,w⟩

/-- What a loop over one library's children has done to the uses and the queue. -/
structure Grown (uses uses' : List bald_macho_core.DylibUse) (queue queue' : List Std.Usize) : Prop where
  still : ∀ k, Weak uses k → Weak uses' k
  prefix_ : ∃ more, queue' = queue ++ more
  new : ∀ k, Weak uses' k → Weak uses k ∨ ∃ q ∈ queue', q.val = k

theorem children_all {requests : List bald_macho_core.DylibUse} {places heads : List Std.Usize} {edges : alloc.vec.Vec (Std.Usize × Std.Usize)} {par}
    (g : Graph requests places heads edges.val par) {uses : Slice bald_macho_core.DylibUse} {queue : alloc.vec.Vec Std.Usize} {edge : Std.Usize}
    {uses' queue'} (run : spread_weak_loop2_loop0 uses edges queue edge = ok (uses',queue')) :
    Grown uses.val uses'.val queue.val queue'.val ∧ ∀ e c next, Chain edges.val edge e → edges.val[e]? = some (c,next) → Weak uses'.val c.val := by
  unfold spread_weak_loop2_loop0 at run
  refine rounds (left := fun x => if x.2.2 = last then 0 else x.2.2.val+1)
    (keeps := fun x => Grown uses.val x.1.val queue.val x.2.1.val ∧ ∀ e c next, Chain edges.val edge e → edges.val[e]? = some (c,next) → Chain edges.val x.2.2 e ∨ Weak x.1.val c.val)
    (post := fun r => Grown uses.val r.1.val queue.val r.2.val ∧ ∀ e c next, Chain edges.val edge e → edges.val[e]? = some (c,next) → Weak r.1.val c.val)
    ?_ ?_ _ (uses',queue') ⟨⟨fun _ h => h,⟨[],by simp⟩,fun _ h => .inl h⟩,fun _ _ _ h _ => .inl h⟩ run
  · rintro ⟨u1,q1,e⟩ y ⟨grown,all⟩ body
    dsimp only at *
    unfold spread_weak_loop2_loop0.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i more
    have more : e ≠ last := by simpa [last] using more
    obtain ⟨⟨child,next⟩,c_,body⟩ := step body
    have c_ := MachoDylibCombine.at_ c_
    obtain ⟨_,older⟩ := g.edges _ _ _ c_
    obtain ⟨du,du_,body⟩ := step body
    have du_ := indexed du_
    have less : (if next = last then 0 else next.val+1) < (if e = last then 0 else e.val+1) := by
      rw [ite_eq_right more]
      split
      · omega
      · rename_i no; have := (older.resolve_left no).1; omega
    -- Whatever this edge leads to is behind it, or is its child.
    have go {u2 : List bald_macho_core.DylibUse} (keep : ∀ k, Weak u1.val k → Weak u2 k) (own : Weak u2 child.val) :
        ∀ a c n, Chain edges.val edge a → edges.val[a]? = some (c,n) → Chain edges.val next a ∨ Weak u2 c.val := by
      intro a c n chain a_
      rcases all a c n chain a_ with h | h
      · cases h with
        | here _ =>
          rw [c_] at a_
          obtain ⟨rfl,_⟩ : child = c ∧ next = n := by simpa using a_
          exact .inr own
        | on at_ rest =>
          rw [c_] at at_
          obtain ⟨_,rfl⟩ : child = _ ∧ next = _ := by simpa using at_
          exact .inl rest
      · exact .inr (keep _ h)
    split at body
    · rename_i weak
      obtain rfl : (u1,q1,next) = y := by simpa using body
      exact ⟨⟨grown,go (fun _ h => h) ⟨du,du_,weak⟩⟩,less⟩
    · obtain ⟨⟨du1,back⟩,m,body⟩ := step body
      obtain ⟨q2,q2_,body⟩ := step body
      have q2_ := pushed q2_
      obtain ⟨x,x_,m⟩ := step m
      have x_ := indexed x_
      obtain ⟨rfl,rfl⟩ : x = du1 ∧ Slice.set u1 child = back := by simpa using m
      obtain rfl : x = du := by rw [x_] at du_; exact Option.some.inj du_
      obtain rfl : (Slice.set u1 child (weakAs x true),q2,next) = y := by simpa [weakAs] using body
      have value : (Slice.set u1 child (weakAs x true)).val = u1.val.set child.val (weakAs x true) := by simp
      have own : Weak (u1.val.set child.val (weakAs x true)) child.val := ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp x_).1,rfl⟩
      dsimp only
      rw [value,q2_]
      refine ⟨⟨⟨fun k h => (grown.still k h).set,?_,?_⟩,go (fun _ h => h.set) own⟩,less⟩
      · obtain ⟨more,e⟩ := grown.prefix_
        exact ⟨more ++ [child],by rw [e,List.append_assoc]⟩
      · intro k h
        by_cases mine : child.val = k
        · exact .inr ⟨child,by simp,mine⟩
        · obtain ⟨u,u_,w⟩ := h
          rw [List.getElem?_set_ne mine] at u_
          exact (grown.new k ⟨u,u_,w⟩).imp_right fun ⟨q,hq,e⟩ => ⟨q,by simp [hq],e⟩
  · rintro ⟨u1,q1,e⟩ r ⟨grown,all⟩ body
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
    · rename_i no
      obtain rfl : (u1,q1) = r := by simpa using body
      have done : e = last := UScalar.eq_of_val_eq (by simpa [last] using no)
      subst done
      exact ⟨grown,fun a c n chain a_ => (all a c n chain a_).resolve_left fun h => h.none⟩

/-- **Every library that weak ones pass on is weak in the end.** -/
theorem spread_all {uses requests : Slice bald_macho_core.DylibUse} {places : Slice Std.Usize} {uses'} (run : spread_weak uses requests places = ok uses') :
    ∀ k, Weakened requests.val places.val uses.val k → ∃ u, uses'.val[k]? = some u ∧ u.weak = true := by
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
  have has := edges_all edges_
  have queued := queue_all queue_
  suffices last_ : (∀ k, Weak uses.val k → Weak uses'.val k) ∧ ∀ p c, Weak uses'.val p → Leads h1.val edges.val p c → Weak uses'.val c.val by
    intro k h
    induction h with
    | own h w => exact last_.1 _ ⟨_,h,w⟩
    | @passed p k _ edge ih =>
      obtain ⟨n,r,q,less,r_,auto,parent,p_,k_⟩ := edge
      obtain ⟨P,P_,rfl⟩ := Option.map_eq_some_iff.mp p_
      obtain ⟨c,c_,leads⟩ := has n r q P less r_ auto parent P_
      rw [c_] at k_
      obtain rfl : c.val = k := by simpa using k_
      exact last_.2 _ c ih leads
  unfold spread_weak_loop2 at run
  refine rounds (left := fun x => x.2.1.val.length + strong x.1.val - x.2.2.val)
    (keeps := fun x => Sound requests.val places.val uses.val x.1.val x.2.1.val ∧ (∀ k, Weak uses.val k → Weak x.1.val k) ∧ (∀ k, Weak x.1.val k → ∃ q ∈ x.2.1.val, q.val = k) ∧
      ∀ (i : Nat) (p : Std.Usize), i < x.2.2.val → x.2.1.val[i]? = some p → ∀ c, Leads h1.val edges.val p.val c → Weak x.1.val c.val)
    (post := fun r => (∀ k, Weak uses.val k → Weak r.val k) ∧ ∀ p c, Weak r.val p → Leads h1.val edges.val p c → Weak r.val c.val) ?_ ?_ _ uses'
    ⟨⟨.refl _,fun k u h w => .own h w,fun q hq => by obtain ⟨u,h,w⟩ := weak q hq; exact .own h w⟩,fun _ h => h,
      fun k ⟨u,u_,w⟩ => queued (k+1) k (Nat.lt_succ_self _) u u_ w,fun i p h => absurd h (Nat.not_lt_zero _)⟩ run
  · rintro ⟨u1,q1,cursor⟩ y ⟨k,still,there,past⟩ body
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
    obtain ⟨grown,all⟩ := children_all g looped
    obtain ⟨more,q2_⟩ := grown.prefix_
    refine ⟨⟨k',fun n h => grown.still n (still n h),fun n h => ?_,fun i p' less' i_ c leads => ?_⟩,by dsimp only; omega⟩
    · rcases grown.new n h with h | h
      · obtain ⟨q,hq,e⟩ := there n h
        exact ⟨q,by rw [q2_]; exact List.mem_append_left _ hq,e⟩
      · exact h
    · dsimp only at i_ less' ⊢
      rw [q2_,List.getElem?_append_left (by omega)] at i_
      by_cases mine : i = cursor.val
      · rw [mine,p_] at i_
        obtain rfl := Option.some.inj i_
        obtain ⟨h,a,n,h_,chain,a_⟩ := leads
        rw [e_] at h_
        obtain rfl := Option.some.inj h_
        exact all a c n chain a_
      · exact grown.still _ (past i p' (by omega) i_ c leads)
  · rintro ⟨u1,q1,cursor⟩ r ⟨_,still,there,past⟩ body
    dsimp only at *
    unfold spread_weak_loop2.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      simp at body
    · rename_i no
      obtain rfl : u1 = r := by simpa using body
      have no : ¬ cursor.val < q1.val.length := by simpa using no
      refine ⟨still,fun p c h leads => ?_⟩
      obtain ⟨q,hq,rfl⟩ := there p h
      obtain ⟨i,less,e⟩ := List.getElem_of_mem hq
      exact past i q (by omega) (by rw [List.getElem?_eq_getElem less,e]) c leads

#print axioms spread_all

end MachoDylibReach
