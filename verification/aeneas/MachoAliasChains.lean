import MachoAliases
import LoopRounds
import Straight
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Nodup

/-! What aliases stand for once `settle` has gone through them: each for the same as its target. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_aliases
namespace MachoAliasChains
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {κ μ M W : Type} [DecidableEq κ]

/-- What `settle` relies on. `known w` has the meanings that are known in state `w`. -/
def Follows (inst : settle.Meanings M κ) (known : M → κ → Option μ) : Prop := ∀ w a r, match known w r with
  | some m => ∃ w', inst.follow w a r = ok (true,w') ∧ known w' = Function.update (known w) a (some m)
  | none => ∃ w', inst.follow w a r = ok (false,w') ∧ known w' = known w

/-- The same for the aliases of a list, as long as they have no meaning, and for states that are `good`, which stay so. -/
def Keeps (inst : settle.Meanings M κ) (known : M → κ → Option μ) (good : M → Prop) (pairs : List (κ × κ)) : Prop :=
  ∀ w a r, (r,a) ∈ pairs → known w a = none → good w → match known w r with
  | some m => ∃ w', inst.follow w a r = ok (true,w') ∧ known w' = Function.update (known w) a (some m) ∧ good w'
  | none => ∃ w', inst.follow w a r = ok (false,w') ∧ known w' = known w ∧ good w'

theorem Follows.keeps {inst : settle.Meanings M κ} {known : M → κ → Option μ} (h : Follows inst known) {pairs : List (κ × κ)} :
    Keeps inst known (fun _ => True) pairs := by
  intro w a r _ _ _
  have := h w a r
  split at this <;> simpa using this

/-- And about the aliases that wait for each name. -/
structure Parks (inst : settle.Waiting W κ) (parked : W → κ → List Nat) : Prop where
  wait : ∀ w r (i : Std.Usize), (parked w r).length < Std.Usize.max → ∃ w', inst.wait w r i = ok w' ∧ parked w' = Function.update (parked w) r (parked w r ++ [i.val])
  resume : ∀ w n (q : alloc.vec.Vec Std.Usize), q.val.length + (parked w n).length ≤ Std.Usize.max → ∃ w' q', inst.resume w n q = ok (w',q') ∧
    parked w' = Function.update (parked w) n [] ∧ q'.val.map (·.val) = q.val.map (·.val) ++ parked w n

/-- A name leads to a meaning, through aliases or directly. -/
inductive Leads (pairs : List (κ × κ)) (start : κ → Option μ) : κ → μ → Prop
  | here {x m} (own : ∀ p ∈ pairs, p.2 ≠ x) (at_ : start x = some m) : Leads pairs start x m
  | through {real alias_ m} (mem : (real,alias_) ∈ pairs) (rest : Leads pairs start real m) : Leads pairs start alias_ m

/-- **The work list.** `todo` is the rest of the queue, and `idle` are the aliases that wait. -/
structure State (pairs : List (κ × κ)) (start now : κ → Option μ) (parked : κ → List Nat) (todo idle : List Nat) : Prop where
  once : (todo ++ idle).Nodup
  few : ∀ i ∈ todo ++ idle, i < pairs.length
  open_ : ∀ i ∈ todo ++ idle, ∀ p, pairs[i]? = some p → now p.2 = none
  done_ : ∀ i p, pairs[i]? = some p → i ∉ todo ++ idle → ∃ m, now p.2 = some m ∧ now p.1 = some m
  stuck : ∀ i ∈ idle, ∀ p, pairs[i]? = some p → now p.1 = none
  lists : ∀ r, parked r = idle.filter fun i => (pairs[i]?).any (·.1 == r)
  same : ∀ x, (∀ p ∈ pairs, p.2 ≠ x) → now x = start x
  leads : ∀ x m, now x = some m → Leads pairs start x m

/-- An alias whose target has a meaning. -/
theorem State.found {pairs : List (κ × κ)} {start now : κ → Option μ} {parked : κ → List Nat} {i : Nat} {todo idle : List Nat} (h : State pairs start now parked (i::todo) idle)
    (apart : (pairs.map (·.2)).Nodup) {real alias_ : κ} (at_ : pairs[i]? = some (real,alias_)) {m : μ} (known : now real = some m) :
    State pairs start (Function.update now alias_ (some m)) (Function.update parked alias_ []) (todo ++ parked alias_) (idle.filter fun j => !(pairs[j]?).any (·.1 == alias_)) ∧
      (parked alias_).length + (idle.filter fun j => !(pairs[j]?).any (·.1 == alias_)).length = idle.length := by
  have own : now alias_ = none := h.open_ i (by simp) _ at_
  have ne : real ≠ alias_ := fun e => by rw [e,own] at known; cases known
  have mem : (real,alias_) ∈ pairs := List.mem_of_getElem? at_
  -- No two aliases have one name.
  have one : ∀ j p, pairs[j]? = some p → p.2 = alias_ → j = i := by
    intro j p hj e
    obtain ⟨jl,je⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨il,ie⟩ := List.getElem?_eq_some_iff.mp at_
    exact (apart.getElem_inj_iff (hi := by simpa using jl) (hj := by simpa using il)).mp (by simp [je,ie,e])
  have parts : ∀ j, j ∈ (todo ++ parked alias_) ++ (idle.filter fun j => !(pairs[j]?).any (·.1 == alias_)) ↔ j ∈ todo ++ idle := by
    intro j
    rw [h.lists]
    simp only [List.mem_append,List.mem_filter]
    by_cases c : (pairs[j]?).any (·.1 == alias_) = true <;> simp [c] <;> tauto
  have fresh : i ∉ todo ++ idle := (List.nodup_cons.mp h.once).1
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have := (List.nodup_cons.mp h.once).2
    rw [h.lists,List.append_assoc]
    have split := (List.filter_append_perm (fun j => (pairs[j]?).any (·.1 == alias_)) idle)
    exact ((List.Perm.append_left todo split).nodup_iff).mpr this
  · intro j hj; exact h.few j (List.mem_cons_of_mem _ ((parts j).mp hj))
  · intro j hj p hp
    have inside := (parts j).mp hj
    have : p.2 ≠ alias_ := fun e => fresh (one j p hp e ▸ inside)
    rw [Function.update_of_ne this]
    exact h.open_ j (List.mem_cons_of_mem _ inside) p hp
  · intro j p hp out
    have out' : j ∉ todo ++ idle := fun x => out ((parts j).mpr x)
    by_cases c : j = i
    · subst c; rw [at_] at hp; cases hp
      exact ⟨m,by simp,by rw [Function.update_of_ne ne]; exact known⟩
    · have p2 : p.2 ≠ alias_ := fun e => c (one j p hp e)
      obtain ⟨n,a,b⟩ := h.done_ j p hp (by simp only [List.cons_append,List.mem_cons,not_or]; exact ⟨c,out'⟩)
      have p1 : p.1 ≠ alias_ := fun e => by rw [e,own] at b; cases b
      exact ⟨n,by rw [Function.update_of_ne p2]; exact a,by rw [Function.update_of_ne p1]; exact b⟩
  · intro j hj p hp
    obtain ⟨inside,no⟩ := List.mem_filter.mp hj
    have : p.1 ≠ alias_ := by simpa [hp] using no
    rw [Function.update_of_ne this]
    exact h.stuck j inside p hp
  · intro r
    by_cases e : r = alias_
    · subst e
      rw [Function.update_self,List.filter_filter]
      symm; rw [List.filter_eq_nil_iff]
      intro j _; simp
    · rw [Function.update_of_ne e,h.lists,List.filter_filter]
      refine List.filter_congr fun j _ => ?_
      cases hj : pairs[j]? with
      | none => simp
      | some p =>
        by_cases c : p.1 = r
        · simp [c,e]
        · simp [c]
  · intro x hx
    rw [Function.update_of_ne (fun e => hx _ mem e.symm)]
    exact h.same x hx
  · intro x n hn
    by_cases e : x = alias_
    · subst e
      rw [Function.update_self] at hn; cases hn
      exact .through mem (h.leads real m known)
    · rw [Function.update_of_ne e] at hn; exact h.leads x n hn
  · rw [h.lists]
    have := (List.filter_append_perm (fun j => (pairs[j]?).any (·.1 == alias_)) idle).length_eq
    simpa using this

/-- An alias whose target has none yet. -/
theorem State.waits {pairs : List (κ × κ)} {start now : κ → Option μ} {parked : κ → List Nat} {i : Nat} {todo idle : List Nat} (h : State pairs start now parked (i::todo) idle)
    {real alias_ : κ} (at_ : pairs[i]? = some (real,alias_)) (none_ : now real = none) :
    State pairs start now (Function.update parked real (parked real ++ [i])) todo (idle ++ [i]) := by
  have parts : ∀ j, j ∈ todo ++ (idle ++ [i]) ↔ j ∈ (i::todo) ++ idle := by intro j; simp; tauto
  refine ⟨?_,fun j hj => h.few j ((parts j).mp hj),fun j hj => h.open_ j ((parts j).mp hj),fun j p hp out => h.done_ j p hp fun x => out ((parts j).mpr x),?_,?_,h.same,h.leads⟩
  · have : (todo ++ (idle ++ [i])).Perm ((i::todo) ++ idle) := by
      rw [← List.append_assoc]; exact List.perm_append_singleton i (todo ++ idle)
    exact this.nodup_iff.mpr h.once
  · intro j hj p hp
    rcases List.mem_append.mp hj with hj | hj
    · exact h.stuck j hj p hp
    · rw [List.mem_singleton.mp hj,at_] at hp; cases hp; exact none_
  · intro r
    rw [List.filter_append]
    by_cases e : r = real
    · subst e; rw [Function.update_self,h.lists]; simp [at_]
    · rw [Function.update_of_ne e,h.lists]; simp [at_,Ne.symm e]

/-- **What `settle` leaves.** Each alias that it went through means what its target means. If that has no meaning, the alias waits for it, and no other does. No other
name has changed, and all that is known comes from the end of a chain. -/
structure Settled (pairs : List (κ × κ)) (start now : κ → Option μ) (parked : κ → List Nat) : Prop where
  same : ∀ p ∈ pairs, now p.2 = now p.1
  waits : ∀ r i, i ∈ parked r ↔ ∃ a, pairs[i]? = some (r,a) ∧ now r = none
  others : ∀ x, (∀ p ∈ pairs, p.2 ≠ x) → now x = start x
  leads : ∀ x m, now x = some m → Leads pairs start x m

theorem State.settled {pairs : List (κ × κ)} {start now : κ → Option μ} {parked : κ → List Nat} {idle : List Nat} (h : State pairs start now parked [] idle) :
    Settled pairs start now parked where
  same p hp := by
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hp
    by_cases c : i ∈ idle
    · rw [h.open_ i (by simpa using c) p hi,h.stuck i c p hi]
    · obtain ⟨m,a,b⟩ := h.done_ i p hi (by simpa using c); rw [a,b]
  waits r i := by
    rw [h.lists,List.mem_filter]
    constructor
    · rintro ⟨c,e⟩
      cases hi : pairs[i]? with
      | none => simp [hi] at e
      | some p =>
        have : p.1 = r := by simpa [hi] using e
        subst this
        exact ⟨p.2,rfl,h.stuck i c p hi⟩
    · rintro ⟨a,hi,none_⟩
      refine ⟨?_,by simp [hi]⟩
      by_contra c
      obtain ⟨m,_,b⟩ := h.done_ i _ hi (by simpa using c)
      rw [none_] at b; cases b
  others := h.same
  leads := h.leads

omit [DecidableEq κ] in
/-- A chain that ends at a name which isn't an alias gives its meaning to all aliases on it. -/
theorem Settled.chain {pairs : List (κ × κ)} {start now : κ → Option μ} {parked : κ → List Nat} (h : Settled pairs start now parked) {x : κ} {m : μ}
    (leads : Leads pairs start x m) : now x = some m := by
  induction leads with
  | here own at_ => rw [h.others _ own]; exact at_
  | through mem _ ih => rw [h.same _ mem]; exact ih

omit [DecidableEq κ] in
/-- So a name has a meaning exactly if its chain leads to one. -/
theorem Settled.exactly {pairs : List (κ × κ)} {start now : κ → Option μ} {parked : κ → List Nat} (h : Settled pairs start now parked) (x : κ) (m : μ) :
    now x = some m ↔ Leads pairs start x m := ⟨h.leads x m,h.chain⟩

/-! ## The Rust -/

variable {means_ : settle.Meanings M κ} {waits_ : settle.Waiting W κ} {known : M → κ → Option μ} {parked : W → κ → List Nat}

/-- Each alias enters the queue once at the start, and once more if it had to wait. -/
theorem loop_is {good : M → Prop} {pairs : Slice (κ × κ)} (follows : Keeps means_ known good pairs.val) (parks : Parks waits_ parked) (apart : (pairs.val.map (·.2)).Nodup)
    (room : 2 * pairs.val.length ≤ Std.Usize.max) {start : κ → Option μ} : ∀ (fuel : Nat) (q : alloc.vec.Vec Std.Usize) (m : M) (w : W) (next : Std.Usize) (idle : List Nat), good m →
    State pairs.val start (known m) (parked w) ((q.val.map (·.val)).drop next.val) idle → 2 * pairs.val.length - next.val = fuel → next.val ≤ q.val.length →
    q.val.length + idle.length + (pairs.val.length - next.val) ≤ 2 * pairs.val.length →
    (∀ (j i : Nat), pairs.val.length ≤ j → next.val ≤ j → (q.val.map (·.val))[j]? = some i → ∀ p, pairs.val[i]? = some p → (known m p.1).isSome) →
    ∃ m' w', settle.settle_loop means_ waits_ pairs q m w next = ok (m',w') ∧ Settled pairs.val start (known m') (parked w') ∧ good m' := by
  intro fuel
  induction fuel with
  | zero =>
    intro q m w next idle fine h eq le bound _
    have : ¬ next < q.len := by
      have : next.val = q.val.length := by omega
      simp [this]
    refine ⟨m,w,?_,?_⟩
    · rw [settle.settle_loop]; exact LoopRounds.last (by simp only [settle.settle_loop.body,this,ite_false])
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at h; exact ⟨h.settled,fine⟩
  | succ fuel ih =>
    intro q m w next idle fine h eq le bound late
    by_cases more : next.val < q.val.length
    swap
    · have : ¬ next < q.len := by simpa using more
      refine ⟨m,w,?_,?_⟩
      · rw [settle.settle_loop]; exact LoopRounds.last (by simp only [settle.settle_loop.body,this,ite_false])
      · rw [List.drop_eq_nil_of_le (by simp; omega)] at h; exact ⟨h.settled,fine⟩
    have lt : next < q.len := by simpa using more
    obtain ⟨next',run,wrap,val⟩ := Straight.plusSize next 1#usize (by simp; omega)
    have val : next'.val = next.val+1 := by simpa using val
    have at_ : q.val[next.val]? = some q.val[next.val] := List.getElem?_eq_getElem more
    obtain ⟨index,hindex⟩ : ∃ x, x = q.val[next.val] := ⟨_,rfl⟩
    rw [← hindex] at at_
    have drop : (q.val.map (·.val)).drop next.val = index.val :: (q.val.map (·.val)).drop (next.val+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using more),List.getElem_map,hindex]; rfl
    rw [drop] at h
    have inside := h.few index.val (by simp)
    obtain ⟨⟨real,alias_⟩,hp⟩ : ∃ p, pairs.val[index.val]? = some p := ⟨_,List.getElem?_eq_getElem inside⟩
    have get : Slice.index_usize pairs index = ok (real,alias_) := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,hp]
    have step := follows m alias_ real (List.mem_of_getElem? hp) (h.open_ index.val (by simp) _ hp) fine
    cases k : known m real with
    | some x =>
      simp only [k] at step
      obtain ⟨m1,follow,now,fine'⟩ := step
      obtain ⟨s,count⟩ := h.found apart hp k
      obtain ⟨w1,q1,resume,left,more_⟩ := parks.resume w alias_ q (by omega)
      have long : q1.val.length = q.val.length + (parked w alias_).length := by have := congrArg List.length more_; simpa using this
      obtain ⟨m',w',go,done_⟩ := ih q1 m1 w1 next' _ fine' (by
          rw [now,left,more_,val,List.drop_append_of_le_length (by simp; omega)]; exact s) (by omega) (by omega) (by omega) (by
        intro j i lj nj hj p pi
        rw [now]
        by_cases e : p.1 = alias_
        · rw [e]; simp
        · rw [Function.update_of_ne e]
          rw [more_] at hj
          by_cases c : j < q.val.length
          · rw [List.getElem?_append_left (by simpa using c)] at hj
            exact late j i lj (by omega) hj p pi
          · rw [List.getElem?_append_right (by simp; omega)] at hj
            have := List.mem_of_getElem? hj
            rw [h.lists,List.mem_filter] at this
            exact absurd (by simpa [pi] using this.2) e)
      refine ⟨m',w',?_,done_⟩
      rw [settle.settle_loop] at go ⊢
      rw [← go]
      refine LoopRounds.more ?_
      simp only [settle.settle_loop.body,lt,ite_true,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,at_,run,wrap,lift,
        get,bind_ok,bind_tc_ok,uncurry,follow,resume]
    | none =>
      simp only [k] at step
      obtain ⟨m1,follow,now,fine'⟩ := step
      have early : next.val < pairs.val.length := by
        by_contra c
        have := late next.val index.val (by omega) (Nat.le_refl _) (by simp [at_]) _ hp
        rw [k] at this; cases this
      obtain ⟨w1,wait,left⟩ := parks.wait w real index (by
        rw [h.lists]
        exact Nat.lt_of_le_of_lt (List.length_filter_le ..) (by omega))
      obtain ⟨m',w',go,done_⟩ := ih q m1 w1 next' (idle ++ [index.val]) fine' (by rw [now,left,val]; exact h.waits hp k) (by omega) (by omega) (by simp; omega)
        (by rw [now]; intro j i lj nj; exact late j i lj (by omega))
      refine ⟨m',w',?_,done_⟩
      rw [settle.settle_loop] at go ⊢
      rw [← go]
      refine LoopRounds.more ?_
      simp only [settle.settle_loop.body,lt,ite_true,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,at_,run,wrap,lift,
        get,bind_ok,bind_tc_ok,uncurry,follow,wait,Bool.false_eq_true,ite_false]

/-- **`settle` gives each alias the meaning of its target,** in whatever order they are listed. -/
theorem settle_keeps {good : M → Prop} (copy : core.marker.Copy κ) {pairs : Slice (κ × κ)} (follows : Keeps means_ known good pairs.val) (parks : Parks waits_ parked) (apart : (pairs.val.map (·.2)).Nodup)
    (room : 2 * pairs.val.length ≤ Std.Usize.max) {q : alloc.vec.Vec Std.Usize} (all : q.val.map (·.val) = List.range pairs.val.length) (m : M) (w : W)
    (new : ∀ p ∈ pairs.val, known m p.2 = none) (free : ∀ r, parked w r = []) (fine : good m) :
    ∃ m' w', settle.settle copy means_ waits_ pairs q m w = ok (m',w') ∧ Settled pairs.val (known m) (known m') (parked w') ∧ good m' := by
  have long : q.val.length = pairs.val.length := by simpa using congrArg List.length all
  unfold settle.settle
  refine loop_is follows parks apart room _ q m w 0#usize [] fine ?_ rfl (by simp) (by simp; omega) ?_
  · have zero : (0#usize).val = 0 := rfl
    rw [zero,List.drop_zero,all]
    refine ⟨by simpa using List.nodup_range,by simp,fun i _ p hp => new p (List.mem_of_getElem? hp),fun i p hp out => ?_,by simp,fun r => by simp [free],fun _ _ => rfl,fun x y hy => ?_⟩
    · exact absurd (by simpa using (List.getElem?_eq_some_iff.mp hp).1) out
    · exact .here (fun p hp e => by have := new p hp; rw [e,hy] at this; cases this) hy
  · intro j i lj _ hj
    rw [all] at hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp at this; omega

theorem settle_is (copy : core.marker.Copy κ) (follows : Follows means_ known) (parks : Parks waits_ parked) {pairs : Slice (κ × κ)} (apart : (pairs.val.map (·.2)).Nodup)
    (room : 2 * pairs.val.length ≤ Std.Usize.max) {q : alloc.vec.Vec Std.Usize} (all : q.val.map (·.val) = List.range pairs.val.length) (m : M) (w : W)
    (new : ∀ p ∈ pairs.val, known m p.2 = none) (free : ∀ r, parked w r = []) :
    ∃ m' w', settle.settle copy means_ waits_ pairs q m w = ok (m',w') ∧ Settled pairs.val (known m) (known m') (parked w') := by
  obtain ⟨m',w',run,is,_⟩ := settle_keeps copy follows.keeps parks apart room all m w new free trivial
  exact ⟨m',w',run,is⟩

#print axioms State.found
#print axioms loop_is
#print axioms settle_keeps
#print axioms settle_is
end MachoAliasChains
