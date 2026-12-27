import DriverBindNumberingMir

/-! The keyless serial projection of resolve_mid_exclusions.
Run verification/bind_numbering.py against both retained ELF modes.
None excludes the parallel and keyed arms, panic and unsuccessful calls.
The tuple observation stops before global_bases. -/
open Aeneas Aeneas.Std Result bald_resolve_shards
open _root_.bald_resolve_names (Name Finds)
namespace DriverBindNumbering

variable {H A : Type}

def lookup (t : Shard H) (q : Name) := (t.entries q).map (·.val)

theorem plus (x y : Std.U32) (room : x.val + y.val < 2^32) :
    ∃ z, add32 x y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z,checked,wrapped,h⟩ := Straight.plus32 x y (by scalar_tac)
  unfold add32
  have wrap : ok (Std.U32.wrapping_add x y) = ok z := congrArg ok wrapped
  exact ⟨z,by assumption,h⟩

/-- The MIR of ShardNames probes by confirmation and length. It invokes
fresh_entry only on a miss, under the standard HashTable entry contract. -/
theorem finds : Finds (shardNames (H := H)) lookup := by
  intro t c l k a r t' a' run
  simp only [shardNames] at run
  cases e : t.entries (c,l) with
  | some v =>
    rw [e] at run
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact Or.inl ⟨v.val, by simp [lookup,e],rfl,rfl,rfl⟩
  | none =>
    refine Or.inr ⟨by simp [lookup,e],fun room => ?_⟩
    obtain ⟨i,add,val⟩ := plus k a (by omega)
    obtain ⟨j,inc,next⟩ := plus a 1#u32 (by change a.val + 1 < 2^32; omega)
    rw [e] at run
    simp only [add,inc,bind_ok,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    refine ⟨val,next,?_⟩
    funext q
    by_cases eq : q = (c,l)
    · subst q; simp [lookup,val]
    · simp [lookup,Function.update_of_ne eq]

theorem jobs :
    ∃ tasks, schedule 1 none = some tasks ∧ tasks.length = 16 ∧
      ∀ s < 16, tasks[s]? = some ([],s) := by
  have n : bald_resolve_types.NSHARDS.val = 16 := by unfold bald_resolve_types.NSHARDS; rfl
  simp only [schedule,n,beq_self_eq_true,ite_true,Option.some.injEq,exists_eq_left',
    List.length_zipIdx,List.length_map,List.length_range,true_and]
  intro s hs
  rw [List.getElem?_zipIdx,List.getElem?_map,List.getElem?_range hs]
  simp

theorem capacity (d : Std.Array Std.Usize 16#usize) (p : Phase1)
    (present : p.distinct = some d) {s : Nat} (hs : s < 16) :
    ∃ cap, reserve p s = some cap ∧ d.val[s]? = some cap := by
  have lt : s < d.val.length := by rw [d.property]; exact hs
  exact ⟨_,by simp only [reserve,present]; exact List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt⟩

private theorem collected {X Y : Type} (f : X → Option Y) (xs : List X) (ys : List Y)
    (ran : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at ran
    subst ys
    simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ran
    cases first : f a with
    | none => simp [first] at ran
    | some b =>
      cases rest : xs.mapM f with
      | none => simp [first,rest] at ran
      | some bs =>
        simp [first,rest] at ran
        subst ys
        obtain ⟨size,each⟩ := ih bs rest
        refine ⟨by simp [size],?_⟩
        rintro (_|i) x hx
        · simp at hx
          subst x
          exact ⟨_,rfl,first⟩
        · exact each i x hx

private theorem back {X : Type} {m : Result X} {x} (h : returned m = some x) : m = ok x := by
  cases m <;> simp_all [returned]

/-- A successful collection exposes the actual call at the same index.
No assumption about a sorted result, individual calls or the fit guard. -/
theorem ordered (storage : H) (files : Slice A) (p : Phase1) (ahead : Nat → Bool)
    (keyless : p.keyed = none) {rows} (run : numbered 1 storage files p ahead = some rows) :
    rows.length = 16 ∧ ∀ s < 16, ∃ cap n t w,
      reserve p s = some cap ∧
      _root_.bald_resolve_names.number.number_names (callbacks (symbols p s (ahead s))) shardNames initial
        (with_capacity_in cap storage) files.len 0#u32 = ok (n,w,t) ∧
      n.val ≤ 2^28 ∧ rows[s]? = some ((0#u32,n,t),w) := by
  obtain ⟨tasks,schedule_,size,each⟩ := jobs
  unfold numbered at run
  rw [keyless,schedule_] at run
  obtain ⟨len,at_⟩ := collected (number_shard storage files p ahead) tasks rows run
  refine ⟨len.trans size, fun s hs => ?_⟩
  obtain ⟨r,here,step⟩ := at_ s _ (each s hs)
  unfold number_shard at step
  cases cap : reserve p s with
  | none => simp [cap] at step
  | some c =>
    cases call : returned (_root_.bald_resolve_names.number.number_names (callbacks (symbols p s (ahead s))) shardNames
        initial (with_capacity_in c storage) files.len 0#u32) with
    | none => simp [cap,call] at step
    | some out =>
      obtain ⟨n,w,t⟩ := out
      refine ⟨c,n,t,w,rfl,back call,?_⟩
      simp [cap,call] at step
      simp [SeenKeys.fit_exact,returned] at step
      exact ⟨step.1,here.trans (congrArg some step.2.symm)⟩

#print axioms plus
#print axioms finds
#print axioms jobs
#print axioms capacity
#print axioms ordered

end DriverBindNumbering
