import DynRustCalls

namespace Relr.Dynamic.Rust
open Select

def cached (pre : List Library) (k : NameBytes) :=
  (pre.find? (fun a => a.soname == k)).map Library.id

def identityMachine (d : Library) (pre : List Library) : Machine IdentityOp (Option Nat) :=
  linear fun
    | .entry,_ => cached pre d.soname
    | .insert,s => some (s.getD d.id)
    | _,s => s

/-- The hash map entry before this call contains the first preceding
index if present. The emitted identity also accounts for future copies. -/
theorem identityCall (pre : List Library) (d : Library) (post : List Library) :
    run IdentityOp.body (identityMachine d pre) 5 none =
      .stopped (identity (pre ++ d::post) d) := by
  change Result.stopped (some ((cached pre d.soname).getD d.id)) = _
  unfold cached identity
  rw [List.find?_append]
  cases pre.find? (fun a => a.soname == d.soname) <;> simp

def insert (seen : NameBytes → Option Nat) (d : Library) (k : NameBytes) :=
  if d.soname == k then some ((seen k).getD d.id) else seen k

theorem cache (pre : List Library) (d : Library) :
    insert (cached pre) d = cached (pre ++ [d]) := by
  funext k
  unfold insert cached
  rw [List.find?_append]
  cases pre.find? (fun a => a.soname == k) <;> cases e : d.soname == k <;> simp [e]

def same (ds : List Library) (a b : Library) := identity ds a == identity ds b

def priorMachine (ds : List Library) (a b : Library) : Machine PriorOp Bool :=
  linear fun
    | .same,_ => same ds a b
    | _,s => s

theorem prior {ds : List Library} (uniq : (ds.map Library.id).Nodup)
    {a b : Library} (ha : a ∈ ds) (hb : b ∈ ds) :
    run PriorOp.body (priorMachine ds a b) 4 false = .stopped (a.soname == b.soname) := by
  change Result.stopped (identity ds a == identity ds b) = _
  apply congrArg Result.stopped
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,same_identity uniq ha hb]

structure Cursor where
  todo : List Library
  kept : List Library
  head : Option Library := none
  bit : Bool := false

def retainMachine (ds : List Library) : Machine RetainOp Cursor where
  apply op s :=
    match op with
    | .init => some ⟨[],[],none,false⟩
    | .range => some {s with todo := ds}
    | .next => some ⟨s.todo.tail,s.kept,s.todo.head?,false⟩
    | .checkIndex => if s.head.isSome then some s else none
    | .used => s.head.map fun x => {s with bit := x.used}
    | .any => s.head.map fun x => {s with bit := s.kept.any (fun a => same ds a x)}
    | .push => s.head.map fun x => {s with kept := s.kept ++ [x]}
    | .output => some ⟨[],s.kept,none,false⟩
    | _ => some s
  read i s :=
    if i == 11 then some s.head.isSome.toNat else
    if i == 17 || i == 19 then some s.bit.toNat else none

private def headAt (xs acc : List Library) (h : Option Library) (b : Bool) : Result Cursor :=
  .pending 3 ⟨xs,acc,h,b⟩

private theorem dispatch (ds xs acc : List Library) (x : Library) (h : Option Library) (b : Bool) :
    steps (retainMachine ds) RetainOp.body.code 5 (headAt (x::xs) acc h b) =
      .pending 10 ⟨xs,acc,some x,x.used⟩ := rfl

private theorem unused (ds xs acc : List Library) (x : Library) :
    tick (retainMachine ds) RetainOp.body.code (.pending 10 ⟨xs,acc,some x,false⟩) =
      headAt xs acc (some x) false := rfl

private theorem used (ds xs acc : List Library) (x : Library) :
    steps (retainMachine ds) RetainOp.body.code 4 (.pending 10 ⟨xs,acc,some x,true⟩) =
      .pending 14 ⟨xs,acc,some x,acc.any (fun a => same ds a x)⟩ := rfl

private theorem duplicate (ds xs acc : List Library) (x : Library) :
    tick (retainMachine ds) RetainOp.body.code (.pending 14 ⟨xs,acc,some x,true⟩) =
      headAt xs acc (some x) true := rfl

private theorem fresh (ds xs acc : List Library) (x : Library) :
    steps (retainMachine ds) RetainOp.body.code 3 (.pending 14 ⟨xs,acc,some x,false⟩) =
      headAt xs (acc ++ [x]) (some x) false := rfl

theorem loop (ds : List Library) (uniq : (ds.map Library.id).Nodup)
    (xs acc : List Library) (rem : xs ⊆ ds) (prev : acc ⊆ ds)
    (h : Option Library) (b : Bool) :
    steps (retainMachine ds) RetainOp.body.code (12*xs.length+3) (headAt xs acc h b) =
      .stopped ⟨[],xs.foldl keep acc,none,false⟩ := by
  induction xs generalizing acc h b with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∈ ds := rem (by simp)
    have rest : xs ⊆ ds := fun _ e => rem (List.mem_cons_of_mem _ e)
    have eq : acc.any (fun a => same ds a x) = acc.any (fun a => a.soname == x.soname) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,same,beq_iff_eq]
      exact exists_congr fun a => and_congr_right fun ha => same_identity uniq (prev ha) hx
    rw [List.length_cons,List.foldl_cons]
    cases hu : x.used
    · apply stable (a := 5 + (1 + (12*xs.length+3))) _ (by omega)
      rw [compose,dispatch,hu,compose]
      rw [show ∀ r, steps (retainMachine ds) RetainOp.body.code 1 r = tick (retainMachine ds) RetainOp.body.code r from fun _ => rfl]
      rw [unused]
      simpa [keep,hu,Select.Mir.retain] using ih acc rest prev (some x) false
    · cases hi : acc.any (fun a => a.soname == x.soname)
      · have sub : acc ++ [x] ⊆ ds := by
          intro y e
          rcases List.mem_append.mp e with e|e
          · exact prev e
          · simpa [List.mem_singleton.mp e] using hx
        rw [show 12*(xs.length+1)+3 = 5 + (4 + (3 + (12*xs.length+3))) by omega,
          compose,dispatch,hu,compose,used,eq,hi,compose,fresh]
        simpa [keep,hu,hi,Select.Mir.retain] using ih _ rest sub (some x) false
      · apply stable (a := 5 + (4 + (1 + (12*xs.length+3)))) _ (by omega)
        rw [compose,dispatch,hu,compose,used,eq,hi,compose]
        rw [show ∀ r, steps (retainMachine ds) RetainOp.body.code 1 r = tick (retainMachine ds) RetainOp.body.code r from fun _ => rfl]
        rw [duplicate]
        simpa [keep,hu,hi,Select.Mir.retain] using ih acc rest prev (some x) true

theorem retention (ds : List Library) (uniq : (ds.map Library.id).Nodup) :
    run RetainOp.body (retainMachine ds) (3+(12*ds.length+3)) ⟨[],[],none,false⟩ =
      .stopped ⟨[],retained ds,none,false⟩ := by
  rw [run,compose]
  exact loop ds uniq ds [] (fun _ h => h) (by simp) none false

theorem retainedText {text : String} (ok : RetainOp.body.valid text)
    (ds : List Library) (uniq : (ds.map Library.id).Nodup) :
    execute (retainMachine ds) RetainOp.body.dict text RetainOp.body.signature
        (3+(12*ds.length+3)) ⟨[],[],none,false⟩ =
      .stopped ⟨[],retained ds,none,false⟩ := by
  rw [raw ok,retention ds uniq]

end Relr.Dynamic.Rust
