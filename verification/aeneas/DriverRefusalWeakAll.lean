import DriverRefusalWeakOrder

/-! Recover the exact call made for a numbered row. Bound tracks a
coarser postcondition, but supplies the needed no-previous-write fact. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_bind_undefined
namespace LinkReference.Equivalence.DriverRefusalWeak
open bald_resolve_types (Global)
open private bound same indexed at_exact from UndefinedNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {σ S : Type} [Foreign σ] [Calls σ] {inst : bind.Surroundings (σ := σ) S} {rules : bind.Rules}

def Written (inst : bind.Surroundings (σ := σ) S) (rules : bind.Rules)
    (g h : Global (σ := σ)) : Prop :=
  g = h ∨ ∃ s at_ id out out' s', bind.bind inst rules s at_ id g out = ok (h,out',s')

private def Trace (inst : bind.Surroundings (σ := σ) S) (rules : bind.Rules)
    (before after : List (Global (σ := σ))) : Prop :=
  ∀ (j : Nat) g h, before[j]? = some g → after[j]? = some h → Written inst rules g h

private theorem at_trace {s s' : S} {at_ i : Std.Usize}
    {gs gs' : Slice (Global (σ := σ))} {out out'} (ran : bind.bind_at inst rules s at_ i gs out = ok (gs',out',s'))
    {start_ : List (Global (σ := σ))} {done : List Nat} (prior : Bound rules start_ gs.val done) (new : i.val ∉ done) :
    Trace inst rules start_ gs.val → Trace inst rules start_ gs'.val := by
  obtain ⟨id,_,ran⟩ := bound ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨⟨g1,out1,s1⟩,step,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases same ran
  by_cases inside : i.val < gs.val.length
  · obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec gs i inside)
    cases same (read.symm.trans run)
    intro trace j g g' was now
    have now : (gs.val.set i.val g1)[j]? = some g' := by simpa using now
    by_cases here : i.val = j
    · subst here
      rw [List.getElem?_set_self inside] at now
      cases now
      have old := prior.2 _ _ _ was (List.getElem?_eq_getElem inside)
      rw [ite_eq_right new] at old
      rw [← old]
      exact .inr ⟨_,_,_,_,_,_,step⟩
    · rw [List.getElem?_set_ne here] at now
      exact trace _ _ _ was now
  · have wrong : Slice.index_mut_usize gs i = fail .arrayOutOfBounds := by
      simp [Slice.index_mut_usize,Slice.index_usize,inside]
    rw [wrong] at read
    simp at read

private theorem trace_loop (static_ : bald_resolve_bind_undefined.Static inst rules) {undefined : Slice Std.Usize} (n : Nat) {a b : Std.Usize}
    (left : b.val - a.val = n) (stop : b.val = undefined.val.length) (once : (undefined.val.map (·.val)).Nodup)
    {start_ : List (Global (σ := σ))} {gs : Slice (Global (σ := σ))} {s : S} {v v1 v2 v3 v4 out}
    (prior : Bound rules start_ gs.val ((undefined.val.take a.val).map (·.val)))
    (ran : bind.bind_all_loop inst ⟨a,b⟩ rules s gs undefined v v1 v2 v3 v4 = ok out) :
    Trace inst rules start_ gs.val → Trace inst rules start_ out.2.1.val := by
  induction n generalizing a gs s v v1 v2 v3 v4 with
  | zero =>
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [bind.bind_all_loop,LoopRounds.last (y := (s,gs,v,v1,v2,v3,v4)) (by simp [bind.bind_all_loop.body,done_])] at ran
    rw [← same ran]
    exact id
  | succ n ih =>
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [bind.bind_all_loop,loop.eq_1] at ran
    simp only [bind.bind_all_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨i,read,body⟩ := bound body
    obtain ⟨⟨gs1,out1,s1⟩,step,body⟩ := bound body
    simp only [uncurry] at body
    cases same body
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp (indexed read)
    have grown : (undefined.val.take j.val).map (·.val) = (undefined.val.take a.val).map (·.val) ++ [i.val] := by
      rw [val,List.take_add_one,List.getElem?_eq_getElem inside,eq]; simp
    have fresh : i.val ∉ (undefined.val.take a.val).map (·.val) := by
      intro m
      have whole := once.sublist ((List.take_sublist j.val undefined.val).map (·.val))
      rw [grown] at whole
      exact (List.nodup_append.mp whole).2.2 _ m _ List.mem_cons_self rfl
    exact fun trace => ih (by omega) (by rw [grown]; exact at_exact static_ step prior fresh) ran (at_trace step prior fresh trace)

/-- A changed row has its own translated bind step. -/
theorem written (static_ : bald_resolve_bind_undefined.Static inst rules) {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup)
    {gs gs' : Slice (Global (σ := σ))} {s s' : S} {out out'}
    (ran : bind.bind_all inst rules s gs undefined out = ok (gs',out',s')) :
    ∀ (j : Nat) g h, gs.val[j]? = some g → gs'.val[j]? = some h → Written inst rules g h := by
  obtain ⟨t,walk_,ran⟩ := bound ran
  have := trace_loop static_ _ rfl (by simp) once (gs := gs) (start_ := gs.val) ⟨rfl,fun i g g' a b => by simp_all⟩ walk_ (fun _ _ _ a b => .inl (Option.some.inj (a.symm.trans b)))
  obtain ⟨s1,gs1,v,v1,v2,v3,v4⟩ := t
  simp only [uncurry] at ran
  cases same ran
  exact this

#print axioms written
end LinkReference.Equivalence.DriverRefusalWeak
