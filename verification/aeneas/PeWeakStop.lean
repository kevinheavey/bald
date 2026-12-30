import PeWeakAll

/-! Another weak name's anti-dependency is no way to a definition. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_weak
open core.iter.traits.iterator
open PartialLoop (bound)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A map's entries, one after another. -/
theorem over_entries {K V S B X : Type} (pack : std.collections.hash.map.Iter K V → S → X) {body : X → Result (ControlFlow X B)} (inv : List (K × V) → S → Prop) (post : B → Prop)
    (step : ∀ i x xs s r, i = x::xs → inv (x::xs) s → body (pack i s) = ok r → ∃ s', r = .cont (pack xs s') ∧ inv xs s')
    (stop : ∀ i s r, i = [] → inv [] s → body (pack i s) = ok r → ∃ b, r = .done b ∧ post b)
    {xs : List (K × V)} {s : S} {b : B} (start : inv xs s) (h : loop body (pack xs s) = ok b) : post b := by
  have unroll (x : X) : loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
    rw [loop.eq_def]
    exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)
  induction xs generalizing s with
  | nil =>
    rw [unroll] at h
    obtain ⟨r,one,h⟩ := bound h
    obtain ⟨b',rfl,p⟩ := stop _ _ _ rfl start one
    cases ok_injective h
    exact p
  | cons x xs ih =>
    rw [unroll] at h
    obtain ⟨r,one,h⟩ := bound h
    obtain ⟨s',rfl,i⟩ := step _ _ _ _ _ rfl start one
    exact ih i h

/-- An alias to `m` leads nowhere: `m` is an anti-dependency, and `ask` finds no definition of it. -/
noncomputable def Stopped (anti : Table (Alias × Std.Usize × Std.Usize)) (ask : Bytes → Bool) (m : Bytes) : Bool := (find anti m).isSome && !ask m

theorem contains_table {V : Type} {m : Table V} {n : Bytes} {b} (h : std.collections.hash.map.HashMap.contains_key (Shared0T.Insts.CoreBorrowBorrow Bytes)
    (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n = ok b) : b = (find m n).isSome := by
  obtain ⟨o,get,h⟩ := bound h
  rw [← get_ok get]
  exact (ok_injective h).symm

theorem noted_ok {T1 : Type} {inst : core.ops.function.Fn T1 Bytes Bool} {resolved : T1} {ask : Bytes → Bool} (asks : ∀ n b, inst.call resolved n = ok b → ask n = b)
    {anti : Table (Alias × Std.Usize × Std.Usize)} {xs : List (Bytes × Bytes)} {acc v : alloc.vec.Vec (Bytes × Bytes)}
    (h : Selection.stop_anti_chains_and_report_loop0 inst xs anti resolved acc = ok v) : v.val = acc.val ++ xs.filter fun e => Stopped anti ask e.2 := by
  unfold Selection.stop_anti_chains_and_report_loop0 at h
  refine over_entries (fun i (s : alloc.vec.Vec (Bytes × Bytes)) => (i,s)) (fun rest s => s.val ++ rest.filter (fun e => Stopped anti ask e.2) = acc.val ++ xs.filter fun e => Stopped anti ask e.2)
    (fun v => v.val = _) ?_ ?_ rfl h
  · rintro i ⟨n,m⟩ rest s r rfl inv step
    change Selection.stop_anti_chains_and_report_loop0.body inst anti resolved ((n,m)::rest) s = ok r at step
    unfold Selection.stop_anti_chains_and_report_loop0.body at step
    obtain ⟨⟨o,i'⟩,next,step⟩ := bound step
    cases ok_injective next
    obtain ⟨b,has,step⟩ := bound step
    have has := contains_table has
    rw [← inv,List.filter_cons]
    cases b with
    | false =>
      cases ok_injective step
      exact ⟨s,rfl,by simp [Stopped,← has]⟩
    | true =>
      obtain ⟨b1,asked,step⟩ := bound step
      have asked := asks _ _ asked
      cases b1 with
      | true =>
        cases ok_injective step
        exact ⟨s,rfl,by simp [Stopped,asked]⟩
      | false =>
        obtain ⟨s',push,step⟩ := bound step
        cases ok_injective step
        exact ⟨s',rfl,by rw [PartialLoop.pushed _ push]; simp [Stopped,← has,asked]⟩
  · rintro i s r rfl inv step
    change Selection.stop_anti_chains_and_report_loop0.body inst anti resolved [] s = ok r at step
    unfold Selection.stop_anti_chains_and_report_loop0.body at step
    obtain ⟨⟨o,i'⟩,next,step⟩ := bound step
    cases ok_injective next
    cases ok_injective step
    exact ⟨s,rfl,by simpa using inv⟩

theorem turned_ok {T2 : Type} {inst : core.ops.function.FnMut T2 (Bytes × Bytes) Unit} {blocked : T2} {i : alloc.vec.into_iter.IntoIter (Bytes × Bytes)} {xs : List (Bytes × Bytes)}
    {m m' : Table Bytes} (y : (IteratorVecIntoIter (Bytes × Bytes)).Yields i xs) (h : Selection.stop_anti_chains_and_report_loop1 inst i m blocked = ok m') :
    ∀ n, find m' n = if n ∈ xs.map (·.1) then some n else find m n := by
  unfold Selection.stop_anti_chains_and_report_loop1 at h
  refine PartialPicks.sweeps (fun i (s : Table Bytes × T2) => (i,s.1,s.2)) (fun rest s => ∀ n, (if n ∈ rest.map (·.1) then some n else find s.1 n) = if n ∈ xs.map (·.1) then some n else find m n)
    (fun m' => ∀ n, find m' n = if n ∈ xs.map (·.1) then some n else find m n) ?_ ?_ y (s := (m,blocked)) (fun _ => rfl) h
  · rintro i j ⟨a,b⟩ rest ⟨t,c⟩ r next inv step
    change Selection.stop_anti_chains_and_report_loop1.body inst i t c = ok r at step
    unfold Selection.stop_anti_chains_and_report_loop1.body at step
    obtain ⟨p,next',step⟩ := bound step
    cases ok_injective (next'.symm.trans next)
    obtain ⟨⟨_,c'⟩,_,step⟩ := bound step
    obtain ⟨⟨_,t'⟩,inserted,step⟩ := bound step
    cases ok_injective step
    refine .inl ⟨(t',c'),rfl,fun n => ?_⟩
    rw [← inv n]
    dsimp only
    rw [insert_ok (fun a b => compares a b) inserted]
    rw [List.map_cons]
    by_cases e : n = a
    · subst e; simp
    · simp only [e,List.mem_cons,false_or,ite_false]
  · rintro i j ⟨t,c⟩ r next inv step
    change Selection.stop_anti_chains_and_report_loop1.body inst i t c = ok r at step
    unfold Selection.stop_anti_chains_and_report_loop1.body at step
    obtain ⟨p,next',step⟩ := bound step
    cases ok_injective (next'.symm.trans next)
    cases ok_injective step
    exact ⟨t,rfl,fun n => by simpa using inv n⟩

/-- **`stop_anti_chains`: a name whose alias leads nowhere means itself, which is nothing.** All others stay, and pairs of `/alternatename:` that lead nowhere are dropped. -/
theorem stopped_ok {T1 T2 : Type} {inst : core.ops.function.Fn T1 Bytes Bool} {report : core.ops.function.FnMut T2 (Bytes × Bytes) Unit} {resolved : T1} {blocked : T2} {ask : Bytes → Bool}
    (asks : ∀ n b, inst.call resolved n = ok b → ask n = b) {s s' : Selection} {alternates alternates' : alloc.vec.Vec (Bytes × Bytes)} (once : Once s.names)
    (h : Selection.stop_anti_chains_and_report inst report s alternates resolved blocked = ok (s',alternates')) :
    (∀ n, find s'.names n = (find s.names n).map fun m => if Stopped s.anti ask m then n else m) ∧ alternates'.val = alternates.val.filter fun p => !Stopped s.anti ask p.2 := by
  unfold Selection.stop_anti_chains_and_report at h
  obtain ⟨b,empty,h⟩ := bound h
  have empty : b = s.anti.entries.isEmpty := (ok_injective empty).symm
  cases b with
  | true =>
    cases ok_injective h
    have none_ : ∀ m, Stopped s.anti ask m = false := fun m => by simp [Stopped,find,List.isEmpty_iff.mp empty.symm]
    exact ⟨fun n => by simp [none_],by simp [none_]⟩
  | false =>
  obtain ⟨alt,kept_,h⟩ := bound h
  obtain ⟨iter,into,h⟩ := bound h
  cases ok_injective into
  obtain ⟨stopped,noted,h⟩ := bound h
  have noted := noted_ok asks noted
  obtain ⟨i1,into,h⟩ := bound h
  cases ok_injective into
  obtain ⟨hm,turned,h⟩ := bound h
  have turned := turned_ok (.ofVec stopped) turned
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  cases ok_injective h
  refine ⟨fun n => ?_,?_⟩
  · rw [turned]
    have has : n ∈ stopped.val.map (·.1) ↔ ∃ m, find s.names n = some m ∧ Stopped s.anti ask m = true := by
      rw [noted]
      simp only [show (alloc.vec.Vec.new (Bytes × Bytes)).val = [] from rfl,List.nil_append,List.mem_map,List.mem_filter]
      constructor
      · rintro ⟨⟨n',m⟩,⟨mem,w⟩,rfl⟩
        exact ⟨m,(once_find once).mp ((core.slice.Slice.ties s.names.entries).property.mem_iff.mp mem),w⟩
      · rintro ⟨m,get,w⟩
        exact ⟨(n,m),⟨(core.slice.Slice.ties s.names.entries).property.mem_iff.mpr ((once_find once).mpr get),w⟩,rfl⟩
    simp only [has]
    cases get : find s.names n with
    | none => simp
    | some m => by_cases w : Stopped s.anti ask m = true <;> simp [w]
  · have one : ∀ (x : Bytes × Bytes) r, (Selection.stop_anti_chains_and_report.closure.Insts.CoreOpsFunctionFnMutTupleShared10PairShared4SliceU8Shared5SliceU8Bool inst report).call_mut
        (s.anti,resolved) x = ok r → r = (!Stopped s.anti ask x.2,(s.anti,resolved)) := by
      rintro ⟨a,t⟩ r call
      change Selection.stop_anti_chains_and_report.closure.Insts.CoreOpsFunctionFnMutTupleShared10PairShared4SliceU8Shared5SliceU8Bool.call_mut inst report (s.anti,resolved) (a,t) = ok r at call
      unfold Selection.stop_anti_chains_and_report.closure.Insts.CoreOpsFunctionFnMutTupleShared10PairShared4SliceU8Shared5SliceU8Bool.call_mut at call
      obtain ⟨b,has,call⟩ := bound call
      have has := contains_table has
      cases b with
      | false => cases ok_injective call; unfold Stopped; rw [← has]; rfl
      | true =>
        obtain ⟨b1,asked,call⟩ := bound call
        cases ok_injective call
        unfold Stopped; rw [← has,asks _ _ asked]; cases b1 <;> rfl
    obtain ⟨p,calls,made⟩ := PartialPicks.retained (fun x r call => by rw [one x r call]) kept_
    rw [made]
    exact List.filter_congr fun x mem => congrArg Prod.fst (one x _ (calls x mem))
#print axioms stopped_ok

end PeWeakRust
