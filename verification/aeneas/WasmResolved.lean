import WasmLinks

/-! The Lean linker's selection (`resolveIn`) in the terms of the proofs about order. -/
open WasmLink WasmLink.Meaning CoreLink
namespace WasmReplay

/-- What a map holds after a fold that puts some of the entries of another into it. -/
theorem folded {α β : Type} (f : α → Option β) (F : Std.HashMap String β → String → α → Std.HashMap String β) (is : ∀ c n k, F c n k = match f k with | some r => c.insert n r | none => c)
    (m : Std.HashMap String α) (z : String) : (m.fold F {})[z]? = (m[z]?).bind f := by
  rw [show F = fun c n k => match f k with | some r => c.insert n r | none => c from funext fun c => funext fun n => funext fun k => is c n k]
  rw [Std.HashMap.fold_eq_foldl_toList]
  have all : ∀ (l : List (String × α)) (c : Std.HashMap String β), l.Pairwise (fun a b => (a.1 == b.1) = false) →
      (l.foldl (fun c b => match f b.2 with | some r => c.insert b.1 r | none => c) c)[z]? = match l.find? (·.1 == z) with
        | some e => (f e.2).or c[z]?
        | none => c[z]? := by
    intro l
    induction l with
    | nil => intro c _; rfl
    | cons e l ih =>
      intro c apart
      obtain ⟨a,b⟩ := List.pairwise_cons.mp apart
      rw [List.foldl_cons,ih _ b,List.find?_cons]
      by_cases same_ : e.1 = z
      · subst same_
        have : l.find? (·.1 == e.1) = none := List.find?_eq_none.mpr fun x mx h => by
          have := a x mx
          rw [beq_iff_eq.mp h] at this
          simp at this
        rw [this]
        cases h : f e.2 <;> simp [h]
      · have : (e.1 == z) = false := by simpa using same_
        rw [this]
        have old : (match f e.2 with | some r => c.insert e.1 r | none => c)[z]? = c[z]? := by
          cases f e.2 with
          | none => rfl
          | some r => simp [Std.HashMap.getElem?_insert,same_]
        simp only [old]
  rw [all _ _ Std.HashMap.distinct_keys_toList]
  cases h : m[z]? with
  | none =>
    have : m.toList.find? (·.1 == z) = none := List.find?_eq_none.mpr fun x mx e => by
      have := (Std.HashMap.mem_toList_iff_getElem?_eq_some (k := x.1) (v := x.2)).mp mx
      rw [beq_iff_eq.mp e,h] at this; cases this
    rw [this]; simp
  | some v =>
    have mem : (z,v) ∈ m.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
    cases e : m.toList.find? (·.1 == z) with
    | none => exact absurd (List.find?_eq_none.mp e _ mem) (by simp)
    | some x =>
      have k := beq_iff_eq.mp (List.find?_some (p := fun x : String × α => x.1 == z) e)
      have := (Std.HashMap.mem_toList_iff_getElem?_eq_some (k := x.1) (v := x.2)).mp (List.mem_of_find?_eq_some e)
      rw [k,h] at this
      cases this
      simp

/-- Work can be done in two parts. -/
theorem Runs.append {b : List Task} {mid r : Loading × Pool Task} {s : Loading} {pool : Pool Task} {a : List Task} (one : Runs s pool a mid) (two : Runs mid.1 mid.2 b r) : Runs s pool (a ++ b) r := by
  unfold Runs Walk.run at one two ⊢
  have all : ∀ {t p front back}, Loading.walk.go t p front back = .ok mid → back = [] → Loading.walk.go t p (front ++ b) [] = .ok r := by
    intro t p front back
    fun_induction Walk.go Loading.walk t p front back with
    | case1 s pool => intro h _; cases h; exact two
    | case2 => intro _ h; cases h
    | case3 => intro h; cases h
    | case4 s pool back e front t asked step q deep ih =>
      intro h none_
      rw [List.cons_append,Walk.go]
      simp only [step]
      rw [ite_eq_left deep]
      have := ih h none_
      rwa [List.append_assoc] at this
    | case5 s pool back e front t asked step q deep ih => exact absurd rfl deep
  exact all one rfl

/-- Only a shared library supplies names. -/
def Unsupplied (s : Loading) : Prop := ∀ z : String, (s.names.getD z {}).supplied = none

theorem Unsupplied.insert {s : Loading} (h : Unsupplied s) {k : Known} (none_ : k.supplied = none) (w : String) {t : Loading} (e : t.names = s.names.insert w k) : Unsupplied t := by
  intro z
  rw [e,Std.HashMap.getD_insert]
  split
  · exact none_
  · exact h z

theorem Unsupplied.need {s : Loading} (h : Unsupplied s) (z : String) : Unsupplied (s.need z).1 := h.insert (k := {s.names.getD z {} with needed := true}) (h z) z rfl

theorem Unsupplied.step {s t : Loading} {e : Task} {asked : List Nat} (h : Unsupplied s) (run : Loading.step s e = .ok (t,asked)) (other : ∀ z w, e ≠ .supply z w) : Unsupplied t := by
  cases e with
  | start o direct => cases run; exact h
  | finish => simp only [Loading.step] at run; split at run <;> cases run; exact h
  | supply z w => exact absurd rfl (other z w)
  | need z =>
    have : t = (s.need z).1 := by rw [show s.need z = (t,asked) from Except.ok.inj run]
    rw [this]; exact h.need z
  | wrap z =>
    have run : (if s.names.contains z then s.need ("__wrap_" ++ z) else (s,[])) = (t,asked) := Except.ok.inj run
    split at run
    · have : t = (s.need ("__wrap_" ++ z)).1 := by rw [run]
      rw [this]; exact h.need _
    · cases run; exact h
  | offer z m =>
    have run : s.offer z m = (t,asked) := Except.ok.inj run
    unfold Loading.offer at run
    simp only at run
    split at run <;> cases run
    · exact h
    · exact h.insert (k := {s.names.getD z {} with member := some m, late := _}) (h z) z rfl
  | symbol i =>
    have run : s.symbol i = .ok (t,asked) := run
    cases top : s.reading with
    | nil => unfold Loading.symbol at run; simp only [top] at run; cases run
    | cons j js =>
    cases at_ : Link.symbol? {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i) with
    | none => unfold Loading.symbol at run; simp only [top,at_] at run; cases run
    | some sy =>
    cases seen : isGlobal sy with
    | false =>
      have hidden : Symbol.isLocal sy = true ∨ sy.kind = .section_ := by simpa only [isGlobal,Bool.not_eq_false',decide_eq_true_iff] using seen
      unfold Loading.symbol at run
      simp only [top,at_] at run
      rw [ite_eq_left hidden] at run
      cases run; exact h
    | true =>
      obtain ⟨a,b,c⟩ := symbol_exact run top rfl at_ seen
      cases d : Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i) with
      | true =>
        rcases (a d).2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact h.insert (k := {s.names.getD sy.name {} with row := some (j,i), supplied := none}) rfl sy.name rfl
        · exact h
      | false =>
        cases w : Symbol.weak sy with
        | true => rw [(b d w).1]; exact h
        | false =>
          have := c d w
          have e : t = (({s with wanted := s.wanted.insertIfNew sy.name (j,i)} : Loading).need sy.name).1 := by rw [this]
          rw [e]; exact Unsupplied.need (s := {s with wanted := _}) h _

def NoSupply (l : List Task) : Prop := ∀ e ∈ l, ∀ z w, e ≠ .supply z w

theorem read_quiet (o : ObjectFile) (direct : Bool) : NoSupply (Meaning.read o direct) := by
  intro e m z w eq
  subst eq
  simp [Meaning.read] at m

theorem Unsupplied.run {s : Loading} {pool : Pool Task} {work : List Task} {r} (h : Unsupplied s) (run : Runs s pool work r) (all : NoSupply work) (kept : ∀ i l, pool.work? i = some l → NoSupply l) : Unsupplied r.1 := by
  obtain ⟨loaded,⟨es,asked,steps,perm,which⟩,_,_⟩ := Walk.run_exact (x := Loading.walk) (t := r.1) (rest := r.2) run
  have quiet : NoSupply es := by
    intro e m
    rcases List.mem_append.mp (perm.mem_iff.mp m) with m | m
    · exact all e m
    · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
      cases k : pool.work? i with
      | none => rw [k] at m; cases m
      | some l => rw [k] at m; exact kept i l k e m
  clear perm run which
  generalize r.1 = t at steps ⊢
  induction steps with
  | none => exact h
  | more one _ ih => exact ih (h.step one (quiet _ (List.mem_cons_self ..))) (fun _ m => quiet _ (List.mem_cons_of_mem _ m))

/-- No shared library is among the inputs. -/
def Unshared (inputs : List Input) : Prop := ∀ x ∈ inputs, ∀ a b c, x ≠ .shared a b c

theorem shelved_quiet : ∀ {inputs : List Input} {start r : Pool Task × List (List Task)}, Unshared inputs → shelveAll start inputs = .ok r →
    (∀ i l, start.1.work? i = some l → NoSupply l) → NoSupply start.2.flatten → (∀ i l, r.1.work? i = some l → NoSupply l) ∧ NoSupply r.2.flatten := by
  intro inputs
  induction inputs with
  | nil => intro start r _ run a b; cases run; exact ⟨a,b⟩
  | cons x inputs ih =>
    intro start r plain run a b
    obtain ⟨pool,work⟩ := start
    unfold shelveAll at run
    rw [List.foldlM_cons] at run
    have plain' : Unshared inputs := fun x m => plain x (List.mem_cons_of_mem _ m)
    cases x with
    | object o =>
      refine ih plain' run a ?_
      intro e m
      rcases List.mem_append.mp (by simpa only [List.flatten_cons] using m) with m | m
      · exact read_quiet o true e m
      · exact b e m
    | shared p m l => exact absurd rfl (plain _ (List.mem_cons_self ..) p m l)
    | archive path members whole =>
      cases whole with
      | true =>
        refine ih plain' run a ?_
        intro e m
        rcases List.mem_append.mp (by simpa only [List.flatten_cons] using m) with m | m
        · obtain ⟨o,_,m⟩ := List.mem_flatMap.mp m
          exact read_quiet o true e m
        · exact b e m
      | false =>
        refine ih plain' run ?_ ?_
        · intro i l h
          unfold Pool.work? at h
          simp only [Array.getElem?_append] at h
          split at h
          · exact a i l h
          · rw [Array.getElem?_map] at h
            cases k : members[i - pool.size]? with
            | none => rw [k] at h; cases h
            | some o => rw [k] at h; cases h; exact read_quiet o false
        · intro e m
          rcases List.mem_append.mp (by simpa only [List.flatten_cons] using m) with m | m
          · obtain ⟨l,ml,m⟩ := List.mem_flatten.mp m
            obtain ⟨k,lt,rfl⟩ := List.mem_mapIdx.mp ml
            obtain ⟨sym,_,rfl⟩ := List.mem_map.mp m
            exact fun _ _ h => nomatch h
          · exact b e m

theorem idle {α β : Type} (a : Array α) (x : β) : a.foldl (fun b _ => b) x = x := by
  rw [← Array.foldl_toList]
  induction a.toList with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Without stub libraries there is nothing to load for them. -/
theorem no_stubs {stubs : Std.HashMap String (List String)} (none_ : stubs.isEmpty = true) (n : Nat) (done : Std.HashSet String) (s : Loading) (pool : Pool Task) :
    loadStubs stubs n done s pool = .ok ([],s) := by
  cases n with
  | zero => rfl
  | succ n =>
    have never : ∀ z, stubs.contains z = false := fun z => Std.HashMap.contains_of_isEmpty none_
    have same : ∀ {α β : Type} (o : Option α) (x : β), (o.elim x fun _ => x) = x := fun o _ => by cases o <;> rfl
    unfold loadStubs
    simp only [never,Bool.false_eq_true,false_and,ite_false,List.forIn_pure_yield_eq_foldl]
    simp [same,idle]
    rfl

/-- **What the Lean linker makes of a command without shared and stub libraries and `--wrap`.** `needs` has the names that options ask for. -/
theorem resolved {asked : List String} {o : Options} {inputs : List Input} {l : Link} (run : resolveIn asked o inputs = .ok l) (plain : Unshared inputs) (wraps : o.wraps = [])
    (stubs : o.stubs.isEmpty = true) (right : Chosen l) :
    ∃ more : Bool, CommandLine.Links inputs (o.undefined ++ asked ++ o.entry.toList ++ if more then ["__wasm_call_dtors"] else []) l ∧ l.options = o ∧ ∀ z : String, l.supplied[z]? = none := by
  unfold resolveIn at run
  obtain ⟨⟨pool,work⟩,shelved,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨s1,pool1⟩,one,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨s2,pool2⟩,two,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨stubbed,s3⟩,three,run⟩ := CoreLink.bind_ok.mp run
  rw [no_stubs stubs] at three
  cases three
  obtain ⟨quiet_pool,quiet_work⟩ := shelved_quiet plain shelved (by intro i l h; simp [Pool.work?] at h) (by intro e m; cases m)
  simp only [wraps,List.map_nil,List.append_nil] at two
  -- The names after the inputs are one list.
  obtain ⟨more,two⟩ : ∃ more : Bool, Runs s1 pool1 ((if more then ["__wasm_call_dtors"] else []).map .need) (s2,pool2) := by
    split at two
    · exact ⟨false,two⟩
    · exact ⟨true,two⟩
  have run_ : Runs {multiple := o.multiple} pool (work.reverse.flatten ++ (o.undefined ++ asked ++ o.entry.toList ++ if more then ["__wasm_call_dtors"] else []).map .need) (s2,pool2) := by
    rw [List.map_append,← List.append_assoc]
    exact Runs.append one two
  have clean : Unsupplied s2 := by
    refine Unsupplied.run (r := (s2,pool2)) (s := {multiple := o.multiple}) (fun z => by simp) run_ (fun e m => ?_) quiet_pool
    rcases List.mem_append.mp m with m | m
    · exact quiet_work e (by simpa using m)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact fun _ _ h => nomatch h
  have options_ : {o with exports := o.exports ++ [].filter (!o.exports.contains ·)} = o := by simp
  have l_ := Except.ok.inj run
  refine ⟨more,⟨o.multiple,pool,pool2,work,s2,shelved,run_,by rw [← l_],by rw [← l_],fun z => ?_,right⟩,by rw [← l_]; exact options_,fun z => ?_⟩
  · rw [← l_]
    refine (folded (·.row) _ (fun c n k => by cases k.row <;> rfl) s2.names z).trans ?_
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases s2.names[z]? <;> rfl
  · rw [← l_]
    refine (folded (·.supplied) _ (fun c n k => by cases k.supplied <;> rfl) s2.names z).trans ?_
    have := clean z
    rw [Std.HashMap.getD_eq_getD_getElem?] at this
    cases h : s2.names[z]? with
    | none => rfl
    | some k => rw [h] at this; exact this

#print axioms resolved
end WasmReplay
