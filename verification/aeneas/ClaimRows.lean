import ClaimStep

/-! The names that a loaded member claims, on the Rust that ships. `claim_multi_names` goes through the rows of the member. For
each name of several archives that a row defines, and for the plain name of a default version, it
records the member unless the name has a provider already. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace ClaimRows
open AppendRows ClaimStep
open SeedNeeds (Table Entry)
open ServeStep (Member range)
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Order := bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder

/-- `c'` is `c` after input `i` claimed these names, in this order. Either a conflict is on record, or there was none. -/
structure After (order : Order) (i : Std.Usize) (claim : Claim) (ks : List Std.Usize) (c c' : Chosen (σ := σ)) : Prop where
  keeps : ∀ n, n ∉ ks → got c' n = got c n
  first : ∀ n ∈ ks, got c' n = some ((got c n).getD (i,claim))
  report : c'.contested.1 = true ∨ c'.contested = c.contested ∧ ∀ n ∈ ks, ∀ j, got c n = some (j,.Picked) → j = i ∨ order.backward j i = ok true
  shadows : c'.group_shadows = c.group_shadows

omit [Calls σ] in
theorem After.none {order} {i : Std.Usize} {claim : Claim} (c : Chosen (σ := σ)) : After order i claim [] c c :=
  ⟨fun _ _ => rfl,by simp,.inr ⟨rfl,by simp⟩,rfl⟩

omit [Calls σ] in
theorem After.trans {order} {i : Std.Usize} {claim : Claim} {ks ls : List Std.Usize} {a b c : Chosen (σ := σ)} (h : After order i claim ks a b)
    (g : After order i claim ls b c) (stays : b.contested.1 = true → c.contested.1 = true) : After order i claim (ks ++ ls) a c := by
  refine ⟨fun n m => ?_,fun n m => ?_,?_,g.shadows.trans h.shadows⟩
  · simp only [List.mem_append,not_or] at m
    rw [g.keeps n m.2,h.keeps n m.1]
  · by_cases k : n ∈ ks
    · by_cases l : n ∈ ls
      · rw [g.first n l,h.first n k]; rfl
      · rw [g.keeps n l,h.first n k]
    · have l : n ∈ ls := (List.mem_append.1 m).resolve_left k
      rw [g.first n l,h.keeps n k]
  · rcases g.report with g' | ⟨ge,gn⟩
    · exact .inl g'
    rcases h.report with h' | ⟨he,hn⟩
    · exact .inl (stays h')
    refine .inr ⟨ge.trans he,fun n m j picked => ?_⟩
    by_cases k : n ∈ ks
    · exact hn n k j picked
    · exact gn n ((List.mem_append.1 m).resolve_left k) j ((h.keeps n k).trans picked)

/-- One name. -/
theorem name_exact {c c' : Chosen (σ := σ)} {order} {i k : Std.Usize} {w : Std.U8} {claim : Claim} (run : Chosen.claim_multi_name c order i claim (k,w) = ok c') :
    After order i claim [k] c c' ∧ (c.contested.1 = true → c'.contested.1 = true) := by
  unfold Chosen.claim_multi_name at run
  replace run := bound run
  obtain ⟨⟨hm,v,a⟩,_,run⟩ := run
  obtain ⟨names,report⟩ := claim_exact run
  have same n : got ({ c with weak_definers := hm, weak_pairs := v, lld_conflict := a } : Chosen (σ := σ)) n = got c n := rfl
  simp only [same] at names report
  refine ⟨⟨fun n m => ?_,fun n m => ?_,?_,(claim_shadows run :)⟩,?_⟩
  · rw [names n,ite_eq_right (by simpa using m)]
  · have e : n = k := List.mem_singleton.1 m
    subst e
    rw [names n]; simp
  · rcases report with ⟨h,e⟩ | h
    · exact .inr ⟨e,fun n m j p => h j (List.mem_singleton.1 m ▸ p)⟩
    · exact .inl h
  · intro h
    rcases report with ⟨_,e⟩ | h'
    · rw [e]; exact h
    · exact h'

section
variable (t : Table) (i : Std.Usize) (s : Member) (order : Order) (claim : Claim)

def fields (c : Chosen (σ := σ)) := (c.shared_commons,c.reasons,c.causal_only,c.triggers,c.read_at,c.library_passes,c.drawing,c.followed,c.released_late,c.missed_late,c.released_needed,c.load_at,c.restart_on_conflict,c.map_walk,c.group_passes,c.weak_definers,c.weak_pairs,c.weak_order,c.providers,c.contested,c.order,c.lld_frontiers,c.lld_omit_member_causes,c.lld_picks,c.lld_conflict,c.last_lld_load,c.lld_shadowed,c.walked,c.drains,c.seeds,c.redefined,c.unproved,c.sweeps,c.group_shadows,c.visit,c.strong_definers)

/-- One step of the loop. Its translation takes the claims field by field. -/
def body (it : core.ops.range.Range Std.Usize) (c : Chosen (σ := σ)) := Chosen.claim_multi_names_loop.body t i s.1 s.2.1 s.2.2 order claim it
  c.shared_commons c.reasons c.causal_only c.triggers c.read_at c.library_passes c.drawing c.followed c.released_late c.missed_late c.released_needed c.load_at c.restart_on_conflict c.map_walk c.group_passes c.weak_definers c.weak_pairs c.weak_order c.providers c.contested c.order c.lld_frontiers c.lld_omit_member_causes c.lld_picks c.lld_conflict c.last_lld_load c.lld_shadowed c.walked c.drains c.seeds c.redefined c.unproved c.sweeps c.group_shadows c.visit c.strong_definers

/-- The names that a row claims. -/
def keys (a : Std.Array (Option (Std.Usize × Std.U8)) 2#usize) : List Std.Usize := (a.val.filterMap id).map Prod.fst

/-- The names that these rows claim. -/
inductive Keys : List Std.Usize → List Std.Usize → Prop
  | nil : Keys [] []
  | cons {r rs a ks} : Chosen.multi_names_at (σ := σ) t s r = ok a → Keys rs ks → Keys (r :: rs) (keys a ++ ks)

theorem row_exact {it it' : core.ops.range.Range Std.Usize} {r : Std.Usize} {c : Chosen (σ := σ)} {y} (next : range.next it = ok (some r,it'))
    (run : body t i s order claim it c = ok y) : ∃ a c', Chosen.multi_names_at (σ := σ) t s r = ok a ∧ y = .cont (it',fields c') ∧
      After order i claim (keys a) c c' ∧ (c.contested.1 = true → c'.contested.1 = true) := by
  unfold body Chosen.claim_multi_names_loop.body at run
  replace run := bound run
  obtain ⟨⟨o,it1⟩,h,run⟩ := run
  cases ok_inj (next.symm.trans h)
  clear h
  replace run := bound run
  obtain ⟨a,names,run⟩ := run
  replace run := bound run
  obtain ⟨x,hx,run⟩ := run
  replace run := bound run
  obtain ⟨y1,hy,run⟩ := run
  have pair : a.val = [x,y1] := by
    unfold Std.Array.index_usize at hx hy
    have two : a.val.length = 2 := by simp
    obtain ⟨u,v,e⟩ := List.length_eq_two.1 two
    simp [e] at hx hy
    rw [e,hx,hy]
  replace run := bound run
  obtain ⟨f,first,run⟩ := run
  have start : ∃ c1 : Chosen (σ := σ), f = fields c1 ∧ After order i claim (x.toList.map Prod.fst) c c1 ∧ (c.contested.1 = true → c1.contested.1 = true) := by
    clear run
    cases x with
    | none => exact ⟨c,(ok_inj first).symm,.none c,id⟩
    | some x =>
      replace first := bound first
      obtain ⟨c1,one,first⟩ := first
      obtain ⟨k,w⟩ := x
      exact ⟨c1,(ok_inj first).symm,name_exact one⟩
  clear first
  obtain ⟨c1,rfl,one,stays⟩ := start
  have all : keys a = x.toList.map Prod.fst ++ y1.toList.map Prod.fst := by
    unfold keys; rw [pair]; cases x <;> cases y1 <;> rfl
  cases y1 with
  | none =>
    refine ⟨a,c1,names,(ok_inj run).symm,?_,stays⟩
    rw [all]; simpa using one
  | some x2 =>
    replace run := bound run
    obtain ⟨c2,two,run⟩ := run
    obtain ⟨k,w⟩ := x2
    obtain ⟨second,stays2⟩ := name_exact two
    refine ⟨a,c2,names,(ok_inj run).symm,?_,stays2 ∘ stays⟩
    rw [all]
    exact one.trans second stays2

theorem last_exact {it it' : core.ops.range.Range Std.Usize} {c : Chosen (σ := σ)} {y} (next : range.next it = ok (none,it'))
    (run : body t i s order claim it c = ok y) : y = .done (fields c) := by
  unfold body Chosen.claim_multi_names_loop.body at run
  replace run := bound run
  obtain ⟨⟨o,it1⟩,h,run⟩ := run
  cases ok_inj (next.symm.trans h)
  exact (ok_inj run).symm

theorem loop_exact {F} (step : ∀ it (c : Chosen (σ := σ)), F (it,fields c) = body t i s order claim it c) :
    ∀ {rs : List Std.Usize} {it : core.ops.range.Range Std.Usize} {c : Chosen (σ := σ)} {y}, Gives range it rs → loop F (it,fields c) = ok y →
      ∃ c' ks, y = fields c' ∧ Keys (σ := σ) t s rs ks ∧ After order i claim ks c c' ∧ (c.contested.1 = true → c'.contested.1 = true) := by
  intro rs
  induction rs with
  | nil =>
    intro it c y gives run
    cases gives with | none next =>
    obtain ⟨r,one,rest⟩ := loop_ok run
    rw [step] at one
    cases last_exact t i s order claim next one
    exact ⟨c,[],rest.symm,.nil,.none c,id⟩
  | cons r rs ih =>
    intro it c y gives run
    cases gives with | @some _ it' _ _ next more =>
    obtain ⟨z,one,rest⟩ := loop_ok run
    rw [step] at one
    obtain ⟨a,c1,names,rfl,first,stays⟩ := row_exact t i s order claim next one
    obtain ⟨c',ks,e,keys_,others,stays'⟩ := ih more rest
    exact ⟨c',_,e,.cons names keys_,first.trans others stays',stays' ∘ stays⟩

/-- The range gives the rows from its start to its end. -/
theorem range_gives (n : Std.Usize) : ∀ (k : Nat) (lo : Std.Usize), lo.val + k = n.val → ∃ rs, Gives range ⟨lo,n⟩ rs ∧
    rs.map (·.val) = List.range' lo.val k := by
  intro k
  induction k with
  | zero =>
    intro lo e
    refine ⟨[],.none (i' := ⟨lo,n⟩) ?_,rfl⟩
    show core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,n⟩ = _
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,show ¬lo.val < n.val by omega]
  | succ k ih =>
    intro lo e
    obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,n⟩ (show lo.val < n.val by omega))
    have v : b.start.val = lo.val + 1 := v
    obtain ⟨rs,gives,rows⟩ := ih b.start (by omega)
    refine ⟨lo :: rs,.some run gives,?_⟩
    rw [List.range'_succ,List.map_cons,rows,v]
end

/-- **What a loaded member claims.** `scan_pick` says how it was chosen. -/
theorem claims_exact {t : Table} {q : Entry} {i : Std.Usize} {s : Member} {c c' : Chosen (σ := σ)} (run : Chosen.claim_multi_names c t q i s = ok c') :
    ∃ scan rs ks, Chosen.scan_pick t q i = ok scan ∧ rs.map (·.val) = List.range (min s.1.val.length s.2.2.val.length) ∧ Keys (σ := σ) t s rs ks ∧
      After t.order i (if scan then .Scan else .Lld) ks c c' ∧ (c.contested.1 = true → c'.contested.1 = true) := by
  obtain ⟨s,s1,s2⟩ := s
  unfold Chosen.claim_multi_names at run
  replace run := bound run
  obtain ⟨order,ho,run⟩ := run
  cases ok_inj (show ok t.order = ok order from ho)
  replace run := bound run
  obtain ⟨scan,pick,run⟩ := run
  replace run := bound run
  obtain ⟨claim,hc,run⟩ := run
  replace run := bound run
  obtain ⟨n,hn,run⟩ := run
  cases ok_inj hn
  replace run := bound run
  obtain ⟨f,looped,run⟩ := run
  have kind : claim = if scan then .Scan else .Lld := by
    cases scan <;> exact (ok_inj hc).symm
  subst kind
  have size : (core.cmp.impls.OrdUsize.min s.len s2.len).val = min s.val.length s2.val.length := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> simp_all [Slice.len]; omega
  obtain ⟨rs,gives,rows⟩ := range_gives (core.cmp.impls.OrdUsize.min s.len s2.len) (min s.val.length s2.val.length) 0#usize (by rw [size]; simp)
  unfold Chosen.claim_multi_names_loop at looped
  obtain ⟨c1,ks,rfl,keys_,after,stays⟩ := loop_exact t i (s,s1,s2) t.order _ (fun _ _ => rfl) gives looped
  cases ok_inj run
  refine ⟨scan,rs,ks,pick,?_,keys_,after,stays⟩
  rw [rows,List.range_eq_range']; rfl
#print axioms claims_exact
end ClaimRows
