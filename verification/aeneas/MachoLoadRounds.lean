import MachoLoadLater

/-! Bald searches archives in rounds. After each round, the objects that were read can ask for more archives. The next round begins with all files that were read, the archive members that are
left, and those of the new archives. `round_by_round` proves that this gives the same files as one run of the Lean linker with all archives, which is what it does after each round. -/
open CoreLink MachoLink
open MachoLoadRun MachoLoadLeft MachoLoadLater
open MachoLoading (World State)
namespace MachoLoadRounds

/-- Files read in a round, and what the next one begins with. Those can come in any order. -/
def Begins (e z : List Candidate) (placed : List Nat) (e' : List Candidate) : Prop := (∀ c ∈ e', c.always = true) ∧ Stand e z placed e'

theorem same_files {e z e' z' : List Candidate} {M : Nat → Nat → Prop} (same : ∀ {m k}, M m k → file e z m = file e' z' k) {ms ks : List Nat} (h : List.Forall₂ M ms ks) :
    ms.map (file e z) = ks.map (file e' z') := by
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons,List.map_cons,same one,ih]

/-- Both runs of the first round load the same members. -/
theorem same_members {e z1 z2 : List Candidate} {ms ks : List Nat} (h : List.Forall₂ (First e z1 z2) ms ks) (m : Nat) (lt : m < z1.length) : m ∈ ms ↔ m ∈ ks := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    rw [List.mem_cons,List.mem_cons,ih]
    refine or_congr_left ?_
    rcases one with ⟨rfl,_⟩ | ⟨q,_,rfl,rfl⟩
    · rfl
    · rw [List.length_append]; omega

theorem same_rest {z : List Candidate} {ms ks : List Nat} (h : ∀ m < z.length, m ∈ ms ↔ m ∈ ks) : rest z (fun m => decide (m ∈ ks)) = rest z (fun m => decide (m ∈ ms)) := by
  unfold rest kept
  congr 1
  refine List.filter_congr fun x hx => ?_
  exact congrArg (!·) (decide_eq_decide.mpr (h _ (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hx)).1).symm)

/-- What is left keeps its order. -/
theorem rest_part (z : List Candidate) (gone : Nat → Bool) : (rest z gone).Sublist z := by
  have : ((kept z gone).map (·.1)).Sublist (z.zipIdx.map (·.1)) := List.filter_sublist.map _
  rwa [List.zipIdx_map_fst] at this

/-- **Loading in rounds is loading at once.** `r1` is the first round with the archive members `z1`. `start2` knows more libraries than `start1`, but none of them comes before a member of `z1`. `ra` is one run with
all archives. A run that begins with the files of `r1` (`e'`), the members of `z1` that are left, and `z2` adds the same files (`new`) in the same order. -/
theorem round_by_round {start1 start2 r1 ra : Resolved} {e z1 z2 : List Candidate} {pools1 pools2 : List (List Candidate)} {roots : List String} {rules : Rules} (few : rules.overrides = false)
    (line : rules.byPlace = false) (split1 : pools1.flatten.zipIdx.map (fun (c,place) => { c with place }) = e ++ z1) (split2 : pools2.flatten.zipIdx.map (fun (c,place) => { c with place }) = e ++ (z1 ++ z2))
    (he : ∀ c ∈ e, c.always = true) (h1 : ∀ c ∈ z1, c.always = false) (h2 : ∀ c ∈ z2, c.always = false) (sorted : (offers (z1 ++ z2)).Pairwise fun a b => a.2.2 ≤ b.2.2)
    (new1 : start1.table = {}) (none1 : start1.files = #[]) (new2 : start2.table = {}) (none2 : start2.files = #[]) (agree : ∀ x ∈ offers z1, provided start2 x.1 x.2.2 = provided start1 x.1 x.2.2)
    (ok1 : Resolved.run start1 pools1 roots rules = .ok r1) (ok2 : Resolved.run start2 pools2 roots rules = .ok ra) :
    ∃ placed : List Nat, r1.files.toList.map some = placed.map (fun m => (file e z1 m).file.toOption) ∧
      ∀ {e' : List Candidate} {pools3 : List (List Candidate)} {rb : Resolved}, Begins e z1 placed e' →
        pools3.flatten.zipIdx.map (fun (c,place) => { c with place }) = e' ++ (rest z1 (fun m => decide (m ∈ placed)) ++ z2) → Resolved.run start2 pools3 roots rules = .ok rb →
        ∃ new, ra.files.toList.map some = r1.files.toList.map some ++ new ∧ rb.files.toList.map some = e'.map (·.file.toOption) ++ new := by
  have hz : ∀ c ∈ z1 ++ z2, c.always = false := fun c hc => (List.mem_append.mp hc).elim (h1 c) (h2 c)
  have sorted1 : (offers z1).Pairwise fun a b => a.2.2 ≤ b.2.2 := by rw [offers_append] at sorted; exact (List.pairwise_append.mp sorted).1
  obtain ⟨t1,_,run1,files1⟩ := run_is few line split1 he h1 sorted1 new1 none1 ok1
  obtain ⟨t,_,run2,files2⟩ := run_is few line split2 he hz sorted new2 none2 ok2
  -- One run with all archives begins with the first round.
  have two : (names (z1 ++ z2)).length = (names z1).length + ((names (z1 ++ z2)).length - (names z1).length) := by rw [names_append,List.length_append]; omega
  rw [two,List.range_eq_range',← List.range'_append_1,Nat.zero_add,List.map_append,← List.append_assoc,← List.append_assoc,MachoLoading.go_append rfl] at run2
  obtain ⟨⟨s,left⟩,run2,more⟩ := bind_ok.mp run2
  rw [List.append_assoc,← List.range_eq_range'] at run2
  obtain ⟨t1',_,run1',placed,_⟩ := first_round agree (plain_same roots) run2
  rw [run1] at run1'
  cases run1'
  have first := MachoLoadTraced.round_leaves (files := others e (z1 ++ z2)) (wants := roots.filterMap (setting start2 e (z1 ++ z2)).number) (names_ := List.range (names z1).length)
    (fun m hm => (List.mem_range'_1.mp hm).1) (fun i => by simp [World.work,others]) (fun m => by simp [World.work,others]) (fun m => by simp [World.work,others]) (fun i => by simp [World.work]) run2
  have whole := kept_append (z2 := z2) (gone := Gone s) fun m lt h => loaded_low first (fun i => List.mem_range.mp) m lt (by simpa using h)
  refine ⟨t1.placed,files1,fun {e' pools3 rb} begins split3 ok3 => ?_⟩
  have firsts_ : s.placed.map (file e (z1 ++ z2)) = t1.placed.map (file e z1) := same_files first_file placed
  rw [same_rest (same_members placed),← whole] at split3
  have stand : Stand e (z1 ++ z2) s.placed e' := fun x => by
    rw [begins.2 x]
    have side : (∃ m ∈ s.placed, (file e (z1 ++ z2) m).summary = x) ↔ ∃ c ∈ s.placed.map (file e (z1 ++ z2)), c.summary = x := by simp
    rw [side,firsts_]; simp
  have part := rest_part (z1 ++ z2) (Gone s)
  have hz3 : ∀ c ∈ rest (z1 ++ z2) (Gone s), c.always = false := fun c hc => hz c (part.subset hc)
  have sorted3 := sorted_part part sorted
  obtain ⟨t3,_,run3,files3⟩ := run_is few line split3 begins.1 hz3 sorted3 new2 none2 ok3
  obtain ⟨new,new',a,b,all⟩ := later_round first stand more run3
  refine ⟨new.map fun m => (file e (z1 ++ z2) m).file.toOption,?_,?_⟩
  · rw [files2,files1,a,List.map_append]
    congr 1
    have := congrArg (List.map fun c : Candidate => c.file.toOption) firsts_
    rw [List.map_map,List.map_map] at this; exact this
  · rw [files3,b,List.map_append]
    congr 1
    · have := congrArg (List.map fun c : Candidate => c.file.toOption) (others_are (e := e') (z := rest (z1 ++ z2) (Gone s)))
      rw [List.map_map] at this; exact this
    · have same := same_files (e := e) (e' := e') (fun h => (later_file h).1) all
      have := congrArg (List.map fun c : Candidate => c.file.toOption) same
      rw [List.map_map,List.map_map] at this; exact this.symm

#print axioms round_by_round
end MachoLoadRounds
