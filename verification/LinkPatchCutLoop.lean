import LinkPatchShift

/-! The nested cursors in bald-input-patch-spans::gap_copies.
`ds` is the suffix beginning at the Rust deletion index. All
arithmetic here uses natural numbers. At a successful step the
bounds on the section limit the two cursor updates and the checked
subtraction. The input u32 range endpoints are widened to usize. -/
namespace LinkPatch.Relax.Cursor

structure Span where
  start : Nat
  stop : Nat
  dest : Nat

def total (ds : Cuts) := (ds.map fun d => d.stop-d.start).sum

def drain (n limit : Nat) : Nat → Nat → Cuts → Option (Nat × Cuts)
  | _, gone, [] => some (gone,[])
  | prev, gone, d :: ds =>
    if d.start ≥ limit ∧ limit < n then some (gone,d::ds)
    else if d.start < prev ∨ limit < d.stop ∨ d.stop ≤ d.start then none
    else drain n limit d.stop (gone + (d.stop - d.start)) ds

def emit (lo hi gone : Nat) : List Span :=
  if lo < hi then [⟨lo,hi,lo-gone⟩] else []

def scan (n : Nat) : Nat → Nat → Cuts → List Window → Option (List Span)
  | _, _, _, [] => some []
  | pos, gone, ds, w :: ws => do
    if w.start < pos ∨ w.stop < w.start ∨ n < w.stop then none
    if pos < w.start ∧ pos < gone then none
    let (count,rest) ← drain n w.stop w.start gone ds
    return emit pos w.start gone ++ (← scan n w.stop count rest ws)

def run (n : Nat) (ws ds : Cuts) := scan n 0 0 ds (ws ++ [⟨n,n⟩])

def Inside (ws ds : Cuts) := ∀ d ∈ ds, d.start < d.stop ∧
  ∃ w ∈ ws, w.start ≤ d.start ∧ d.stop ≤ w.stop

variable {n prev pos : Nat} {w : Window} {ws ds : Cuts}

theorem after (sorted : valid n pos ds) : ∀ d ∈ ds, pos ≤ d.start ∧ d.stop ≤ n := by
  induction ds generalizing pos with
  | nil => simp
  | cons d ds ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at sorted
    refine List.forall_mem_cons.mpr ⟨⟨sorted.1.1,sorted.1.2.2⟩,fun x mem => ?_⟩
    have := ih sorted.2 x mem
    omega

private theorem later (bound : valid n w.stop ds) (fits : Inside (w::ws) ds) : Inside ws ds := by
  intro d mem
  obtain ⟨positive,x,place,left,right⟩ := fits d mem
  rcases List.mem_cons.mp place with rfl | rest
  · have := after bound d mem
    omega
  exact ⟨positive,x,rest,left,right⟩

/-- Each visit consumes precisely the prefix in this window. A
deletion starting at its end belongs to a later window. -/
theorem consumed (stop : w.stop ≤ n) (next : valid n w.stop ws)
    (sorted : valid n prev ds) (fits : Inside (w::ws) ds)
    (gone : Nat) :
    ∃ here rest, ds = here ++ rest ∧
      drain n w.stop prev gone ds = some (gone + total here, rest) ∧
      (∀ d ∈ here, d.stop ≤ w.stop) ∧ valid n w.stop rest ∧ Inside ws rest := by
  induction ds generalizing prev gone with
  | nil =>
    exact ⟨[],[],rfl,rfl,by simp,decide_eq_true stop,by simp [Inside]⟩
  | cons d ds ih =>
    have head := after sorted d List.mem_cons_self
    obtain ⟨positive,x,mem,lo,hi⟩ := fits d List.mem_cons_self
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at sorted
    by_cases halt : d.start ≥ w.stop ∧ w.stop < n
    · have rest : valid n w.stop (d::ds) := by
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨halt.1,sorted.1.2⟩,sorted.2⟩
      exact ⟨[],_,rfl,by simp [drain,halt,total],by simp,rest,later rest fits⟩
    have within : d.stop ≤ w.stop := by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact hi
      have := after next x tail
      omega
    obtain ⟨here,rest,split,step,ends,ready,future⟩ :=
      ih sorted.2 (fun t m => fits t (List.mem_cons_of_mem _ m)) (gone + (d.stop-d.start))
    have good : ¬ (d.start < prev ∨ w.stop < d.stop ∨ d.stop ≤ d.start) := by omega
    refine ⟨d::here,rest,by rw [split]; rfl,?_,List.forall_mem_cons.mpr ⟨within,ends⟩,ready,future⟩
    simp [drain,halt,good,step,total,Nat.add_assoc]

end LinkPatch.Relax.Cursor
