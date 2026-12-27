/-! Section search in bald-resolve-section-names, for links without a placement script.
Model the masks by their members. A file step is its fetch_or in join order.
Its relaxed load may miss any subset of the earlier hits. Names are already
read from the section table. A missing cached length admits the row. -/
namespace LinkMarkerSearch
abbrev Name := List Nat

def group : Name → Nat
  | [] => 0
  | c :: _ =>
    if c = 95 ∨ 65 ≤ c ∧ c ≤ 73 ∨ 97 ≤ c ∧ c ≤ 105 then 1
    else if 74 ≤ c ∧ c ≤ 82 ∨ 106 ≤ c ∧ c ≤ 114 then 2
    else if 83 ≤ c ∧ c ≤ 90 ∨ 115 ≤ c ∧ c ≤ 122 then 4
    else 0

structure File where
  names : List Name
  /-- An incomplete summary does no pruning. -/
  complete : Bool := true
  cached : Name → Bool := fun _ => true
  visible : Name → Bool := fun _ => true

def possible (f : File) (x : Name) :=
  !f.complete || (f.names.map group).contains (group x)

/-- Lengths 63 and above share the high bit. -/
def lengths (ps : List Name) :=
  ps.foldr (fun x bits => bits ||| (1 <<< min x.length 63)) (0 : Nat)

theorem length_bit {ps : List Name} {i : Nat} :
    (lengths ps).testBit i = true ↔ i ∈ ps.map (fun x => min x.length 63) := by
  induction ps with
  | nil => simp [lengths]
  | cons p ps ih =>
    change ((lengths ps) ||| (1 <<< min p.length 63)).testBit i = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,List.map_cons,List.mem_cons]
    grind

/-- Ring in consumption order. Omit the unobservable padding beyond
the end of the file. At row i, enqueue the flag for row i+8. -/
def ahead (test : Name → Bool) : List Name → List Bool → List Name
  | [], _ => []
  | x :: xs, queue =>
    let next := queue.tail ++ xs[7]?.toList.map test
    let rest := ahead test xs next
    if queue.head? == some true then x :: rest else rest

theorem ahead_exact (test : Name → Bool) (xs : List Name) :
    ahead test xs ((xs.take 8).map test) = xs.filter test := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : (xs.take 7).map test ++ xs[7]?.toList.map test = (xs.take 8).map test := by
      rw [← List.map_append,← List.take_add_one]
    simp only [ahead,List.take_succ_cons,List.map_cons,List.tail_cons,step,ih,List.head?_cons,
      beq_iff_eq,Option.some.injEq,List.filter_cons]

def candidates (f : File) (pending : List Name) :=
  let test := fun x : Name => !f.cached x || (lengths pending).testBit (min x.length 63)
  (ahead test f.names ((f.names.take 8).map test)).filter fun x => group x != 0

theorem candidate_exact {f : File} {ps : List Name} {x : Name} :
    x ∈ candidates f ps ↔ x ∈ f.names ∧
      (f.cached x = false ∨ min x.length 63 ∈ ps.map (fun y => min y.length 63)) ∧ group x ≠ 0 := by
  simp only [candidates,ahead_exact,List.mem_filter]
  simp [length_bit,and_assoc]

/-- Each candidate clears its own pending bit. The mask has one bit per
distinct spelling, so a second copy cannot consume another name's bit. -/
def scan (pending : List Name) : List Name → List Name
  | [] => []
  | x :: xs =>
    if pending.isEmpty then []
    else if pending.contains x then x :: scan (pending.erase x) xs
    else scan pending xs

theorem scan_exact {x : Name} {ps xs : List Name} :
    x ∈ scan ps xs ↔ x ∈ ps ∧ x ∈ xs := by
  induction xs generalizing ps with
  | nil => simp [scan]
  | cons y ys ih =>
    cases ps with
    | nil => simp [scan]
    | cons p ps =>
      simp only [scan,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.contains_iff_mem]
      split
      · rename_i h
        by_cases e : x = y
        · subst x; simp [h]
        · simp [ih,List.mem_erase_of_ne e,e]
      · rename_i h
        rw [ih,List.mem_cons (a := x) (b := y)]
        constructor
        · exact fun ⟨m,n⟩ => ⟨m,.inr n⟩
        · rintro ⟨m,rfl | n⟩
          · exact absurd m h
          · exact ⟨m,n⟩

def visit (ps hits : List Name) (f : File) :=
  let remaining := ps.filter fun x => !(hits.contains x && f.visible x)
  let pending := remaining.filter (possible f)
  hits ++ scan pending (candidates f pending)

theorem visit_exact {x : Name} {ps hits : List Name} {f : File} :
    x ∈ visit ps hits f ↔ x ∈ hits ∨ x ∈ ps ∧ x ∈ f.names ∧ group x ≠ 0 := by
  simp only [visit,List.mem_append,scan_exact,candidate_exact,List.mem_filter]
  constructor
  · rintro (m | ⟨⟨⟨m,_⟩,_⟩,n,_,g⟩)
    · exact .inl m
    · exact .inr ⟨m,n,g⟩
  · rintro (m | ⟨m,n,g⟩)
    · exact .inl m
    by_cases h : x ∈ hits
    · exact .inl h
    have left : x ∈ ps.filter (fun y => !(hits.contains y && f.visible y)) := by
      simp [m,h]
    have yes : possible f x = true := by
      have mem := List.mem_map_of_mem (f := group) n
      simp [possible,mem]
    have bit := List.mem_filter.mpr ⟨left,yes⟩
    exact .inr ⟨⟨⟨m,(List.mem_filter.mp left).2⟩,yes⟩,n,
      .inr (List.mem_map_of_mem (f := fun y : Name => min y.length 63) bit),g⟩

/-- Cancellation is allowed only at a full mask. -/
def small (ps hits : List Name) : List File → List Name
  | [] => hits
  | f :: fs =>
    if ps.all hits.contains then hits else small ps (visit ps hits f) fs

theorem small_exact {x : Name} {ps hits : List Name} {fs : List File} :
    x ∈ small ps hits fs ↔ x ∈ hits ∨ x ∈ ps ∧ group x ≠ 0 ∧ ∃ f ∈ fs, x ∈ f.names := by
  induction fs generalizing hits with
  | nil => simp [small]
  | cons f fs ih =>
    rw [small]
    split
    · rename_i full
      exact ⟨Or.inl,fun h => h.elim id fun k => List.contains_iff_mem.mp (List.all_eq_true.mp full x k.1)⟩
    · rw [ih,visit_exact]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      grind

/-- For more than 64 names Bald collects all candidates, then intersects
with the requested names. Sorting and set insertion affect only order. -/
def present (fs : List File) (requested : List Name) :=
  let ps := (requested.filter fun x => group x != 0).eraseDups
  if ps.length > 64 then
    ((fs.flatMap fun f => candidates f ps).filter ps.contains).eraseDups
  else ps.filter (small ps [] fs).contains

private theorem distinct (xs : List Name) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- In the narrow case a second worker can rediscover the same name.
The final mask still enumerates that bit just once. -/
theorem present_once (fs : List File) (requested : List Name) :
    (present fs requested).Nodup := by
  unfold present
  dsimp only
  split
  · exact distinct _
  · exact (distinct _).filter _

theorem present_exact {x : Name} {fs : List File} {requested : List Name} :
    x ∈ present fs requested ↔ x ∈ requested ∧ group x ≠ 0 ∧ ∃ f ∈ fs, x ∈ f.names := by
  unfold present
  dsimp only
  split
  · simp only [List.mem_eraseDups,List.mem_filter,List.mem_flatMap,List.contains_iff_mem,bne_iff_ne]
    constructor
    · rintro ⟨⟨f,m,n⟩,r,g⟩
      exact ⟨r,g,f,m,(candidate_exact.mp n).1⟩
    · rintro ⟨r,g,f,m,n⟩
      have bit : x ∈ (requested.filter fun y => group y != 0).eraseDups := by simp [r,g]
      refine ⟨⟨f,m,candidate_exact.mpr ⟨n,?_,g⟩⟩,r,g⟩
      exact .inr (List.mem_map_of_mem (f := fun y : Name => min y.length 63) bit)
  · simp [small_exact,and_assoc] <;> grind

#print axioms length_bit
#print axioms ahead_exact
#print axioms scan_exact
#print axioms visit_exact
#print axioms small_exact
#print axioms present_once
#print axioms present_exact
end LinkMarkerSearch
