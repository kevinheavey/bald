import LinkDecisionSlice

/-! Normal paths of the two gap scans. A sentinel in the bounded
scan causes a nonempty suffix to use the same equality and limit
checks as any other gap. The Boolean scan visits even an empty
suffix, unless an earlier gap already returned false. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result

def spans : Nat → List Window → List Window
  | _,[] => []
  | pos,w::ws =>
    (if pos < w.start then [⟨pos,w.start⟩] else []) ++ spans (max pos w.stop) ws

def runs (j : Job) (pos : Nat) (ws : List Window) :=
  spans pos (ws ++ [⟨j.size,j.size⟩])

def dirty (j : Job) (rs : List Window) := rs.filter fun r => !same j r

def inside (j : Job) (rs : List Window) :=
  ∀ r ∈ rs, r.start ≤ r.stop ∧ r.stop ≤ j.size

variable {j : Job} {pos : Nat} {ws : List Window}

private theorem cons (ok : valid j.size pos (w::ws)) :
    runs j pos (w::ws) =
      (if pos < w.start then [⟨pos,w.start⟩] else []) ++ runs j w.stop ws := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [runs,List.cons_append,spans,max_eq_right (show pos ≤ w.stop by omega)]

private theorem last (j : Job) (pos : Nat) :
    runs j pos [] = if pos < j.size then [⟨pos,j.size⟩] else [] := by
  simp only [runs,List.nil_append,spans,List.append_nil]

theorem bounds (ok : valid j.size pos ws) : inside j (runs j pos ws) := by
  induction ws generalizing pos with
  | nil =>
    rw [last]
    split <;> simp [inside]
    omega
  | cons w ws ih =>
    rw [cons ok]
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro r mem
    rcases List.mem_append.mp mem with first | later
    · split at first
      · cases List.mem_singleton.mp first
        exact ⟨show pos ≤ w.start by omega,show w.start ≤ j.size by omega⟩
      · contradiction
    · exact ih ok.2 r later

/-- Keeping only the changed gaps preserves increasing endpoints.
The lower bound may precede the current cursor when a gap was skipped. -/
theorem ordered (ok : valid j.size pos ws) {prior : Nat} (low : prior ≤ pos) :
    valid j.size prior (dirty j (runs j pos ws)) := by
  induction ws generalizing pos prior with
  | nil =>
    rw [last]
    simp only [valid,decide_eq_true_eq] at ok
    unfold dirty
    split
    · rw [List.filter_cons]
      split <;> simp only [List.filter_nil,valid,Bool.and_eq_true,decide_eq_true_eq] <;> omega
    · simp only [List.filter_nil,valid,decide_eq_true_eq]
      omega
  | cons w ws ih =>
    rw [cons ok]
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have skipped := ih ok.2 (prior := prior) (by omega)
    split
    · simp only [List.cons_append,List.nil_append,dirty,List.filter_cons]
      split
      · simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨by omega,ih ok.2 (by omega)⟩
      · exact skipped
    · exact skipped

theorem writes (ok : valid j.size pos ws) :
    (runs j pos ws).map (write j) = copies j.base (octets j.input) pos ws := by
  induction ws generalizing pos with
  | nil =>
    rw [last,copies]
    simp only [gap,Job.size]
    by_cases h : pos < (octets j.input).length <;> simp only [h,↓reduceIte] <;> rfl
  | cons w ws ih =>
    rw [cons ok,copies,List.map_append]
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ih ok.2,gap]
    split <;> rfl

theorem selected (j : Job) (ok : valid j.size 0 j.windows) :
    (dirty j (runs j 0 j.windows)).map (write j) =
      LinkDelta.changed (memory j.prior) j.copy.writes := by
  change _ = LinkDelta.changed _ (copies j.base (octets j.input) 0 j.windows)
  rw [← writes ok,LinkDelta.changed,List.filter_map]
  rfl

def probe (j : Job) : Nat → List Window → Result Bool
  | pos,[] => test j ⟨pos,j.size⟩ true
  | pos,w::ws =>
    if pos < w.start then
      test j ⟨pos,w.start⟩ false >>= fun b =>
        if b then probe j (max pos w.stop) ws else ok false
    else probe j (max pos w.stop) ws

theorem boolean (fits : j.room) (ok : valid j.size pos ws) :
    probe j pos ws = Result.ok (dirty j (runs j pos ws)).isEmpty := by
  induction ws generalizing pos with
  | nil =>
    have le : pos ≤ j.size := of_decide_eq_true ok
    rw [probe,test_exact fits ⟨le,le_refl _⟩,last]
    by_cases h : pos < j.size
    · cases eq : same j ⟨pos,j.size⟩ <;> simp [h,dirty,eq]
    · have eq : pos = j.size := by omega
      subst pos
      simp [same,write,dirty,Relr.Store.read]
  | cons w ws ih =>
    rw [probe,cons ok]
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [max_eq_right (show pos ≤ w.stop by omega)]
    by_cases h : pos < w.start
    · simp only [h,↓reduceIte,test_exact fits (r := ⟨pos,w.start⟩)
        ⟨show pos ≤ w.start by omega,show w.start ≤ j.size by omega⟩]
      cases eq : same j ⟨pos,w.start⟩ <;> simp [dirty,eq,ih ok.2]
    · simp [h,ih ok.2]

/-- The bounded pass does not examine any gaps after fallback. -/
def collect (j : Job) (cap : Nat) : List Window → List Window → Result (Option (List Window))
  | acc,[] => ok (some acc)
  | acc,r::rs =>
    Std.bind (test j r false) fun b =>
      if b then collect j cap acc rs
      else if acc.length = cap then ok none
      else collect j cap (acc ++ [r]) rs

theorem bounded (fits : j.room) {cap : Nat} {acc rs : List Window}
    (small : acc.length ≤ cap) (good : inside j rs) :
    collect j cap acc rs =
      ok (if acc.length + (dirty j rs).length ≤ cap then some (acc ++ dirty j rs) else none) := by
  induction rs generalizing acc with
  | nil => simp [collect,dirty,small]
  | cons r rs ih =>
    have tail : inside j rs := fun x mem => good x (List.mem_cons_of_mem _ mem)
    rw [collect,test_exact fits (good r (by simp)),bind_ok]
    cases eq : same j r
    · simp only [Bool.false_eq_true,↓reduceIte,dirty,List.filter_cons,eq,Bool.not_false,
        List.length_cons]
      by_cases full : acc.length = cap
      · rw [ite_eq_left full,ite_eq_right (by omega)]
      · rw [ite_eq_right full,ih (by simp; omega) tail,List.length_append,List.length_singleton,
          List.append_assoc,List.singleton_append]
        rw [show acc.length + 1 + (dirty j rs).length =
          acc.length + ((dirty j rs).length+1) by omega]
        rfl
    · simp [ih small tail,dirty,eq]
      rfl

end LinkPatch.Scan
