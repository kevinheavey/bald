import LinkReferenceCfaRows

/-! Locate the applicable rule set, including a change made exactly at
the queried PC. The row for an x86-64 CIE recovers RIP at CFA minus 8. -/
namespace LinkReference.Frames.Cfa

theorem initial_program : decode (LinkObjects.Cfi.cie.drop 17) =
    some [.define 7 8, .save 16 (.slot (-8))] := by decide

theorem exception_program (ptr : List Nat) (size : ptr.length = 4) :
    decode ((LinkObjects.Cfi.exceptionCie ptr).drop 25) =
      some [.define 7 8, .save 16 (.slot (-8))] := by
  unfold LinkObjects.Cfi.exceptionCie
  rw [show 25 = 23+2 by rfl,← List.drop_drop,List.drop_left' (by simp [size])]
  exact initial_program

/-- Start with no caller rules. Both CIE decodings above establish
the common initial state used when interpreting each FDE. -/
theorem initialized {xs : List Nat}
    (h : decode xs = some [.define 7 8, .save 16 (.slot (-8))]) :
    (decode xs).bind (fun ops => ops.foldlM step {row := ⟨0,0,none,[]⟩}) = some ({} : State) := by
  rw [h]
  rfl

def State.Valid (s : State) :=
  (s.pc = 0 ∨ ∃ r, (0,r) ∈ s.prior) ∧
    (s.rows.map Prod.fst).Pairwise (· > ·)

private theorem step_valid {s t : State} {op : Op} (v : s.Valid)
    (h : step s op = some t) : t.Valid := by
  cases op with
  | advance k =>
    cases k with
    | zero => cases h; exact v
    | succ k =>
      cases h
      refine ⟨Or.inr ?_,List.pairwise_cons.mpr ⟨?_,v.2⟩⟩
      · rcases v.1 with zero | ⟨r,mem⟩
        · exact ⟨s.row,List.mem_cons.mpr (.inl (by rw [zero]))⟩
        exact ⟨r,List.mem_cons.mpr (.inr mem)⟩
      · intro n mem
        change s.pc+k+1 > n
        simp only [State.rows,List.map_cons,List.mem_cons] at mem
        rcases mem with rfl | mem
        · omega
        have := (List.pairwise_cons.mp v.2).1 n mem
        omega
  | pop | base _ | adjust _ =>
    simp only [step] at h
    split at h
    · contradiction
    · cases h; exact v
  | _ => cases h; exact v

private theorem run_valid {s t : State} (v : s.Valid) {ops : List Op}
    (h : ops.foldlM step s = some t) : t.Valid := by
  induction ops generalizing s with
  | nil => cases h; exact v
  | cons op ops ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next,ok,rest⟩ := Option.bind_eq_some_iff.mp h
    exact ih (step_valid v ok) rest

private theorem latest (pc : Nat) {xs : List (Nat × Row)}
    (sorted : (xs.map Prod.fst).Pairwise (· > ·)) (zero : ∃ r, (0,r) ∈ xs) :
    ∃ x, xs.find? (fun p => decide (p.1 ≤ pc)) = some x ∧ x.1 ≤ pc ∧
      ∀ y ∈ xs, y.1 ≤ pc → y.1 ≤ x.1 := by
  induction xs with
  | nil => simp at zero
  | cons a xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
    by_cases inRange : a.1 ≤ pc
    · refine ⟨a,by simp [inRange],inRange,?_⟩
      intro y mem _
      rcases List.mem_cons.mp mem with rfl | m
      · exact Nat.le_refl _
      exact Nat.le_of_lt (before y.1 (List.mem_map_of_mem m))
    obtain ⟨r,mem⟩ := zero
    have m : (0,r) ∈ xs := by
      rcases List.mem_cons.mp mem with e | e
      · subst a; simp at inRange
      · exact e
    obtain ⟨x,found,ok,last⟩ := ih tail ⟨r,m⟩
    refine ⟨x,by simp [inRange,found],ok,?_⟩
    intro y hy le
    rcases List.mem_cons.mp hy with rfl | m
    · contradiction
    exact last y m le

theorem selected {ops : List Op} {len pc : Nat} {s : State}
    (ok : interpret ops len = some s) (inside : pc < len) :
    ∃ x ∈ s.rows, lookup ops len pc = some x.2 ∧ x.1 ≤ pc ∧
      ∀ y ∈ s.rows, y.1 ≤ pc → y.1 ≤ x.1 := by
  have v : s.Valid := by
    obtain ⟨t,done,h⟩ := Option.bind_eq_some_iff.mp ok
    simp [guard] at h
    split at h <;> cases h
    exact run_valid (s := {}) (by simp [State.Valid,State.rows]) done
  have zero : ∃ r, (0,r) ∈ s.rows := by
    rcases v.1 with e | ⟨r,m⟩
    · exact ⟨s.row,List.mem_cons.mpr (.inl (by rw [e]))⟩
    exact ⟨r,List.mem_cons.mpr (.inr m)⟩
  obtain ⟨x,found,le,last⟩ := latest pc v.2 zero
  refine ⟨x,List.mem_of_find?_eq_some found,?_,le,last⟩
  simp [lookup,guard,inside,ok,State.find,found]

theorem return_slot {r : Row} (rip : r.rule 16 = .slot (-8))
    {regs bytes : Words} {sp pc : Nat} (cfa : r.cfa regs bytes = some sp)
    (fits : 8 ≤ sp ∧ sp < 2^64) (saved : bytes (sp-8) = some pc) :
    r.caller regs bytes = some (sp,pc) := by
  have off : shifted sp (-8) = some (sp-8) := by
    have lo : 0 ≤ (sp : Int) + -8 := by omega
    have hi : (sp : Int) + -8 < 2^64 := by omega
    have eq : ((sp : Int) + -8).toNat = sp-8 := by omega
    simp only [shifted,guard,lo,hi,and_self,ite_true,eq]; rfl
  simp [Row.caller,cfa,rip,recover,off,saved]

end LinkReference.Frames.Cfa
