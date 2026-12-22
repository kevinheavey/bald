import SystemLinkLower
import LinkTlsLowerProofs
import SystemLinkReloc

/-! The rewriting of code keeps every section in place and only changes
the instructions that it recognizes. `LinkTlsLowerProofs` executes the
shared TLS forms: `gd_result`, `ld_result`, `ie_result` and
`desc_result` give the registers after each replacement. -/
namespace SystemLink.Lower

private theorem set_size (d : ByteArray) (i : Nat) (v : UInt8) : (d.set! i v).size = d.size := by
  change (d.data.set! i v).size = d.data.size
  simp

theorem patch_size (x : Change) (d : ByteArray) : (patch d x).size = d.size := by
  unfold patch
  generalize x.code.zipIdx = l
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,ih,set_size]

private theorem patches_size (xs : List Change) (d : ByteArray) : (xs.foldl patch d).size = d.size := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,patch_size]

/-- A section keeps its size, alignment, permissions and place in the
link. Only its bytes and relocations can change. -/
theorem run_shape {c d : Contribution} {target : Nat → Target} (ok : run c target = .ok d) :
    d.data.size = c.data.size ∧ {d with data := c.data, relocs := c.relocs} = c := by
  unfold run at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  · cases h : step c target c.relocs.toList [] #[] with
    | error => simp [h,Bind.bind,Except.bind] at ok
    | ok r =>
      simp only [h,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
      subst ok
      exact ⟨patches_size _ _,rfl⟩

/-- Data and sections without such accesses are copied as they are. -/
theorem run_data {c : Contribution} {target : Nat → Target} (data : c.code = false) :
    run c target = .ok c := by simp [run,data]

/-- The three direct forms. The operand keeps its offset and addend. -/
theorem direct_forms {c : Contribution} {r : Reloc} {x : Change} (ok : direct c r = some x) :
    (r.code = 42 ∧ x = ⟨r.offset-2,[0x8d],[{r with code := 2}]⟩) ∨
    (r.code = 41 ∧ (x = ⟨r.offset-2,[0x67,0xe8],[{r with code := 4}]⟩ ∨
      x = ⟨r.offset-2,[0x67,0xe9],[{r with code := 4}]⟩)) := by
  unfold direct at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inl ⟨‹r.code = 42›,rfl⟩
  · simp only [bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inr ⟨‹r.code = 41›,.inl rfl⟩
  · simp only [bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inr ⟨‹r.code = 41›,.inr rfl⟩
  · cases ok

/-- With the usual addend of -4, a direct operand added to the address
of the next instruction gives the symbol itself. A GOT access loaded
the same address from the slot. -/
theorem direct_value (m : Meaning) (field : Nat) :
    Value.relative.compute m (-4) field + (field+4 : Nat) = m.symbol ∧
    Value.branch.compute m (-4) field + (field+4 : Nat) = m.branch := by
  simp only [Value.compute]
  omega

end SystemLink.Lower
