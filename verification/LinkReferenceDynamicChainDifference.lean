import LinkReferenceDynamicChainStep

/-! Identify the first observation at which two terminating runs differ.
The index counts trace events, independent of instruction counts. -/
namespace LinkReference.Dynamic.Compare.Chain

/-- Skip a common prefix without growing the native call stack. -/
def skipEqual : List Event → List Event → Nat → Nat
  | x::xs, y::ys, n => if x = y then skipEqual xs ys (n+1) else n
  | _, _, n => n

theorem firstDifference {xs ys : List Event} (ne : xs ≠ ys) :
    let i := skipEqual xs ys 0
    xs.take i = ys.take i ∧ xs[i]? ≠ ys[i]? := by
  suffices ∀ n, ∃ i, skipEqual xs ys n = n+i ∧
      xs.take i = ys.take i ∧ xs[i]? ≠ ys[i]? by
    obtain ⟨i,h,eq,diff⟩ := this 0
    simpa [h] using And.intro eq diff
  intro n
  induction xs generalizing ys n with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons => exact ⟨0,by simp [skipEqual]⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨0,by simp [skipEqual]⟩
    | cons y ys =>
      by_cases h : x = y
      · subst y
        obtain ⟨i,step,eq,diff⟩ := ih (ys := ys) (by simpa using ne) (n+1)
        refine ⟨i+1,?_,by simp [eq],by simpa using diff⟩
        rw [skipEqual,ite_eq_left rfl,step]
        omega
      · exact ⟨0,by simp [skipEqual,h]⟩

private def kind : Option Event → String
  | some (.startup (.enter _)) => "startup callback"
  | some (.startup .leave) => "startup return"
  | some .voidReturn => "void return"
  | some (.call _ _ true) => "tail call"
  | some (.call ..) => "call"
  | some (.load ..) => "load"
  | some (.store ..) => "store"
  | some (.ret _) => "return"
  | none => "end of trace"

private def detail (a b : Option Event) : String :=
  match a,b with
  | some (.startup (.enter x)),some (.startup (.enter y)) =>
    if x.slot ≠ y.slot then "startup callback slots"
    else if x.provider ≠ y.provider then "startup callback providers"
    else "startup callback names"
  | some (.ret x),some (.ret y) => s!"return values {x} and {y}"
  | some (.load r p i n x),some (.load s q j m y)
  | some (.store r p i n x _),some (.store s q j m y _) =>
    if r ≠ s then s!"{kind a} references"
    else if p ≠ q then s!"{kind a} providers"
    else if i ≠ j then s!"{kind a} offsets {i} and {j}"
    else if n ≠ m then s!"{kind a} widths {n} and {m}"
    else if x ≠ y then s!"{kind a} values {x} and {y}"
    else "store byte aliases"
  | some (.call r _ t),some (.call s _ u) =>
    if t ≠ u then s!"{kind a} and {kind b}"
    else if r ≠ s then s!"{kind a} references"
    else s!"{kind a} providers"
  | _,_ => s!"{kind a} and {kind b}"

def difference {xs ys : List Event} (_ : xs ≠ ys) :=
  let i := skipEqual xs ys 0
  s!"selected functions differ at event {i+1} ({detail xs[i]? ys[i]?})"

end LinkReference.Dynamic.Compare.Chain
