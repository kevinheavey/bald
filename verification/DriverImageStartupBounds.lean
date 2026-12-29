import Std

/-! Local return equations for the GNU x86-64 branches of
bald-layout-assign-sections, bald-layout-symbol-range and
bald-layout-linker-names. Addresses and sizes are projections of u64s.
The caller still owes the projection from its native layout. -/
namespace LinkReference.Equivalence.DriverImageStartup

structure Host where
  addr : Nat
  size : Nat

def Host.bounds (s : Host) : Nat × Nat := (s.addr,s.addr + s.size)

/-- The section lookup includes the index into outsecs. The fallback is
the return of array_fallback for this name, not a common default address. -/
structure Assignment where
  byName : String → Option Host
  fallback : String → Nat
  -- ifunc_sections.map (·.rela_iplt), with a present index dereferenced.
  ifunc : Option (Option Host)
  -- prep.empty_statement_dots[2]
  dot : Nat

namespace Assignment

def array (a : Assignment) (name : String) : Nat × Nat :=
  match a.byName name with
  | some s => s.bounds
  | none => (a.fallback name,a.fallback name)

/-- A real nonempty host cannot be replaced with a pair of empty
bounds. This also covers a zero-sized host at a nonzero address. -/
theorem array_eq_iff (a : Assignment) (name : String) :
    (a.array name).1 = (a.array name).2 ↔
      ∀ s, a.byName name = some s → s.size = 0 := by
  unfold array
  cases a.byName name <;> simp [Host.bounds]

/-- assign-sections produces the raw range. Only the all-zero sentinel
triggers checked_next_multiple_of(8) in LinkerNames::iplt_bounds. -/
def iplt (a : Assignment) : Option (Nat × Nat) :=
  let r := (a.ifunc.join.map Host.bounds).getD (0,0)
  if r = (0,0) then
    let aligned := (a.dot + 7) / 8 * 8
    if aligned < 2^64 then some (aligned,aligned) else none
  else some r

theorem startup {a : Assignment} (absent : a.ifunc.join = none)
    (room : a.dot ≤ 2^64 - 8) :
    ∃ k, a.iplt = some (k,k) ∧ k % 8 = 0 ∧ a.dot ≤ k ∧ k < a.dot + 8 := by
  let k := (a.dot + 7) / 8 * 8
  have fits : k < 2^64 := by unfold k; omega
  refine ⟨k,?_,by unfold k; omega⟩
  simp [iplt,absent,show (a.dot + 7) / 8 * 8 < 2^64 from fits,k]

end Assignment
end LinkReference.Equivalence.DriverImageStartup
