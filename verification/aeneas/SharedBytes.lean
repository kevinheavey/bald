import LinkShared

/-! The bytes of the two objects of `LinkShared`, as the reference reads them. -/
open LinkObjects LinkPlan
namespace LinkShared

/-- One byte of an input, at the start of its section. -/
def byte (owner value : Nat) : Site := ⟨owner,0,.literal,none,value,false⟩

/-- Each object has one byte of code and one of data. `.bss` has none. -/
def stored : List (List Site) := [[byte 1 195],[byte 2 5],[],[byte 8589934593 195],[byte 8589934594 6],[]]

theorem read_bytes : ∃ x, decodeWith [first,second] [] demand.request.options .reference = .ok x ∧
    (fun x : LinkResolve.Input × List Part × List Absolute => (x.2.1.map (·.block.sites),LinkResolve.valid x.1)) x = (stored,true) := run_ok (by decide +kernel)

/-- These are all bytes and fields of the program, and each name has at most one strong definition. -/
theorem filled : decoded.2.1.map (·.block.sites) = stored ∧ LinkResolve.valid decoded.1 = true := by
  obtain ⟨x,read,is⟩ := read_bytes
  cases Except.ok.inj (decodes.symm.trans read)
  exact Prod.mk.injEq .. ▸ is

#print axioms filled
end LinkShared
