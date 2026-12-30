import OutputDynTables

/-! Which places of the PLT and its words Bald accepts. -/
open Aeneas Aeneas.Std Result bald_output_dyn_tables
namespace PltReachCases

/-- Any value. -/
syntax "fill" : tactic
macro_rules | `(tactic| fill) => `(tactic| repeat' (first | exact () | exact none | exact false | exact [] | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact Slice.from [] (by simp) | exact alloc.vec.Vec.new _ | constructor!))

def part (address size : Std.U64) : bald_layout_merge_types.OutputSection := {(by fill : bald_layout_merge_types.OutputSection) with addr := address, size := size}

/-- Whether Bald goes on. Lean doesn't make the text of the error, so a refusal is any other result. -/
def accepts (code : bald_layout_merge_types.OutputSection) (lazy : Option (bald_layout_merge_types.OutputSection)) (words : bald_layout_merge_types.OutputSection) : Bool :=
  match (plt.check_x86_64_reach code lazy words).match with
  | .ok (.Ok _) => true
  | _ => false

/-- Only the end of the code is too far behind the words. -/
def ReachLow := accepts (part 0x180000000#u64 0x100#u64) none (part 0x100000000#u64 0x20#u64)
/-- Only the end of the words is too far behind the code. -/
def ReachHigh := accepts (part 0x1000#u64 0x100#u64) none (part 0x80000ff0#u64 0x20#u64)
/-- Only the second section with code is too far away. -/
def ReachLazy := accepts (part 0x1000#u64 0x100#u64) (some (part 0x200000000#u64 0x100#u64)) (part 0x2000#u64 0x20#u64)
/-- Just near enough. -/
def ReachEdge := accepts (part 0x17fffff00#u64 0x100#u64) none (part 0x100000000#u64 0x20#u64)

end PltReachCases
