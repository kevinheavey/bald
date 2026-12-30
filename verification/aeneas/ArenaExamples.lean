import CommonArena

/-! An output at 0x1000 with a reserve from 16 to 4096, of which 32 bytes are taken, for which the assumptions about new arenas hold. -/
open Aeneas Aeneas.Std Result bald_pe_incr_common bald_pe_incr_model
namespace ArenaExamples

def output : OutputState := ⟨alloc.vec.Vec.new _,0#u32,4096#u64,0#u64,4096#u64,0#u64,(16#u64,4096#u64),48#u64⟩
def old : Arena := ⟨1#u32,16#u64,32#u64,16#u64⟩

/-- **A new arena of eight bytes lies apart from the old one, and a later edit accepts it.** -/
theorem apart : ∃ n o', fresh 1#u32 output 8#u64 16#u64 = ok (.Ok n,o') ∧ 48 ≤ n.arena.offset.val ∧ CommonArena.Owned n.arena o' := by
  have pow : (16#u64 : Std.U64).val.isPowerOfTwo := ⟨4,rfl⟩
  have start : CommonArena.start output 16#u64 = 4144 := by decide
  obtain ⟨r,o',run,is⟩ := CommonArena.fresh_exact 1#u32 output 8#u64 16#u64 (by decide) (by decide) pow
  cases r with
  | Err _ => exact absurd (by unfold CommonArena.Room; decide) is.2
  | Ok n =>
    have owned : CommonArena.Owned old output := by refine ⟨?_,?_,?_,?_,?_,pow,?_,?_,?_,?_⟩ <;> decide
    have apart := CommonArena.stays_apart pow (by decide) run (by decide) old owned
    refine ⟨n,o',run,?_,CommonArena.stays_owned pow (by decide) (by decide) run (by decide)⟩
    have at_ : n.arena.offset.val = CommonArena.start output 16#u64 - 4096 := is.2.2.2.2.2.1
    have taken : 16 + 32 ≤ n.arena.offset.val ∨ n.arena.offset.val + n.arena.capacity.val ≤ 16 := apart
    omega

#print axioms apart
end ArenaExamples
