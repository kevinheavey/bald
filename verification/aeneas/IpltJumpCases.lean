import X86Retpoline

/-! Observations of the stubs of indirect functions, and of the writer of the PLT. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
namespace IpltJumpCases

def stub (endbr : Bool) (at_ slot : Std.U64) : List Nat :=
  match (x86_64_iplt_jump endbr at_ slot).match with
  | .ok b => b.val.map (·.val)
  | _ => []

def IpltJumpNear := (stub false 0x1000#u64 0x3008#u64).take 8
def IpltJumpBack := (stub true 0x3000#u64 0x1000#u64).take 11

/-- What is stored, by place. A word counts as one number. -/
abbrev Log := List (Nat × List Nat)

def log : plt.Image Log where
  put out p b := ok (out ++ [(p.val,b.val.map (·.val))])
  put_words out p w := ok (out ++ [(p.val,w.val.map (·.val))])
  put_halves out p w := ok (out ++ [(p.val,w.val.map (·.val))])

/-- Entry `i` has the dynamic symbol `i+1`. -/
def next : core.ops.function.Fn Unit Std.Usize Std.U32 where
  FnMutInst := { FnOnceInst := { call_once := fun _ i => UScalar.cast .U32 i + 1#u32 }, call_mut := fun s i => do let v ← UScalar.cast .U32 i + 1#u32; ok (v,s) }
  call _ i := UScalar.cast .U32 i + 1#u32

def write (ibt mark : Bool) (narrow := false) : Log :=
  match (plt.write narrow log next ([] : Log) ⟨⟨0x1000#u64,0x100#usize⟩,if ibt then some ⟨0x1100#u64,0x200#usize⟩ else none,⟨0x3000#u64,0x300#usize⟩,⟨0x400#u64,0x400#usize⟩,0x2e00#u64,mark⟩ 2#usize ()).match with
  | .ok l => l
  | _ => []

/-- The code of the second entry, its word and its relocation. -/
def PltEntryBack := (((write false true).drop 5).take 1).map fun x => (x.1,x.2.drop 11)
def PltEntryWord := (((write false true).drop 6).take 1).map fun x => (x.1,x.2.take 2)
def PltEntryLazy := ((write true true).drop 7).take 1
def PltEntryRow := (write true false).drop 9
def PltEntryNarrow := (write false true (narrow := true)).drop 7

end IpltJumpCases
