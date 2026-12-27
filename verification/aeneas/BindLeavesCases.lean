import BindLeavesWalk
import SymbolStepCases

/-! Two direct objects define the same global in section 1. Only the strong
definition has SHF_EXCLUDE. The walk must fall back to the weak definition. -/
namespace BindLeavesCases
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
open BindLeaves (omitted)

/-- ET_REL, with a one-byte section, a global f, and a combined string table.
The section is at 320, symbols at 328 and names at 376. -/
private def object (binding flags : Nat) : ByteArray :=
  let le := fun n x => (List.range n).map fun j => UInt8.ofNat (x >>> (8*j))
  let z := fun n => List.replicate n (0 : UInt8)
  let sh := fun nm kind fl off size link info align stride =>
    le 4 nm ++ le 4 kind ++ le 8 fl ++ z 8 ++ le 8 off ++ le 8 size ++ le 4 link ++ le 4 info ++ le 8 align ++ le 8 stride
  ⟨([127,69,76,70,2,1,1] ++ z 9 ++ [1,0,62,0,1] ++ z 19 ++ [64] ++ z 11 ++ [64] ++ z 5 ++ [64,0,4,0,3,0] ++
    z 64 ++ sh 1 1 flags 320 1 0 0 1 0 ++ sh 7 2 0 328 48 3 1 8 24 ++ sh 15 3 0 376 25 0 0 1 0 ++
    [42] ++ z 31 ++ le 4 23 ++ le 1 (16*binding + 1) ++ [0,1,0] ++ z 8 ++ le 8 1 ++
    "\x00.data\x00.symtab\x00.strtab\x00f\x00".toUTF8.data.toList).toArray⟩

private def reference (flags : Nat) : Option (List Nat × List Nat) := do
  let (i,ps,_) ← (LinkObjects.decodeWith [object 2 2,object 1 flags] [] {} .reference).toOption
  return ((LinkResolve.unmasked i).map (·.sectionId),ps.map (·.block.id))

-- Both definition rows survive decoding, but only one section has a part.
#guard reference 0x80000002 == some ([1,LinkIndex.stride + 1],[1])
#guard reference 2 == some ([1,LinkIndex.stride + 1],[1,LinkIndex.stride + 1])

private def direct (info : Std.U8) (flags : Std.U64) : bald_input_types.ObjectFile (σ := Unit) :=
  { file 0#u32 ({ symbol info with st_size := 1#u64 }) with
    origin := ⟨0#u32,0#u32,0#u32⟩
    sections := list [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
      ⟨0#u32,1#u32,flags,0#u64,0#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩] (by change 2 ≤ 100; decide) }

private def inputs : Inputs (σ := Unit) :=
  ⟨list [direct 0x21#u8 2#u64,direct 0x11#u8 0x80000002#u64],list [none,none],⟨false,false⟩⟩

private def contents (gate : Bool) : Contents :=
  ⟨fun _ => (0,1),fun _ _ => ⟨0#usize,0#u32,false⟩,fun _ => gate⟩

private def run (gate : Bool) : Option (Nat × Nat × List Nat) := do
  let t := { table with excludes := fun _ _ => ok gate }
  let (some g,_,_,[]) ← got (walk_shard t reports inputs none (list [])
    ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ []) | none
  let .Section source := g.def | none
  some (g.rank.val,(show Std.U32 from source.file).val,omitted (exclusions inputs (contents gate)))

#guard run true == some (1,0,[LinkIndex.stride + 1])
#guard run false == some (3,1,[])

open LinkResolve in
private def sample : Input :=
  ⟨[⟨[],[⟨3,1,0,1,1,1,none⟩,⟨4,LinkIndex.inputCommon,8,1,8,1,some [65]⟩],[],some 0,[],[],[],[],{}⟩],[],.gnu⟩

/-- Nonempty omission and a surviving tentative definition. -/
theorem nonempty : Leaves sample [] (omitted [[false,true]]) := by
  have rows : LinkResolve.unmasked sample =
      [⟨3,1,0,1,1,1,none⟩,⟨4,LinkIndex.inputCommon,8,1,8,1,some [65]⟩] := by decide
  constructor
  · intro d mem
    rw [rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide
  · intro d mem
    rw [rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact iff_of_true (by decide) (.inr ⟨by decide,by decide,by simp⟩)
    · exact iff_of_false (by decide) (LinkReference.Equivalence.Stays.placed
        ⟨by decide,by simp,.inr (.inl (by decide))⟩)

theorem empty_wrong : ¬Leaves sample [] [] := by
  intro h
  have := (h.exact_ ⟨3,1,0,1,1,1,none⟩ (by decide)).mpr (.inr ⟨by decide,by decide,by simp⟩)
  cases this

#print axioms nonempty
#print axioms empty_wrong
end BindLeavesCases
