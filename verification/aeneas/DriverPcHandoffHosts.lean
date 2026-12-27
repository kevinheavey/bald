import DriverPcHandoff
import DriverPcHostsSerial

/-! The handoff on the same two files and six serial stores as DriverPcHosts.
The machines and profile presence come from the selected ELF bytes. Agreement
of the parser's feature cache with those bytes and the remaining GNU options
and BinCore side fields of `gnu` are interface requirements. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts (Run State Tables finalRows left right text data bss)

namespace DriverPcHandoff.Hosts
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable def files := PC.program.link.source.files.toList.map (·.bytes)

def hasProfile (b : ByteArray) : Bool :=
  let base := Relr.Elf.number b 40 8
  (List.range (Relr.Elf.Objects.sectionCount b)).any fun k =>
    (Relr.Elf.Objects.readSection b 8 k (base + 64*k)).kind == 0x6fff4c09

noncomputable def options : Inputs :=
  { gnu with machines := files.map (fun b => Relr.Elf.number b 18 2), profiles := files.map hasProfile }

theorem selected : options = gnu := by
  have read : files = [PC.one,LinkShared.Run.two] := by kernel_rfl
  unfold options
  rw [read,PC.one_is,LinkShared.Run.two_is]
  kernel_rfl

def names (out : OutSecs) := out.secs.val.map fun s => OutputNames.bytes s.name

/-- Read the output index through the complement encoding of PlacementTarget. -/
def place (rows : List (Slice Placement)) (file shndx : Nat) : Option (Nat × Nat) := do
  let table ← rows[file]?
  let p ← table.val[shndx]?
  return (2^32 - 1 - p.out_sec.val,p.offset.val)

variable {out : OutSecs} {rows : List (Slice Placement)} {M : Type}

private theorem readPlace (t : Tables out rows) (file : Nat) es (f : [left,right][file]? = some es)
    (n : Std.Usize) (x : StoreInput.Item) (i : Std.U32) (o : Std.U64)
    (m : (n,some (x,i,o)) ∈ es) : place rows file n.val = some (i.val,o.val) := by
  obtain ⟨table,p,a,b,h,e⟩ := t.2.2 file es f n x i o m
  have j : 2^32 - 1 - p.out_sec.val = i.val := by omega
  simp [place,a,b,e]
  exact j

structure Exact (out : OutSecs) (rows : List (Slice Placement)) : Prop where
  state : State out finalRows
  tables : Tables out rows
  spelling : names out = pcNames
  headers : out.secs.val.map (fun s => (s.flags.val,s.sh_type.val,s.size.val)) =
    [(6,1,9),(3,1,2),(3,8,0)]
  aText : place rows 0 1 = some (0,0)
  aData : place rows 0 3 = some (1,0)
  aBss : place rows 0 4 = some (2,0)
  bText : place rows 1 1 = some (0,8)
  bData : place rows 1 2 = some (1,1)
  bBss : place rows 1 3 = some (2,0)

theorem exactRows (r : Run PC.program out rows) : Exact out rows := by
  obtain ⟨st,t⟩ := r.exact
  refine ⟨st,t,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold names
    rw [st.secs]
    kernel_rfl
  · rw [st.secs]
    kernel_rfl
  · exact readPlace t 0 left rfl 1#usize (text 8#u64) 0#u32 0#u64 (by simp [left])
  · exact readPlace t 0 left rfl 3#usize data 1#u32 0#u64 (by simp [left])
  · exact readPlace t 0 left rfl 4#usize bss 2#u32 0#u64 (by simp [left])
  · exact readPlace t 1 right rfl 1#usize (text 1#u64) 0#u32 8#u64 (by simp [right])
  · exact readPlace t 1 right rfl 2#usize data 1#u32 1#u64 (by simp [right])
  · exact readPlace t 1 right rfl 3#usize bss 2#u32 0#u64 (by simp [right])

/-- The downstream address proof uses a separately translated output
type. Compare the same section fields in order, before any merge or prune.
This does not identify the two script-name policy bits. -/
theorem Exact.writable (e : Exact out rows) :
    out.secs.val.map (fun s => (s.name,s.flags,s.sh_type,s.align,s.size)) =
      (DriverPcWritable.hosts PC.program).map (fun s => (s.name,s.flags,s.sh_type,s.align,s.size)) := by
  rw [e.state.secs,DriverPcWritable.concrete]
  kernel_rfl

/-- The merge input is opaque. Neither its contents nor any permutation
witness is needed to reach the cut. The priority filter reads the names
of the actual outgoing sections. -/
theorem handoff (r : Run PC.program out rows) (merge : M) :
    beforeMerge options (names out) (⟨out,rows,merge⟩ : Core _ _ _) =
      some (⟨out,rows,merge⟩,0) ∧ Exact out rows := by
  have e := exactRows r
  rw [selected,e.spelling]
  exact ⟨quiet _,e⟩

theorem reached (merge : M) :
    ∃ out rows, Run PC.program out rows ∧
      beforeMerge options (names out) (⟨out,rows,merge⟩ : Core _ _ _) =
        some (⟨out,rows,merge⟩,0) ∧ Exact out rows := by
  obtain ⟨o,rs,r,_⟩ := DriverPcHosts.serial
  exact ⟨o,rs,r,handoff r merge⟩

/-- Swapping the two one-byte data contributions would move b.o to zero. -/
theorem rejectSwap (r : Run PC.program out rows) (merge : M)
    {c : Core OutSecs (List (Slice Placement)) M} {n}
    (arrived : beforeMerge options (names out) ⟨out,rows,merge⟩ = some (c,n)) :
    place c.rows 1 2 ≠ some (1,0) := by
  obtain ⟨h,e⟩ := handoff r merge
  rw [h] at arrived
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj arrived)
  change place rows 1 2 ≠ _
  rw [e.bData]
  decide

/-- Project the two sorted data members from the actual placement tables.
The negative control ends at the reverse operation, before relayout. -/
noncomputable def reversedData (out : OutSecs) (rows : List (Slice Placement)) := do
  let (i,a) ← place rows 0 3
  let (j,b) ← place rows 1 2
  guard (i == j && decide (a < b))
  let nm ← (names out)[i]?
  Mir.reverseGroup { options with order := 1 } nm [(a,0,3),(b,1,2)]

theorem reverseControl (r : Run PC.program out rows) :
    reversedData out rows = some [(1,1,2),(0,0,3)] := by
  have e := exactRows r
  unfold reversedData
  rw [e.aData,e.bData,e.spelling,selected]
  rfl

#print axioms reverseControl
#print axioms selected
#print axioms exactRows
#print axioms Exact.writable
#print axioms handoff
#print axioms reached
#print axioms rejectSwap
end DriverPcHandoff.Hosts
