import LinkDecisionEqual
import LinkPatchDecision

/-! Both inputs of each comparison are typed byte slices. The new
section starts at zero in the input slice and at base in the old
file. Only the Boolean scan uses slice equality for the suffix. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result Relr.Store

abbrev Block := Slice Std.U8

def part (s : Block) (off n : Nat) : Block :=
  Slice.from ((s.val.drop off).take n) (by
    have := s.property
    rw [List.length_take,List.length_drop]
    omega)

def memory (s : Block) : File := fun i => ((octets s)[i]?).getD 0

theorem part_bytes (s : Block) (off n : Nat) :
    octets (part s off n) = ((octets s).drop off).take n := by
  simp only [part,octets,Slice.from_val,List.map_take,List.map_drop]

theorem part_read (s : Block) {off n} (room : off + n ≤ (octets s).length) :
    octets (part s off n) = read (memory s) off n := by
  rw [part_bytes]
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,Relr.Store.read,List.length_map,List.length_range]
    simp only [octets,List.length_map] at room
    omega
  · intro i _ hi
    simp only [Relr.Store.read,List.length_map,List.length_range] at hi
    simp only [List.getElem_take,List.getElem_drop,Relr.Store.read,List.getElem_map,List.getElem_range,
      memory,List.getElem?_eq_getElem (show off+i < (octets s).length by omega),Option.getD_some]

structure Job where
  input : Block
  prior : Block
  base : Nat
  windows : List Window

def Job.size (j : Job) := (octets j.input).length
def Job.room (j : Job) := j.base + j.size ≤ (octets j.prior).length
def Job.copy (j : Job) : Copy := ⟨j.base,octets j.input,j.windows⟩

def write (j : Job) (r : Window) : Write :=
  ⟨j.base+r.start,((octets j.input).drop r.start).take (r.stop-r.start)⟩

def same (j : Job) (r : Window) : Bool :=
  let w := write j r
  read (memory j.prior) w.offset w.bytes.length == w.bytes

def test (j : Job) (r : Window) (tail : Bool) : Result Bool :=
  let left := part j.input r.start (r.stop-r.start)
  let right := part j.prior (j.base+r.start) (r.stop-r.start)
  if tail then core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
  else GapEqual.equal_gap left right

theorem test_exact {j : Job} (fits : j.room) {r : Window} (bound : r.start ≤ r.stop ∧ r.stop ≤ j.size)
    (tail : Bool) : test j r tail = ok (same j r) := by
  unfold Job.room at fits
  unfold Job.size at bound fits
  have h : j.base+r.start+(r.stop-r.start) ≤ (octets j.prior).length := by omega
  have cmp : test j r tail =
      ok (octets (part j.input r.start (r.stop-r.start)) ==
        octets (part j.prior (j.base+r.start) (r.stop-r.start))) := by
    unfold test
    split
    · exact core.slice.cmp.PartialEqSlice.eq_u8 ..
    · exact equal ..
  rw [cmp,part_read _ h,part_bytes]
  simp only [same,write,List.length_take,List.length_drop,
    min_eq_left (show r.stop-r.start ≤ (octets j.input).length-r.start by omega)]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,eq_comm]

end LinkPatch.Scan
