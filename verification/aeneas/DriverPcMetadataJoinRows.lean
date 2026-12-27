import DriverPcMetadata

/-! Recover both complete arenas from the serial calls. In particular
the relocation gap in a.o and the trailing non-alloc rows are untouched.
Lookup uses the actual by_name table attached to those same calls. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_placement (Placement)
open bald_layout_script_types (OutSecs)
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcMetadataJoin
open DriverPcHosts DriverPcMetadata DriverPcMetadataStorage OutputLookup
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def applyRow (xs : List Placement) (e : SerialRows.Step) : List Placement :=
  match e with
  | (n,some (_,i,o)) => xs.set n.val ⟨~~~i,o⟩
  | _ => xs

private theorem writes {out rows es last final} (walk : Walk out rows es last final) :
    final.val = es.foldl applyRow rows.val := by
  induction walk with
  | nil => rfl
  | @cons _ rows n x i o _ temp _ _ _ c _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,w,_⟩ := c.actual
    obtain ⟨after,p,eq,changed,sum,off⟩ :=
      SerialRows.write_exact rows n i o (SerialRows.write_low w)
    obtain rfl := DefaultStage.inj (eq.symm.trans w)
    have target : p.out_sec = ~~~i := by
      apply UScalar.eq_of_val_eq
      show p.out_sec.val = (~~~i.bv).toNat
      rw [BitVec.toNat_not]
      scalar_tac
    have both : p = (⟨~~~i,o⟩ : Placement) := by cases p; simp_all only
    rw [ih,changed,both]
    rfl

def gap : Placement := ⟨bald_layout_placement.DROPPED,0#u64⟩
def textAt (o : Std.U64) : Placement := ⟨~~~(0#u32),o⟩
def dataAt (o : Std.U64) : Placement := ⟨~~~(1#u32),o⟩
def bssAt : Placement := ⟨~~~(2#u32),0#u64⟩

def arenas : List (List Placement) :=
  [[gap,textAt 0#u64,gap,dataAt 0#u64,bssAt,gap,gap,gap],
   [gap,textAt 8#u64,dataAt 1#u64,bssAt,gap,gap]]

variable {out : OutSecs} {rows : Rows}

theorem both (r : Run PC.program out rows) : rows.map (·.val) = arenas := by
  obtain ⟨mid,u,s,a⟩ := fileA (blank 8#usize) (by simp [blank])
  obtain ⟨last,v,_,b⟩ := fileB s (blank 6#usize) (by simp [blank])
  have other : Run PC.program last [u,v] :=
    ⟨left,right,mid,u,v,by kernel_rfl,by kernel_rfl,feed,a,b,rfl⟩
  rw [(r.unique other).2,List.map_cons,List.map_cons,List.map_nil,writes a,writes b]
  rfl

/-- The only hit among the hosted candidates is the empty third
host. The ordinary writable host is *not* an eligible candidate. -/
theorem lookups (r : Run PC.program out rows) :
    (names.filterMap fun n => (bound out n).map (·.val)) = [2] ∧
    (bound out (literal ".data")).map (·.val) = some 1 ∧
    (out.secs.val[2]?).map (·.size) = some 0#u64 ∧ bound out frame = none := by
  refine ⟨?_,?_,(bssEmpty r).2,missingFrame r⟩
  · have each (n) : (bound out n).map (·.val) = finalRows.findIdx? (named n) := by
      rw [r.exact.1.table.first,r.exact.1.secs]
    simp only [each]
    decide +kernel
  · rw [r.exact.1.table.first,r.exact.1.secs]
    decide +kernel

#print axioms both
#print axioms lookups
end DriverPcMetadataJoin
