import DriverWriterAbsentSchedule
import DriverWriterAbsentLayout
import SharesWitness

/-! Nonvacuity of the common input boundary. Use the six results of
serial binning as the placement rows, including .bss in both objects.
Unused output layout fields are arbitrary. This is a witness to the
contracts on the projected calls, not an execution of address assignment. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover StoreLink StoreGnu
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterAbsent.Sample
open DriverPositiveExample
open IfuncOrigins.Example (World bare)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def files : DriverNoIPLT.Files (τ := World) :=
  .from [{bare with data := aBytes},{bare with data := bBytes}] (by simp; scalar_tac)

theorem chosen (s : BaldStage.Settings) :
    (program s).files.map (fun u => BaldStage.bytesOf u.file.data) =
      PC.program.link.source.files.toList.map (·.bytes) := by
  have back (b : ByteArray) (h) : BaldStage.bytesOf (raw b h) = b := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [BaldStage.bytesOf,raw,Slice.from_val,List.map_map]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    exact UInt8.ofNat_toNat
  change [BaldStage.bytesOf aBytes,BaldStage.bytesOf bBytes] = _
  unfold aBytes bBytes
  rw [back,back,← PC.one_is,← LinkShared.Run.two_is]
  kernel_rfl

abbrev sources := DriverNoInterpreter.Pair.rows

private theorem six {out : OutSecs} {ps} (run : classified out ps) : ps.length = 6 := by
  have h {start last is vs} (r : Filled gnu (Serial false) start is vs last) : vs.length = is.length := by
    induction r with
    | nil => rfl
    | cons _ _ _ _ _ ih => simpa using ih
  exact h run

theorem indices {out : OutSecs} {ps} (run : classified out ps) :
    out.secs.val.length = 3 ∧ ∀ v ∈ ps, v.1.val < out.secs.val.length := by
  have h := gnu_laid run ⟨rfl,rfl,rfl⟩ (by decide) (by decide +kernel)
  have eq : (places sources ps).map (gnu.key ·.1) = sources.map gnu.key := by
    have aux (xs : List StoreInput.Item) (ys : Places) (n : ys.length = xs.length) :
        (places xs ys).map (gnu.key ·.1) = xs.map gnu.key := by
      induction xs generalizing ys with
      | nil => simp [places]
      | cons _ _ ih =>
        cases ys with
        | nil => simp at n
        | cons _ ys =>
          simp only [List.length_cons,Nat.succ.injEq] at n
          exact congrArg (List.cons _) (ih ys n)
    exact aux _ _ (six run)
  constructor
  · have keys := h.keys
    rw [eq] at keys
    have size := congrArg List.length keys
    rw [Lookup.keys,List.length_map] at size
    exact size.trans (by decide +kernel)
  · intro v mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    have lt : i < sources.length := by rw [six run] at hi; exact hi
    have both : (sources[i],ps[i]) ∈ sources.zip ps :=
      by
        have bound : i < (sources.zip ps).length := by simp [lt,hi]
        simpa only [List.getElem_zip] using List.getElem_mem bound
    obtain ⟨_,at_,_⟩ := (h.inside _ (List.mem_map_of_mem (f := fun e => (e.1,e.2.1.val,e.2.2.val)) both)).2
    exact (List.getElem?_eq_some_iff.mp at_).1

def slot : Nat → Nat → Option Nat
  | 0, 1 => some 0
  | 0, 3 => some 1
  | 0, 4 => some 2
  | 1, 1 => some 3
  | 1, 2 => some 4
  | 1, 3 => some 5
  | _, _ => none

def place (ps : Places) (f i : Nat) : SharedTypes.bald_layout_placement.Placement :=
  match (slot f i).bind fun k => ps[k]? with
  | none => ⟨0#u32,0#u64⟩
  | some v => ⟨~~~v.1,v.2⟩

def stage (out : OutSecs) (ps : Places) : BaldStage.Sections where
  outputs := (rows out).val.map staged
  placements := fun f i => if i < (extent f).val then some (place ps f i) else none
  merges := []
  pools := fun _ => []
  commons := []
  frames := []
  note := none
  metadata := []

theorem placed {out ps} (run : classified out ps) :
    List.Forall₂ (fun a v => (stage out ps).placements a.file a.data.index = some ⟨~~~v.1,v.2⟩)
      PC.program.atoms.toList ps := by
  have n := six run
  have coords : PC.program.atoms.toList.map (fun a => (a.file,a.data.index)) =
      [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl
  rw [← List.forall₂_map_left_iff (f := fun a : SystemLink.Atom => (a.file,a.data.index))
    (R := fun (z : Nat × Nat) (v : Std.U32 × Std.U64) => (stage out ps).placements z.1 z.2 = some ⟨~~~v.1,v.2⟩),coords]
  clear run
  rcases ps with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,ps⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at n <;> try omega
  exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))

def secFlags (out : OutSecs) : Slice Std.U64 := over (·.flags) out.secs.slice

theorem inside {out ps} (run : classified out ps) : Inside (stage out ps) (secFlags out) := by
  obtain ⟨size,valid⟩ := indices run
  intro f _ i hi
  refine ⟨place ps f i,by simp [stage,hi],?_⟩
  unfold place
  split
  · exact .inl rfl
  · rename_i v hit
    obtain ⟨k,_,at_⟩ := Option.bind_eq_some_iff.mp hit
    have small := valid _ (List.mem_of_getElem? at_)
    exact .inr ⟨v.1,rfl,by omega,by simpa [secFlags,over,slice_val] using small⟩

def order : Slice LoadBody.Id := .from [0#u32,1#u32,2#u32] (by scalar_tac)

theorem ordered {out ps} (run : classified out ps) :
    ∃ ss, LoadBody.Ordered (rows out) order ss := by
  have n : (rows out).val.length = 3 := by simp [rows,over,slice_val,(indices run).1]
  refine ⟨[(rows out).val[0],(rows out).val[1],(rows out).val[2]],?_,by decide⟩
  change [(rows out).val[0]?,(rows out).val[1]?,(rows out).val[2]?] = _
  simp [n]

#print axioms chosen
#print axioms indices
#print axioms placed
#print axioms inside
#print axioms ordered
end LinkReference.Equivalence.DriverWriterAbsent.Sample
