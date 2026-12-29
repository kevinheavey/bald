import DriverFrameStorage
import PlacedClasses

/-! Successful calls at the sinks, with the operands of each delivery.
For serial assignments the translated write_row and the two direct
slice stores share a file slice. In the packed pass, read the old
class from that very slot and replace it with place_class's return. -/
open Aeneas Aeneas.Std Result SystemLink
open DriverFrameChoice bald_layout_bin_serial
open bald_layout_bin_serial.bald_layout_bin_chunks (PackedClass SecClass FileMergeId)
open bald_layout_merge_types (OutputSectionId MergeMapId)

namespace DriverFrameStorage
abbrev SerialRow := bald_layout_bin_serial.bald_layout_placement.Placement

def raw (p : SerialRow) : Placement := ⟨p.out_sec.bv,p.offset.bv⟩
def unpack (p : PackedClass) := raw (PlacedClasses.read p)

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- Only operands are related here. In particular the local merge ordinal
is resolved by the supplied function, and a normal class indexes starts. -/
inductive Operands {M : Type} (maps : core.ops.function.Fn M FileMergeId MergeMapId)
    (env : M) (starts : Slice (OutputSectionId × Std.U64)) (a : Args) : Choice → SecClass → Prop
  | skip : Operands maps env starts a .skip .Dropped
  | property : Operands maps env starts a .property .Property
  | attributes : Operands maps env starts a .attributes .RiscvAttrs
  | unwind : Operands maps env starts a .unwind .EhFrame
  | merge {id} : maps.call env id = ok ⟨a.mapId⟩ → Operands maps env starts a .merge (.Merge id)
  | place {chunk rel start} : starts.val[chunk.val]? = some (⟨a.outputId⟩,start) →
      start.val + rel.val = a.offset.toNat → Operands maps env starts a .place (.Normal chunk rel)

private theorem packed_row {M : Type} {maps : core.ops.function.Fn M FileMergeId MergeMapId}
    {env : M} {starts : Slice (OutputSectionId × Std.U64)} {a : Args} {c : Choice}
    {old new : PackedClass} {cls : SecClass} (code : old.get = ok cls)
    (args : Operands maps env starts a c cls)
    (call : runs.place_class maps old starts env = ok new) : unpack new = payload a c := by
  have fit : PlacedClasses.Fit maps env starts cls := by
    cases args with
    | place here off => exact ⟨_,_,here,off.symm ▸ a.offset.isLt⟩
    | merge number =>
      refine ⟨_,⟨bald_layout_placement.MERGE_SEC,UScalar.cast .U64 (⟨a.mapId⟩ : Std.U32)⟩,number,?_⟩
      simp only [bald_layout_placement.Placement.merge,bald_layout_merge_types.MergeMapId.get,bind_ok,lift]
    | _ => trivial
  obtain ⟨p,made,row⟩ := PlacedClasses.class_placed code fit
  cases (show p = new by simpa using made.symm.trans call)
  unfold unpack
  cases args with
  | place here off =>
    obtain ⟨id,start,atStart,sum,offset⟩ := row
    cases Option.some.inj (atStart.symm.trans here)
    have target : (PlacedClasses.read new).out_sec.bv = ~~~a.outputId := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_not]
      change (PlacedClasses.read new).out_sec.bv.toNat + a.outputId.toNat = 2^32 - 1 at sum
      omega
    exact congrArg₂ Placement.mk target (BitVec.eq_of_toNat_eq (offset.trans off))
  | merge number =>
    obtain ⟨id,atId,made⟩ := row
    cases same (atId.symm.trans number)
    simp only [bald_layout_placement.Placement.merge,bald_layout_merge_types.MergeMapId.get,bind_ok,lift] at made
    rw [← same made]
    simp [payload,raw,global_simps]
  | skip | property | attributes | unwind =>
    simp only [PlacedClasses.RowOf] at row
    rw [row]
    simp [payload,raw,zero,global_simps]

inductive Call : Mir.Path → Choice → Args → Nat → List Placement → List Placement → Prop
  | idle {c a i xs} : stores .serial c = false → Call .serial c a i xs xs
  | place {a : Args} {n : Std.Usize} {xs ys : Slice SerialRow} :
      write_row xs n ⟨a.outputId⟩ ⟨a.offset⟩ = ok ys →
      Call .serial .place a n.val (xs.val.map raw) (ys.val.map raw)
  | merge {a : Args} {n : Std.Usize} {xs ys : Slice SerialRow} {p} :
      bald_layout_placement.Placement.merge ⟨a.mapId⟩ = ok p → Slice.update xs n p = ok ys →
      Call .serial .merge a n.val (xs.val.map raw) (ys.val.map raw)
  | unwind {a} {n : Std.Usize} {xs ys : Slice SerialRow} :
      Slice.update xs n ⟨bald_layout_placement.EH_FRAME_SEC,0#u64⟩ = ok ys →
      Call .serial .unwind a n.val (xs.val.map raw) (ys.val.map raw)
  | packed {M : Type} {maps : core.ops.function.Fn M FileMergeId MergeMapId}
      {env : M} {starts : Slice (OutputSectionId × Std.U64)} {a : Args} {c : Choice}
      {xs ys : Slice PackedClass} {n : Std.Usize} {old new : PackedClass} {cls : SecClass} :
      xs.val[n.val]? = some old → old.get = ok cls → Operands maps env starts a c cls →
      runs.place_class maps old starts env = ok new → Slice.update xs n new = ok ys →
      Call .packed c a n.val (xs.val.map unpack) (ys.val.map unpack)

private theorem put {T : Type} {xs ys : Slice T} {n : Std.Usize} {p : T}
    (run : Slice.update xs n p = ok ys) (f : T → Placement) :
    n.val < (xs.val.map f).length ∧ ys.val.map f = (xs.val.map f).set n.val (f p) := by
  unfold Slice.update at run
  split at run
  · simp at run
  · rename_i y here
    rw [← same run]
    have lt := (List.getElem?_eq_some_iff.mp here).choose
    simp [lt,List.map_set]

theorem step {path : Mir.Path} {c : Nat → Choice} {a : Nat → Args} {i xs ys}
    (call : Call path (c i) (a i) i xs ys) : update path c a xs i = some ys := by
  unfold update
  generalize c i = choice at *
  generalize a i = args at *
  cases call with
  | idle no => simp [no]
  | place run =>
    unfold write_row at run
    simp only [bind_ok,lift,core.convert.IntoFrom.into,bald_layout_merge_types.OutputSectionId.get,
      bald_layout_placement.PlacementTarget.Insts.CoreConvertFromOutputSectionId.from] at run
    obtain ⟨lt,eq⟩ := put run raw
    simp only [eq,stores,ite_true,ite_eq_left lt]
    rfl
  | merge made run =>
    simp only [bald_layout_placement.Placement.merge,bald_layout_merge_types.MergeMapId.get,
      bind_ok,lift] at made
    cases same made
    obtain ⟨lt,eq⟩ := put run raw
    simp only [eq,stores,ite_true,ite_eq_left lt]
    simp [payload,raw,global_simps]
  | unwind run =>
    obtain ⟨lt,eq⟩ := put run raw
    simp only [eq,stores,ite_true,ite_eq_left lt]
    simp [payload,raw,global_simps]
  | packed _ code operands run store =>
    obtain ⟨lt,eq⟩ := put store unpack
    have yes : stores .packed choice = true := by cases choice <;> rfl
    rw [eq,packed_row code operands run,ite_eq_left yes,ite_eq_left lt]

inductive Calls (path : Mir.Path) (c : Nat → Choice) (a : Nat → Args) :
    List Placement → List Nat → List Placement → Prop
  | nil {xs} : Calls path c a xs [] xs
  | cons {xs mid ys i rest} : Call path (c i) (a i) i xs mid →
      Calls path c a mid rest ys → Calls path c a xs (i :: rest) ys

theorem fileRun {r : Resolved} {f path g a xs order ys}
    (ready : Ready path r.files[f]!.sections.size xs order)
    (once : path = .packed → order.Nodup)
    (calls : Calls path (choose r f g) a xs order ys) : Nonempty (FileRun r f ys) := by
  refine ⟨⟨path,g,a,order,xs,ready,once,?_⟩⟩
  clear ready once
  induction calls with
  | nil => rfl
  | cons call _ ih =>
    rw [List.foldlM_cons,step call]
    exact ih

#print axioms step
#print axioms fileRun
end DriverFrameStorage
