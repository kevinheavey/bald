import RelrDynamic
import RelrHeaders

/-! Reconstruct the two reader inputs from the bytes, without retaining
any state from the link that produced the file. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

/-- Repack a list as a model vector. The second branch is unreachable
for lists proved equal to a Rust vector's contents. -/
def pack {α : Type} (xs : List α) : alloc.vec.Vec α :=
  if h : xs.length ≤ Std.Usize.max then .from xs h else alloc.vec.Vec.new α

theorem repack {α : Type} (v : alloc.vec.Vec α) : pack v.val = v := by
  unfold pack
  rw [dite_eq_left v.property]
  exact alloc.vec.Vec.ext _ _ (by simp)

def firstDynamic (ss : List Segment) := ss.find? fun s => decide (s.kind = 2#u32)

def directory (s : Slice Std.U8) (ss : List Segment) : Option decode.Dynamic :=
  (firstDynamic ss).map fun seg => ⟨pack (rows s seg.offset.val (seg.filesz.val / 16))⟩

def DirectoryRoom (s : Slice Std.U8) (ss : List Segment) :=
  ∀ seg ∈ firstDynamic ss, seg.offset.val + seg.filesz.val ≤ s.val.length

theorem readDirectory (elf : Elf) (s : Slice Std.U8)
    (small : s.val.length + 16 < 2^64) (room : DirectoryRoom s elf.segments.val) :
    scan elf s = ok (.Ok (directory s elf.segments.val)) := by
  obtain ⟨rest, found⟩ := search
    scan.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3SegmentBool ()
    (fun seg => decide (seg.kind = 2#u32)) (by
      intro seg
      simp [scan.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3SegmentBool.call_mut,
        bald_elf_types.PT_DYNAMIC]) (alloc.vec.Vec.deref elf.segments) 0 elf.segments.val
        (by simp [alloc.vec.Vec.deref])
  unfold scan directory
  simp only [core.slice.Slice.iter, bind_ok, found]
  unfold firstDynamic at *
  cases h : elf.segments.val.find? (fun seg => decide (seg.kind = 2#u32)) with
  | none =>
    simp [core.option.Option.map, core.option.OptionResult.transpose,
      core.result.Result.Insts.CoreOpsTry.branch]
  | some seg =>
    obtain ⟨d, run, eq⟩ := scanRows s seg.offset seg.filesz seg.offset (alloc.vec.Vec.new Entry)
      (seg.filesz.val / 16) small (room seg h) (by simp) (by omega) (by simp [alloc.vec.Vec.new])
    simp [alloc.vec.Vec.new] at eq
    unfold runRows at run
    simp [core.option.Option.map,
      scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once,
      scan.closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionDynamicResultDynamicShared3Str.call_once,
      run, core.option.Option.ok_or, core.option.OptionResult.transpose,
      core.result.Result.Insts.CoreOpsTry.branch, ← eq, repack]

def imageFromBytes (s : Slice Std.U8) : Image :=
  ⟨⟨⟨pack (programs s), s⟩, directory s (programs s)⟩⟩

def reopen (s : Slice Std.U8) : Result (Option Image) := do
  let opt ← headers s
  match opt with
  | none => ok none
  | some ss =>
    let elf : Elf := ⟨ss, s⟩
    let dir ← scan elf s
    match dir with
    | .Err _ => ok none
    | .Ok d => ok (some ⟨⟨elf, d⟩⟩)

theorem coldRead (s : Slice Std.U8) (small : s.val.length + 16 < 2^64)
    (ph : HeaderRoom s) (dyn : DirectoryRoom s (programs s)) :
    reopen s ⦃ r => r = some (imageFromBytes s) ⦄ := by
  unfold reopen imageFromBytes
  apply WP.spec_bind (readHeaders s ph)
  rintro _ ⟨ss, rfl, eq⟩
  rw [← eq] at dyn
  simp only [← eq, repack, readDirectory ⟨ss,s⟩ s small dyn, bind_ok, WP.spec_ok]

#print axioms coldRead
#print axioms reopen
end Relr.Extracted.Reader
