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

def ScanRoom (ss : List Segment) :=
  ∀ seg ∈ firstDynamic ss, seg.offset.val + seg.filesz.val + 16 < 2^64

def directoryReadable (s : Slice Std.U8) (ss : List Segment) : Bool :=
  match firstDynamic ss with
  | none => true
  | some seg => readable s seg.offset.val (seg.filesz.val / 16)

theorem directoryExact (elf : Elf) (s : Slice Std.U8) (room : ScanRoom elf.segments.val) :
    scan elf s = ok (if directoryReadable s elf.segments.val then .Ok (directory s elf.segments.val)
      else .Err (toStr "the dynamic section is malformed")) := by
  obtain ⟨rest, found⟩ := search
    scan.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3SegmentBool ()
    (fun seg => decide (seg.kind = 2#u32)) (by
      intro seg
      simp [scan.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3SegmentBool.call_mut,
        bald_elf_types.PT_DYNAMIC]) (alloc.vec.Vec.deref elf.segments) 0 elf.segments.val
        (by simp [alloc.vec.Vec.deref])
  unfold scan directory directoryReadable
  simp only [core.slice.Slice.iter, bind_ok, found]
  unfold firstDynamic at *
  cases h : elf.segments.val.find? (fun seg => decide (seg.kind = 2#u32)) with
  | none =>
    simp [core.option.Option.map, core.option.OptionResult.transpose,
      core.result.Result.Insts.CoreOpsTry.branch]
  | some seg =>
    obtain ⟨out, run, eq⟩ := scanRows s seg.offset seg.filesz seg.offset (alloc.vec.Vec.new Entry)
      (seg.filesz.val / 16) (room seg h) (by simp) (by omega) (by simp [alloc.vec.Vec.new])
    unfold runRows at run
    simp [core.option.Option.map,
      scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once,
      scan.closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionDynamicResultDynamicShared3Str.call_once,
      run]
    cases out with
    | none =>
      simp [alloc.vec.Vec.new] at eq
      simp [eq, core.option.Option.ok_or, core.option.OptionResult.transpose,
        core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some d =>
      by_cases valid : readable s seg.offset.val (seg.filesz.val / 16) <;>
        simp [valid, alloc.vec.Vec.new] at eq
      simp [core.option.Option.ok_or, core.option.OptionResult.transpose,
        core.result.Result.Insts.CoreOpsTry.branch, valid, ← eq, repack]

theorem scanRoomOf (s : Slice Std.U8) (ss : List Segment)
    (small : s.val.length + 16 < 2^64) (room : DirectoryRoom s ss) : ScanRoom ss :=
  fun seg h => by have := room seg h; omega

theorem readDirectory (elf : Elf) (s : Slice Std.U8)
    (small : s.val.length + 16 < 2^64) (room : DirectoryRoom s elf.segments.val) :
    scan elf s = ok (.Ok (directory s elf.segments.val)) := by
  rw [directoryExact elf s (scanRoomOf _ _ small room)]
  unfold directoryReadable
  split
  · rfl
  · rename_i seg h
    have := room seg h
    simp [readableInBounds s seg.offset.val (seg.filesz.val / 16) (by omega)]

#print axioms directoryExact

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

theorem reopenExact (s : Slice Std.U8) (header : 64 ≤ s.val.length)
    (space : s.val.length + 8 ≤ Std.Usize.max) (room : ProgramOK s → ScanRoom (programs s)) :
    reopen s ⦃ out => out = if ProgramOK s ∧ directoryReadable s (programs s)
      then some (imageFromBytes s) else none ⦄ := by
  unfold reopen
  apply WP.spec_bind (programBounds s header space)
  intro out eq
  cases out with
  | none =>
    have bad : ¬ProgramOK s := by simpa using eq.symm
    simp [bad]
  | some v =>
    by_cases valid : ProgramOK s
    case neg => simp [valid] at eq
    simp [valid] at eq
    have fits : ScanRoom v.val := by rw [eq]; exact room valid
    simp only [directoryExact ⟨v, s⟩ s fits, imageFromBytes, ← eq, repack, valid, true_and]
    split <;> simp

#print axioms reopenExact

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
