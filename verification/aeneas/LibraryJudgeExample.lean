import LibraryJudge
import LibraryTargetCases

/-! What `judged` says of a thin archive `/x/libm.a`, whose only member is the file `m.o` beside it. -/
open Aeneas Aeneas.Std Result bald_library_target
open LinkReference.ScriptSource (piece fits)
open LibraryFormats LibraryMember LibraryJudge
namespace LibraryJudgeExample
set_option maxRecDepth 100000

private def back (l : List UInt8) : List Std.U8 := l.map fun x => ⟨x.toBitVec⟩
private theorem raw_back (l : List UInt8) : raw (back l) = l := by
  unfold raw back
  rw [List.map_map]
  exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)

private def array (n : Std.Usize) (l : List UInt8) : Array Std.U8 n := Array.make n ((back l ++ List.replicate n.val 0#u8).take n.val) (by simp)
private def vec (l : List UInt8) : alloc.vec.Vec Std.U8 := if h : (back l).length ≤ Std.Usize.max then alloc.vec.Vec.from (back l) h else alloc.vec.Vec.new _

private theorem array_exact {n : Std.Usize} {l : List UInt8} (h : l.length = n.val) : raw (array n l).val = l := by
  have : (back l ++ List.replicate n.val 0#u8).take n.val = back l := by
    rw [List.take_append_of_le_length (by simp [back,h]),List.take_of_length_le (by simp [back,h])]
  unfold array
  rw [Array.make_val,this,raw_back]
private theorem vec_exact {l : List UInt8} (h : l.length ≤ Std.Usize.max) : raw (vec l).val = l := by
  unfold vec
  rw [dite_eq_left (by simpa [back] using h),alloc.vec.Vec.from_val,raw_back]

/-- Files in memory. Its state is the file that it reads. -/
def memory (files : String → Option ByteArray) (path : String) : Library ByteArray where
  head f i := ok ((piece f i.val 20).map (array 20#usize),f)
  header f i := ok ((piece f i.val 60).map (array 60#usize),f)
  bytes f i n := ok ((piece f i.val n.val).map vec,f)
  text f := ok (some (vec f.data.toList),f)
  beside f title := ok (neighbour files path (raw title.val),f)

private theorem piece_length {b : ByteArray} {p n : Nat} {l : List UInt8} (h : piece b p n = some l) : l.length = n ∧ n ≤ b.size := by
  unfold LinkReference.ScriptSource.piece at h
  split at h
  · rename_i fits
    cases h
    rw [Array.length_toList]
    exact ⟨by show (b.extract p (p+n)).size = n; rw [ByteArray.size_extract]; omega,by omega⟩
  · cases h

private theorem reads (files : String → Option ByteArray) (path : String) (b : ByteArray) (small : b.size ≤ Std.Usize.max) : Reads (memory files path) b (· = b) where
  head f i good := by
    subst good
    refine ⟨_,_,rfl,rfl,?_⟩
    cases h : piece f i.val 20 with
    | none => rfl
    | some l => exact congrArg some (array_exact (piece_length h).1)
  header f i good := by
    subst good
    refine ⟨_,_,rfl,rfl,?_⟩
    cases h : piece f i.val 60 with
    | none => rfl
    | some l => exact congrArg some (array_exact (piece_length h).1)
  bytes f i n good := by
    subst good
    refine ⟨_,_,rfl,rfl,?_⟩
    cases h : piece f i.val n.val with
    | none => rfl
    | some l => exact congrArg some (vec_exact (by have := piece_length h; omega))
  text f good := by
    subst good
    exact ⟨_,_,rfl,rfl,vec_exact (by rw [Array.length_toList]; exact small)⟩

private theorem beside (files : String → Option ByteArray) (path : String) (b : ByteArray) (small : ∀ p c, files p = some c → c.size ≤ Std.Usize.max) :
    Beside (memory files path) (· = b) (neighbour files path) := by
  intro f title good
  subst good
  refine ⟨_,_,rfl,rfl,?_⟩
  cases h : neighbour files path (raw title.val) with
  | none => rfl
  | some c =>
    have tiny : c.size ≤ Std.Usize.max := by
      obtain ⟨t,_,found⟩ := Option.bind_eq_some_iff.mp h
      exact small _ _ found
    exact ⟨c,(· = c),rfl,reads files path c tiny,rfl,tiny⟩

/-- The header of an object for i386. -/
def object : ByteArray := ⟨(raw (LibraryTargetCases.raw LibraryTargetCases.i386)).toArray⟩
def archive : ByteArray := ⟨(raw (LibraryTargetCases.raw ("!<thin>\n" ++ LibraryTargetCases.member "m.o/" "20"))).toArray⟩
def files (p : String) : Option ByteArray := if p = "/x/m.o" then some object else none

/-- Bald gives this archive the verdict of the reference for x86-64. -/
theorem thin : ∃ f, suits (memory files "/x/libm.a") (Array.make 4#usize [2#u8,1#u8,62#u8,0#u8]) (toStr "elf64-x86-64") (toStr "elf64-x86-64")
    (array 20#usize (archive.extract 0 20).data.toList) archive = ok (verdict .x86 files "/x/libm.a" archive,f) := by
  have small : archive.size ≤ Std.Usize.max := Nat.le_trans (show archive.size ≤ 100 by decide +kernel) (by scalar_tac)
  have all_small : ∀ p c, files p = some c → c.size ≤ Std.Usize.max := by
    intro p c h
    unfold files at h
    split at h
    · cases h; exact Nat.le_trans (show object.size ≤ 100 by decide +kernel) (by scalar_tac)
    · cases h
  obtain ⟨f,run,_⟩ := judged .x86 files "/x/libm.a" (Array.make 4#usize [2#u8,1#u8,62#u8,0#u8]) (by decide +kernel) (toStr "elf64-x86-64") (toStr "elf64-x86-64")
    (fun w => by
      rw [names_x86]; unfold named
      rw [show raw (toStr "elf64-x86-64").val = "elf64-x86-64".toUTF8.data.toList by decide +kernel,Bool.or_self]) (array 20#usize (archive.extract 0 20).data.toList) (array_exact (by decide +kernel)) (reads files _ archive small)
    (beside files _ archive all_small) small all_small archive rfl
  exact ⟨f,run⟩

/-- The member is where the archive says, and it is for another machine. -/
theorem member : LinkReference.ScriptSource.thinMember archive [] 8 = some ("m.o".toUTF8.data.toList,0) ∧
    LinkReference.ScriptSource.memberSuits .x86 object 0 = false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

#print axioms thin
#print axioms member
end LibraryJudgeExample
