import PatchedFile
import IncrementalElfWritesStamp

/-! Stream 11. Run the translated `bald_output_patch_windows::write_operation`
on the actual old bytes. A plan still owes local evidence that each operation
serves its piece. There is no premise about the contents of a fresh link. -/
open Aeneas Aeneas.Std Result bald_output_patch_windows
open PatchedLink (Piece Steady Mends Keeps)
open WriteOperation (Filling Image Fills)
namespace IncrementalElf.Production

def byte (x : Std.U8) := UInt8.ofBitVec x.bv

def pack (s : Slice Std.U8) : ByteArray := ⟨(s.val.map byte).toArray⟩

def image (m : Image) : PatchedLink.Image UInt8 := fun j => (m j).map byte

def piece (p : Piece Std.U8) : Piece UInt8 :=
  ⟨p.start,p.bytes.map byte,p.stop,fun k => (p.field k).map byte⟩

def filling (f : Filling) := fun a b i => byte (f a b i)

theorem pack_bytes (s : Slice Std.U8) : bytes (pack s) = image (s.val[·]?) := by
  funext j
  simp [bytes,pack,image]

private theorem steady {p q : Piece Std.U8} {w : Nat → Prop} (h : Steady p q w) :
    Steady (piece p) (piece q) w := by
  refine ⟨h.start,by simp [piece,h.size],by simp [piece,h.field],fun k hit => h.covers k ?_,fun k hw miss => ?_⟩
  · simpa [piece] using hit
  · have f : q.field k = none := by simpa [piece] using miss
    simp [piece,h.windows k hw f]

/-- Transfer each kind of repair, including the bytes protected by relocation windows. -/
theorem mends {p q : Piece Std.U8} {f : Filling} {a b : Image} (h : Mends f a b p q) :
    Mends (filling f) (image a) (image b) (piece p) (piece q) := by
  cases h with
  | untouched w s done =>
    refine .untouched w (steady s) fun j has => ⟨congrArg (Option.map byte) (done j has).1,fun lt out => ?_⟩
    simpa [image,piece] using congrArg (Option.map byte) ((done j has).2 (by simpa [piece] using lt) out)
  | restored w s done =>
    refine .restored w (steady s) fun j has => ⟨fun lt out => ?_,fun miss => ?_⟩
    · simpa [image,piece] using congrArg (Option.map byte) ((done j has).1 (by simpa [piece] using lt) out)
    · exact congrArg (Option.map byte) ((done j has).2 (by simpa [piece] using miss))
  | resized d =>
    refine .resized ⟨fun k v lt field => ?_,fun k lt none_ => ?_,fun j lo hi => ?_⟩
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp field
      exact congrArg (Option.map byte) (d.fields k x (by simpa [piece] using lt) hx)
    · simpa [image,piece] using congrArg (Option.map byte)
        (d.copied k (by simpa [piece] using lt) (by simpa [piece] using none_))
    · simpa [image,piece,filling] using congrArg (Option.map byte) (d.filled j (by simpa [piece] using lo) hi)

variable {σ N : Type} [Foreign σ] [ForeignCalls σ]

def pair (s : PatchedFile.Step (σ := σ)) := (piece s.1.1,piece s.1.2)

/-- From bounded pieces and their validated operations to the in-place branch
of the history relation. Even the old stamp bytes are untouched by the operations.
Only the separate final digest store may change them. -/
theorem inplace {old new : ReplacedLink.Layout N UInt8} (map : Slice Std.U8)
    (steps : List (PatchedFile.Step (σ := σ))) (slack : Slack) (f : Filling)
    (keeps : Keeps old.written new.written (steps.map pair))
    (placed : ReplacedLink.Sound new) (fill : new.fill = filling f) (fills : Fills (σ := σ) slack f)
    (rooms : ∀ s ∈ steps, s.1.2.start + s.1.2.bytes.length ≤ s.1.2.stop)
    (serves : ∀ s ∈ steps, PatchedFile.Serves f slack.exec_ranges.val map.val.length
      (map.val[·]?) s.1.1 s.1.2 s.2)
    (stamp : ∀ s ∈ new.stamp, s.stop ≤ map.val.length) :
    ∃ out, PatchedFile.apply slack map (steps.filterMap (·.2)) = ok out ∧
      out.val.length = map.val.length ∧
      Writes old new (pack map) (publish new.zero new.stamp (pack out)) ∧
      ∀ j, (∀ p ∈ new.written.pieces, ¬ p.Has j) →
        (∀ s ∈ new.stamp, ¬ (s.start ≤ j ∧ j < s.stop)) →
        bytes (publish new.zero new.stamp (pack out)) j = bytes (pack map) j := by
  have pieces : new.written.pieces = steps.map (fun s => piece s.1.2) := by
    rw [keeps.after]; simp [List.map_map,pair,Function.comp_def]
  have apart := placed.image.pieces
  rw [pieces,List.pairwise_map] at apart
  obtain ⟨m,runs⟩ := PatchedFile.serves_runs steps rooms apart serves
  obtain ⟨out,run,len,holds⟩ := PatchedFile.apply_exact fills runs (map := map) ⟨rfl,fun _ => rfl⟩
  obtain ⟨all,rest⟩ := PatchedFile.all_mended steps rooms apart serves runs
  have away : ∀ j, (∀ p ∈ new.written.pieces, ¬ p.Has j) → image m j = bytes (pack map) j := by
    intro j outside
    rw [pack_bytes]
    exact congrArg (Option.map byte) (rest j fun s hs => outside _ (by rw [pieces]; exact List.mem_map_of_mem hs))
  have finish : bytes (publish new.zero new.stamp (pack out)) = PatchedLink.stamped new.zero new.stamp (image m) := by
    rw [publish_exact,pack_bytes,show (out.val[·]?) = m from funext holds]
    intro s hs
    simpa [pack,len] using stamp s hs
  refine ⟨out,run,len,.inplace keeps placed ?_ (fun j h _ => away j h) finish,?_⟩
  · intro x mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    rw [pack_bytes,fill]
    exact mends (all s hs)
  · intro j outside unstamped
    rw [finish,← away j outside]
    cases h : new.stamp with
    | none => rfl
    | some s => exact ite_eq_right (unstamped s h)

#print axioms pack_bytes
#print axioms mends
#print axioms inplace
end IncrementalElf.Production
