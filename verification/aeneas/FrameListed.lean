import FrameCopied

/-! The claim about unwind records finds what Bald writes for one function: the record, its header, and the address of the code. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkLayout FrameField
open SystemLink.Meaning (Case)
open SystemLink.Stages (Described Listing)
open FrameFields FrameCopied
namespace FrameListed
variable {σ : Type} [Foreign σ]

/-- An address is read the same from the same bytes. -/
theorem address_same {b b' : ByteArray} {p p' : Nat} (enc at_ : Nat) (h : ∀ i < 8, Relr.Elf.bytes b (p+i) = Relr.Elf.bytes b' (p'+i)) :
    SystemLink.Frames.address b enc p at_ = SystemLink.Frames.address b' enc p' at_ := by
  unfold SystemLink.Frames.address
  cases e : SystemLink.Frames.pointerSize .x86 enc with
  | none => rfl
  | some n =>
    have small : n ≤ 8 := by
      unfold SystemLink.Frames.pointerSize at e
      split at e <;> simp at e <;> first | omega | (subst e; decide)
    have same : SystemLink.Machine.x86.read b p n = SystemLink.Machine.x86.read b' p' n := number_same fun i lt => h i (by omega)
    simp only [same]

/-- **The claim finds the record of a function that Bald wrote** at `a`, with its header at `h`. Both are copies of those of the inputs (`FrameCopied.copied`), and the bytes
of the record are those that `fde_written` describes. -/
theorem listed {c : Case} {d : Described} {start first a h p p' code : Nat} (fde : d.record.cie = some start) (header : d.header.start = start)
    (rules : SystemLink.Frames.instructions c.program.atoms[d.atom]!.data.data start d.encoding d.record.start = .ok first)
    (record : SystemLink.Stages.Copied c d.atom d.record a p) (its : SystemLink.Stages.Copied c d.atom d.header h p')
    {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan} {back : Std.U32} {raw out : List Std.U8}
    (bytes : FrameWritten.Described s frag place what back raw out) (region : Region c a p out) (long_ : 16 ≤ out.length)
    (before : h ≤ a+4) (points : back.val = a+4-h)
    (reads : SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) d.encoding 0 (a+8) = .ok code) (is : Listing.codeOf c d = some code) :
    Listing.written c d a = true := by
  have word : c.number (a+4) 4 = some (a+4-h) := by
    rw [region.number 4 4 (by omega),bytes.points,LeFields.bytes_value,points]
  refine SystemLink.Stages.written_of_copied fde header rules record word (p' := p') ?_ (region.near 8 8 (by omega)) ?_ is
  · rw [show a+4-(a+4-h) = h by omega]; exact its
  · rw [← reads]
    refine address_same _ _ fun i lt => ?_
    rw [Nat.add_assoc,region.bytes (8+i) (by omega),byte_at _ _ (by rw [List.length_drop]; omega)]
    simp

#print axioms listed
end FrameListed
