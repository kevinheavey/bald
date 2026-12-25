import FrameListed
import UnwindLaid

/-! What Bald wrote for the records of an output, as the pieces that a reader finds from the start of `.eh_frame` on (`Laid`). `lists_of_filled` goes from them to
the condition of the claim. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkLayout FrameField
open SystemLink.Meaning (Case)
open SystemLink.Frames (Step Piece personality readable)
open SystemLink.Stages (Copied Held)
open FrameFields FrameWritten FrameCopied
namespace FrameLists
variable {σ : Type} [Foreign σ]

theorem _root_.FrameCopied.Region.held {c : Case} {a p : Nat} {out : List Std.U8} (region : Region c a p out) : Held c a p out.length :=
  ⟨fun k m _ fits => region.near k m fits,SystemLink.Stages.near_inside (region.near 0 out.length (by omega))⟩

/-- A number at `k` in the record is that of its bytes. -/
theorem _root_.FrameCopied.Region.reads {c : Case} {a p : Nat} {out : List Std.U8} (region : Region c a p out) (k n : Nat) (fits : k+n ≤ out.length) :
    Relr.Elf.number c.bytes (p+k) n = Stub.unsigned ((out.drop k).take n) := by
  have := region.number k n fits
  simp only [Case.number,region.near k n fits,Option.map_some,Option.some.injEq] at this
  exact this

/-- A field that no relocation changes has the input's bytes. -/
theorem kept {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan} {free : Nat → Prop} {raw out : List Std.U8}
    (wrote : Wrote s frag place what free raw out) (k n : Nat) (fixed : ∀ q, k ≤ q → q < k+n → ¬free q)
    (behind : ∀ i y, Row s frag i y → ∀ kind at_ v a, what i = some (kind,at_,v,a) → k+n ≤ at_.val) : (out.drop k).take n = (raw.drop k).take n := by
  refine List.ext_getElem? fun t => ?_
  simp only [List.getElem?_take,List.getElem?_drop]
  split
  · exact wrote.other (k+t) (fixed _ (by omega) (by omega)) fun i y row kind at_ v a is inside => by have := behind i y row kind at_ v a is; omega
  · rfl

/-- **A header that Bald wrote is a piece.** -/
theorem header {c : Case} {i a p off addr : Nat} {r : SystemLink.Frames.Record} {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan}
    {raw out : List Std.U8} (wrote : Wrote s frag place what (fun _ => False) raw out) (region : Region c a p out) (copy : Copied c i r a p) (size : out.length = r.size) (behind : ∀ i y, Row s frag i y → ∀ k at_ v a, what i = some (k,at_,v,a) → 8 ≤ at_.val)
    (zero : Stub.unsigned ((raw.drop 4).take 4) = 0) : Step c.bytes off addr p ⟨r.size,none⟩ := by
  have := copy.long
  refine copy.header (size ▸ region.held) ?_
  rw [region.reads 4 4 (by omega),kept wrote 4 4 (fun _ _ _ h => h) behind,zero]

/-- **So is a frame description**, with the address of its code. -/
theorem description {c : Case} {i a p ah ph off addr enc code n w : Nat} {r h : SystemLink.Frames.Record} {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag}
    {place : Std.U64} {what : Plan} {back : Std.U32} {raw out header_ : List Std.U8} (bytes : Described s frag place what back raw out) (region : Region c a p out)
    (copy : Copied c i r a p) (size : out.length = r.size)
    (its : Copied c i h ah ph) (regionIts : Region c ah ph header_) (sizeIts : header_.length = h.size)
    (origin : off ≤ p) (at_ : a = addr+(p-off)) (behind : ah < a+4) (files : ph+(a+4-ah) = p+4) (points : back.val = a+4-ah)
    (fit : readable (c.data i).data .x86 h.start (h.start+h.size) = true) (room : h.start+h.size ≤ (c.data i).data.size)
    (calm : ∀ s ∈ h.relocs, ∀ rule, SystemLink.X86.rule s.code = some rule → ∀ q, s.offset-h.start ≤ q → q < s.offset-h.start+rule.width →
      ∃ f ∈ personality (c.data i).data h.start, f.1 ≤ h.start+q ∧ h.start+q < f.1+f.2)
    (encodes : SystemLink.Frames.encoding (c.data i).data h.start = .ok enc) (width : SystemLink.Frames.pointerSize .x86 enc = some w) (long_ : 8+2*w ≤ r.size) (wide : 16 ≤ r.size)
    (still : ∀ s ∈ r.relocs, ∀ rule, SystemLink.X86.rule s.code = some rule → s.offset-r.start+rule.width ≤ 8+w ∨ 8+2*w ≤ s.offset-r.start)
    (reads : SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) enc 0 (a+8) = .ok code)
    (extent_ : SystemLink.Frames.extent (c.data i).data enc (r.start+8) = .ok n) : Step c.bytes off addr p ⟨r.size,some ⟨code,n,a⟩⟩ := by
  refine copy.description (size ▸ region.held) its (sizeIts ▸ regionIts.held) origin at_ behind files ?_ fit room calm encodes width long_ still ?_ extent_
  · rw [region.reads 4 4 (by omega),bytes.points,LeFields.bytes_value,points]
  · rw [← reads]
    refine FrameListed.address_same _ _ fun i lt => ?_
    rw [Nat.add_assoc,region.bytes (8+i) (by omega),byte_at _ _ (by rw [List.length_drop]; omega)]
    simp

/-- The description leads back to its header, which is in the section, too. -/
theorem back {c : Case} {a p ah ph off code n : Nat} {s s' : InputFrames (σ := σ)} {frag frag' : bald_layout_script_types.Frag} {place place' : Std.U64} {what what' : Plan}
    {back : Std.U32} {raw out raw' header_ : List Std.U8} (bytes : Described s frag place what back raw out) (region : Region c a p out) (wide : 16 ≤ out.length)
    (its : Wrote s' frag' place' what' (fun _ => False) raw' header_) (regionIts : Region c ah ph header_) (long_ : 8 ≤ header_.length)
    (files : ph+(a+4-ah) = p+4) (points : back.val = a+4-ah) (origin : off ≤ ph)
    (free : ∀ i y, Row s' frag' i y → ∀ k at_ v a, what' i = some (k,at_,v,a) → 8 ≤ at_.val) (zero : Stub.unsigned ((raw'.drop 4).take 4) = 0) :
    SystemLink.Stages.Back c.bytes off p ⟨out.length,some ⟨code,n,a⟩⟩ := by
  intro _
  have word : Relr.Elf.number c.bytes (p+4) 4 = a+4-ah := by rw [region.reads 4 4 (by omega),bytes.points,LeFields.bytes_value,points]
  refine ⟨wide,by omega,?_⟩
  rw [word,show p+4-(a+4-ah) = ph by omega,regionIts.reads 4 4 (by omega),kept its 4 4 (fun _ _ _ h => h) free,zero]

/-- A part of a region. -/
theorem part {c : Case} {a p k m : Nat} {out : List Std.U8} (region : Region c a p out) (fits : k+m ≤ out.length) (fixed : c.constant (a+k) m 4 = true) :
    Region c (a+k) (p+k) ((out.drop k).take m) := by
  have len : ((out.drop k).take m).length = m := by rw [List.length_take,List.length_drop]; omega
  refine ⟨fun j n le => ?_,fun j n le => ?_,fun j lt => ?_,by rw [len]; exact fixed⟩
  · rw [Nat.add_assoc,Nat.add_assoc]; exact region.near _ _ (by omega)
  · rw [Nat.add_assoc]; exact region.still _ _ (by omega)
  · rw [Nat.add_assoc,region.bytes (k+j) (by omega)]
    simp

/-- **What `write_run` leaves for all records is what a reader finds from the start of the section on**, if the records lie one after another and an end mark follows.
`S i` is what `FrameWrittenRun.written` says about the bytes of record `i`. -/
theorem laid {c : Case} {base p : Nat} {out : List Std.U8} (region : Region c base p out) {frags : List bald_layout_script_types.Frag} {xs : List Piece}
    {S : Nat → List Std.U8 → Prop} (bytes : ∀ (i : Nat) f, frags[i]? = some f → S i ((out.drop f.out_off.val).take f.len.val))
    (places : ∀ (i : Nat) f, frags[i]? = some f → f.out_off.val = SystemLink.Frames.total (xs.take i)) (count : xs.length = frags.length)
    (sizes : ∀ (i : Nat) f x, frags[i]? = some f → xs[i]? = some x → x.size = f.len.val)
    (steps : ∀ (i : Nat) f x, frags[i]? = some f → xs[i]? = some x → ∀ o, S i o → o.length = f.len.val → Region c (base+f.out_off.val) (p+f.out_off.val) o →
      Step c.bytes p base (p+f.out_off.val) x)
    (fixed : ∀ (i : Nat) f, frags[i]? = some f → c.constant (base+f.out_off.val) f.len.val 4 = true)
    (length : out.length = SystemLink.Frames.total xs+4) (mark : (out.drop (SystemLink.Frames.total xs)).take 4 = [0#u8,0#u8,0#u8,0#u8]) :
    SystemLink.Frames.Laid c.bytes p base p xs := by
  have whole := SystemLink.Stages.near_inside (region.near 0 out.length (by omega))
  refine SystemLink.Frames.laid_of_steps xs p (fun i h => ?_) ?_ (by omega)
  · have lt : i < frags.length := by omega
    have f : frags[i]? = some frags[i] := List.getElem?_eq_getElem lt
    have x : xs[i]? = some xs[i] := List.getElem?_eq_getElem h
    have size := sizes i _ _ f x
    have fits : frags[i].out_off.val+frags[i].len.val ≤ out.length := by
      rw [places i _ f,← size,length]
      have split := congrArg SystemLink.Frames.total (List.take_append_drop i xs)
      have one : SystemLink.Frames.total (xs[i] :: xs.drop (i+1)) = xs[i].size+SystemLink.Frames.total (xs.drop (i+1)) := by
        unfold SystemLink.Frames.total; rw [List.map_cons,List.sum_cons]
      rw [List.drop_eq_getElem_cons h,SystemLink.Stages.total_append,one] at split
      omega
    rw [← places i _ f]
    exact steps i _ _ f x _ (bytes i _ f) (by rw [List.length_take,List.length_drop]; omega) (part region fits (fixed i _ f))
  · rw [region.reads _ 4 (by omega),mark]; rfl

#print axioms laid
#print axioms back
#print axioms header
#print axioms description
end FrameLists
