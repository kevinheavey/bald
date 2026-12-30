import MachoLinkFrameReads
import UnwindSpans

/-! If the Lean linker reads the unwind records of an object, Bald finds the same ones. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write bald_macho_unwind
open LeFields (word)
open MachoLink (ObjectFile Fixup)
open MachoLink.Frames (State Records)
open UnwindSpans
namespace UnwindAccepted

theorem field_word {l : List Std.U8} {p n : Nat} (h : CoreLink.field (LinkBytes.bytes l) p 4 = .ok n) : p+4 ≤ l.length ∧ n = word l p := by
  have fits : p+4 ≤ l.length := by simpa using MachoLink.Read.field_fits h
  rw [LinkFields.field_unsigned _ _ _ fits] at h
  exact ⟨fits,(Except.ok.inj h).symm⟩

theorem blank_zeros {l : List Std.U8} {p : Nat} (h : MachoLink.Read.blank (LinkBytes.bytes l) p = true) : ∀ i, p ≤ i → (h : i < l.length) → l[i].val = 0 := by
  intro i low lt
  have := List.all_eq_true.mp h (i-p) (List.mem_range.mpr (by simp; omega))
  rw [show p+(i-p) = i by omega] at this
  have get : (LinkBytes.bytes l).get! i = LinkBytes.raw l[i] := by
    simp [LinkBytes.bytes,ByteArray.get!,lt]
  rw [get] at this
  have := congrArg UInt8.toNat (eq_of_beq this)
  simpa [LinkBytes.raw] using this

theorem tiles {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {l : List Std.U8} (data : (f.sections[k]!).data = LinkBytes.bytes l) {p : Nat} {x y : State} {ps : List (Nat × Nat)}
    (r : Records f k fixups p x ps y) : ∃ rs, Tiles l p rs ∧ rs.map (fun r => (r.1,r.2.1)) = ps := by
  induction r with
  | done => rw [data]; exact ⟨[],.done (by simp) fun i low lt => by simp at low; omega,rfl⟩
  | stop _ zeros =>
    rw [data] at zeros
    exact ⟨[],zeros_tile _ _ (Nat.le_refl _) (blank_zeros zeros),rfl⟩
  | skip zero _ ih =>
    rw [data] at zero
    obtain ⟨fits,is⟩ := field_word zero
    obtain ⟨rs,t,same⟩ := ih
    exact ⟨rs,.zero fits is.symm t,same⟩
  | @next p n x y z ps size long small fits _ _ ih =>
    rw [data] at size
    obtain ⟨_,rfl⟩ := field_word size
    obtain ⟨rs,t,is⟩ := ih
    have fits : p+4+word l p ≤ l.length := by rw [data] at fits; simpa using fits
    exact ⟨_,.record long small fits t,by rw [List.map_cons,is]⟩

/-- **Bald finds the records that the Lean linker reads.** -/
theorem spans_read {f : ObjectFile} {k : Nat} {x y : State} {s : MachoLink.Section} {d : Slice Std.U8} (run : MachoLink.Frames.section_ f k x = .ok (y,s)) (data : (f.sections[k]!).data = LinkBytes.bytes d.val) :
    ∃ fixups ps, Records f k fixups 0 { x with commons := {}, added := #[] } ps y ∧
      ∃ rs, Tiles d.val 0 rs ∧ rs.map (fun r => (r.1,r.2.1)) = ps ∧ ∃ o, prune.spans d = ok o ∧ match o with
        | none => ps = []
        | some v => v.val.map plain = rs := by
  obtain ⟨ps,r⟩ := MachoLink.Frames.section_ok run
  obtain ⟨rs,t,is⟩ := tiles data r
  obtain ⟨o,ran,found⟩ := spans_run t
  refine ⟨_,ps,r,rs,t,is,o,ran,?_⟩
  cases o with
  | none => simp only at found ⊢; rw [← is,found]; rfl
  | some v => exact found.1

#print axioms spans_read
end UnwindAccepted
