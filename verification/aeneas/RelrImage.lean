import RelrLookup
import RelrDecode

/-! Resolve the dynamic table and run the checked decoder on its file bytes. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader RustDecode decode

def imageTags (image : Image) := image.parsed.dynamic.bind tagsFor

def payload (elf : Elf) (address size : Std.U64) :=
  (fileOffset elf address).bind fun pos => Reader.window elf.data pos size.val

/-- Only a table actually presented to the decoder needs room to expand. -/
def TableRoom (image : Image) : Prop :=
  ∀ tags address size, imageTags image = some (tags, address, size) →
    ∀ s ∈ payload image.parsed.elf address size, peak (s.val.length / 8) ≤ Std.Usize.max

inductive TableResult where
  | absent
  | malformed (message : String)
  | found (tags : Tags) (places : List Nat)

def describe (r : core.result.Result (Option Table) String) : TableResult :=
  match r with
  | .Ok none => .absent
  | .Err msg => .malformed msg
  | .Ok (some t) => .found t.tags (values t.places)

def expectedTable (image : Image) : TableResult :=
  match imageTags image with
  | none => .absent
  | some (tags, address, size) =>
    match (payload image.parsed.elf address size).bind (fun s => readIncremental (bytes s)) with
    | none => .malformed "the packed relocations are malformed"
    | some places => .found tags places

private theorem resolve (image : Image) :
    core.option.Option.and_then
      P.Insts.CoreOpsFunctionFnOnceTupleShared0DynamicOptionTupleTagsU64U64
      image.parsed.dynamic Tags.read = ok (imageTags image) := by
  unfold imageTags
  cases image.parsed.dynamic <;> simp [core.option.Option.and_then,
    P.Insts.CoreOpsFunctionFnOnceTupleShared0DynamicOptionTupleTagsU64U64.call_once, readTags]

private theorem readPayload (input : Option (Slice Std.U8))
    (room : ∀ s ∈ input, peak (s.val.length / 8) ≤ Std.Usize.max) :
    core.option.Option.and_then P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionVecU64
      input decode.decode ⦃ r =>
        r.map values = input.bind (fun s => readIncremental (bytes s)) ⦄ := by
  cases input with
  | none => simp [core.option.Option.and_then]
  | some s =>
    apply WP.spec_mono (decodeExact s (room s rfl))
    exact fun _ h => h.1

set_option maxRecDepth 4096 in
theorem tableLookup (image : Image) (fits : FileOffsets image.parsed.elf) (room : TableRoom image) :
    decode.table image ⦃ r => describe r = expectedTable image ⦄ := by
  unfold decode.table expectedTable
  simp only [Image.Insts.CoreOpsDerefDerefParsedImage.deref, core.option.Option.as_ref, bind_ok, resolve]
  cases tagsFound : imageTags image with
  | none => simp [describe]
  | some t =>
    rcases t with ⟨tags, address, size⟩
    apply WP.spec_bind (offsetOf image.parsed.elf address fits)
    intro pos hp
    have readSpan :
        core.option.Option.and_then
          table.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionShared2SliceU8
          pos (image, size) ⦃ b => b = payload image.parsed.elf address size ⦄ := by
      unfold payload
      rw [← hp]
      cases pos with
      | none => simp [core.option.Option.and_then]
      | some off =>
        simp only [core.option.Option.and_then,
          table.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionShared2SliceU8.call_once,
          Image.Insts.CoreOpsDerefDerefParsedImage.deref, bind_ok]
        exact spanSpec _ off size
    apply WP.spec_bind readSpan
    rintro _ rfl
    apply WP.spec_bind (readPayload _ (room tags address size tagsFound))
    intro places eq
    dsimp only
    rw [← eq]
    have msg : Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from
        (toStr "the packed relocations are malformed") = ok "the packed relocations are malformed" := by
      unfold Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from
      generalize he : String.fromUTF8? _ = out
      have h : out = some "the packed relocations are malformed" := by
        rw [← he]
        decide +kernel
      rw [h]
    cases places <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, describe, msg]

#print axioms tableLookup
end Relr.Extracted
