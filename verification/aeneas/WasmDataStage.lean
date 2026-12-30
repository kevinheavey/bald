import WasmPatchFiles
import WasmStringPlaced

/-! Stage `Data` of the claim for a whole link: each piece of data that has a number is in memory at that address, with its fields filled in.
`Filling` has what comes from the earlier stages, `Files` and `Copies` what Bald's objects hold of the files, and `Found` where `join` found
the segments. See clanker-docs/wasm-link-claim.md. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning
open LinkBytes (raw)
namespace WasmDataPlaced
open WasmSegment (Entry Key Joined Given Before IsPool chunk)
variable {σ τ : Type} [bald_wasm_patch.Foreign σ] [bald_wasm_patch.Calls σ] [bald_wasm_image_data.Foreign τ] [bald_wasm_image_data.Calls τ]

/-- What the objects that `join` reads hold of the data of the files. The patcher sees the same objects, in another translation. -/
def Copies (input : bald_wasm_image_data.Input) (object : Nat → Nat) (l : Link) : Prop :=
  ∀ f s info body fixups o c, l.segment? f s = some (info, body, fixups) → input.patcher.inputs.objects.val[object f]? = some o →
    o.data.val[s]? = some c → WasmField.bytes c.bytes.val = body.toList ∧
      (core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize c.relocs = ok true ↔ fixups = [])

/-- **Where each piece of data is.** Layout has given it a number, and `join` has its segment among `own`, or the pool with its string. The
addresses are those that `join` looks up. -/
structure Found (input : bald_wasm_image_data.Input) (object : Nat → Nat) (l : Link) (im : Image) (own : List Key)
    (pools : List bald_wasm_image_data.bald_wasm_strings.strings.Pool) : Prop where
  address : ∀ f s n k, im.at (.data f s 0) = some n → k ∈ own → k.1.val = object f → k.2.val = s →
    ∀ row, bald_wasm_image_data.bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index input.patcher.data_addrs k.1 = ok row →
      ∀ a, row.val[k.2.val]? = some (some a) → a.val = n
  plain : ∀ f s n info body fixups, im.at (.data f s 0) = some n → l.segment? f s = some (info, body, fixups) → Segment.strings info = false →
    ∃ k ∈ own, k.1.val = object f ∧ k.2.val = s
  /-- A string is as far from the start of its segment as in the file, or where the pool has it. -/
  strings : ∀ f s p n info body fixups, im.at (.data f s p) = some n → l.segment? f s = some (info, body, fixups) → Segment.strings info = true →
    fixups = [] ∧ ((∃ k ∈ own, k.1.val = object f ∧ k.2.val = s ∧ p ≤ body.size ∧ ∃ m, im.at (.data f s 0) = some m ∧ n = m+p) ∨
      ∃ pool ∈ pools, ∃ base : Std.U64, ∃ q, pool.base = some base ∧ n = base.val+q ∧ Holds pool q body p (pieceSize true body p))

private theorem piece_room (strings : Bool) (b : ByteArray) (p : Nat) (le : p ≤ b.size) : p+pieceSize strings b p ≤ b.size := by
  unfold pieceSize
  split
  · omega
  · cases h : (List.range (b.size-p)).find? fun i => b.get! (p+i) == 0 with
    | none => simp; omega
    | some i =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some h)
      simp; omega

/-- **Stage `Data`.** If memory has what the output segments of `join` say, then every piece of data is as the claim asks. -/
theorem data_stage {patcher : bald_wasm_image_data.bald_wasm_patch.Patcher → bald_wasm_patch.Patcher} (linked : Linked patcher)
    {input : bald_wasm_image_data.Input} {object : Nat → Nat} {l : Link} {k : Kept} {m : WasmLink.Module} {im : Image}
    (fill : Filling l k im (WasmPatch.records (patcher input.patcher) object)) (laid : WasmPatch.Laid (patcher input.patcher) object l m im (l.Uses im)) (roomy : Roomy l im m)
    (files : WasmPatch.Files (patcher input.patcher) object l) (copies : Copies input object l)
    {own : List Key} {pools : List bald_wasm_image_data.bald_wasm_strings.strings.Pool} (found : Found input object l im own pools)
    {os : List Output} (reads_ : ∀ a, byteAt m a = memory os a) {es : List Entry} (joined : Joined es os) (order : es.Pairwise Before)
    (given : ∀ k ∈ own, ∃ e ∈ es, Given input k e) (pooled : ∀ p ∈ pools, ∃ e ∈ es, IsPool p e)
    (numbered : ∀ f s p n, im.at (.data f s p) = some n → ∃ y, l.segment? f s = some y ∧ (Segment.strings y.1 = false → p = 0)) :
    Data l im m := by
  intro f s p n at_
  obtain ⟨⟨info, body, fixups⟩, segment, zero⟩ := numbered f s p n at_
  have aligned : ∀ n, im.at (.data f s 0) = some n → n%2^info.align = 0 := fun n h => fill.numbers.aligned f s n info body fixups h segment
  cases strings : Segment.strings info with
  | false =>
    obtain rfl := zero strings
    obtain ⟨⟨oi, di⟩, mem, same, rfl⟩ := found.plain f s n info body fixups at_ segment strings
    obtain ⟨e, here, given⟩ := given _ mem
    have room := roomy.room _ _ _ _ _ _ _ at_ segment
    rw [show pieceSize (Segment.strings info) body 0 = body.size by simp [pieceSize, strings]] at room
    exact data_placed linked laid reads_ joined order here given at_ {
      segment := ⟨info, body, fixups, segment, rfl, strings, room, aligned n at_, roomy.align _ _ _ _ _ _ _ at_ segment,
        fun o c ho hc => by
          obtain ⟨a, b⟩ := copies f _ info body fixups o c segment (by rw [← same]; exact ho) hc
          exact ⟨a, b.mp⟩,
        files.segment fill at_ segment same.symm⟩
      low := roomy.low fill.numbers at_
      address := found.address f _ n _ at_ mem same rfl }
  | true =>
    have low := roomy.low fill.numbers at_
    have room := roomy.room _ _ _ _ _ _ _ at_ segment
    have align := roomy.align _ _ _ _ _ _ _ at_ segment
    obtain ⟨rfl, ⟨⟨oi, di⟩, mem, same, rfl, le, b, start, rfl⟩ | ⟨pool, mem, base, q, based, rfl, holds⟩⟩ :=
      found.strings f s p n info body fixups at_ segment strings
    · obtain ⟨e, here, given⟩ := given _ mem
      obtain ⟨row, hrow, cell⟩ := given.address
      have address : e.2.1.val = b := found.address f _ b _ start mem same rfl row hrow _ cell
      subst address
      exact alone_placed reads_ joined order here given (fun o c ho hc => by
        obtain ⟨a, b⟩ := copies f _ info body [] o c segment (by rw [← same]; exact ho) hc
        exact ⟨a, b.mpr rfl⟩) (piece_room _ _ _ le) ⟨segment, low, room, fun z => by subst z; exact aligned _ start, align⟩
    · obtain ⟨e, here, given⟩ := pooled _ mem
      exact pooled_placed reads_ joined order here given based ⟨segment, low, room, fun z => by subst z; exact aligned _ at_, align⟩ (by rw [strings]; exact holds)

#print axioms data_stage
end WasmDataPlaced
