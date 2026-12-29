import WasmDataPlaced
import WasmLinkStrings

/-! Stage `Data` for segments of strings. Bald leaves such a segment whole, or puts its strings into a pool with others of its name. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Link Image byteAt pieceSize)
open LinkBytes (raw)
namespace WasmDataPlaced
open WasmSegment (Entry Joined Given Before IsPool chunk)
variable {σ τ υ : Type} [bald_wasm_patch.Foreign σ] [bald_wasm_patch.Calls σ] [bald_wasm_image_data.Foreign τ] [bald_wasm_image_data.Calls τ]
  [bald_wasm_segments.Foreign υ] [bald_wasm_segments.Calls υ]

/-- Part of an entry, from `q` on, that holds the string at `p` of segment `s`. -/
structure Within (e : Entry) (q : Nat) (body : ByteArray) (p size : Nat) : Prop where
  fits : q+size ≤ e.chunk.2.length
  same : ∀ i, i < size → body.toList[p+i]? = (e.chunk.2[q+i]?).map raw

/-- What the earlier steps say of the string at `p` in data segment `s` of file `f`, which gets address `n`. -/
structure KnownString (l : Link) (m : WasmLink.Module) (f s p n : Nat) (info : WasmLink.Segment) (body : ByteArray) : Prop where
  segment : l.segment? f s = some (info, body, [])
  low : 0 < n ∨ WasmLink.Meaning.isMovable m = true
  room : n+pieceSize (WasmLink.Meaning.Segment.strings info) body p ≤ WasmLink.Meaning.memorySize m
  aligned : p = 0 → n%2^info.align = 0
  align : WasmLink.Meaning.isMovable m = true → info.align ≤ WasmLink.Meaning.memoryAlign m

/-- **A string.** If memory has what the output segments say, then the string is at its address. -/
theorem string_placed {l : Link} {m : WasmLink.Module} {im : Image} {os : List Output} (reads_ : ∀ a, byteAt m a = memory os a)
    {es : List Entry} (joined : Joined es os) (order : es.Pairwise Before) {e : Entry} (mem : e ∈ es)
    {f s p q : Nat} {info : WasmLink.Segment} {body : ByteArray} (known : KnownString l m f s p (e.chunk.1+q) info body)
    (here : Within e q body p (pieceSize (WasmLink.Meaning.Segment.strings info) body p)) : l.Placed m im (e.chunk.1+q) (.data f s p) := by
  refine WasmLink.Meaning.string_placed known.segment known.low known.room known.aligned known.align fun i lt => ?_
  have inside : q+i < e.chunk.2.length := by have := here.fits; omega
  have at_ := joined.at_ order mem inside
  rw [here.same i lt, reads_, List.getElem?_eq_getElem inside]
  unfold memory
  rw [Nat.add_assoc, at_]
  rfl

/-! ### Pools -/

/-- Bytes of a pool, from `q` on, are the string at `p` of a segment. -/
def Holds (pool : bald_wasm_image_data.bald_wasm_strings.strings.Pool) (q : Nat) (body : ByteArray) (p size : Nat) : Prop :=
  q+size ≤ pool.bytes.val.length ∧ ∀ i, i < size → body.toList[p+i]? = (pool.bytes.val[q+i]?).map raw

/-- **The rows that `bald_wasm_strings::merge` returns give this** (`merge_ok` in MergeStringAll.lean). The segment is these strings with a zero after
each, and the pool has string `j` at `q`. -/
theorem holds_row {pool : bald_wasm_image_data.bald_wasm_strings.strings.Pool} {body : ByteArray} {ts : List (List Std.U8)}
    (split : body.toList = WasmLink.Meaning.joined (ts.map (·.map raw))) (clean : ∀ t ∈ ts, 0#u8 ∉ t) {j q : Nat} {t : List Std.U8} (at_ : ts[j]? = some t)
    (row : (pool.bytes.val.drop q).take (t.length+1) = t ++ [0#u8]) :
    let p := (WasmLink.Meaning.joined ((ts.map (·.map raw)).take j)).length
    Holds pool q body p (pieceSize true body p) := by
  have clean' : ∀ u ∈ ts.map (·.map raw), 0 ∉ u := by
    intro u mem zero
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp mem
    obtain ⟨b, bm, is⟩ := List.mem_map.mp zero
    have : b = 0#u8 := UScalar.eq_of_val_eq (by have := congrArg UInt8.toNat is; simpa [raw] using this)
    exact clean t tm (this ▸ bm)
  obtain ⟨size, -, text⟩ := WasmLink.Meaning.piece_ok split clean' (j := j) (t := t.map raw) (by simp [at_])
  dsimp only
  rw [size]
  rw [List.length_map] at size text ⊢
  have long := congrArg List.length row
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at long
  refine ⟨by omega, fun i lt => ?_⟩
  have a := congrArg (·[i]?) text
  have b := congrArg (fun l => (l[i]?).map raw) row
  simp only [List.getElem?_take_of_lt lt, List.getElem?_drop] at a b
  rw [a, b, ← List.getElem?_map, List.map_append, List.map_singleton]
  rfl

/-- **A string in a pool** is at the address of the pool, and then of the string in it. -/
theorem pooled_placed {l : Link} {m : WasmLink.Module} {im : Image} {os : List Output} (reads_ : ∀ a, byteAt m a = memory os a)
    {es : List Entry} (joined : Joined es os) (order : es.Pairwise Before) {pool : bald_wasm_image_data.bald_wasm_strings.strings.Pool} {e : Entry} (mem : e ∈ es)
    (given : IsPool pool e) {base : Std.U64} (based : pool.base = some base) {f s p q : Nat} {info : WasmLink.Segment} {body : ByteArray}
    (known : KnownString l m f s p (base.val+q) info body)
    (here : Holds pool q body p (pieceSize (WasmLink.Meaning.Segment.strings info) body p)) : l.Placed m im (base.val+q) (.data f s p) := by
  obtain ⟨at_, v, view, is⟩ := given
  cases based.symm.trans at_
  have bytes : v.val = pool.bytes.val := by
    rw [← WasmRun.same view]; simp [alloc.vec.Vec.deref]
  refine string_placed reads_ joined order mem known ⟨?_, ?_⟩ <;> simp only [Entry.chunk, WasmSegment.text, is, bytes]
  · exact here.1
  · exact here.2

/-! ### Segments that no pool has -/

/-- **A string in a segment of its own** is as far from the start of the segment as in the input. -/
theorem alone_placed {l : Link} {m : WasmLink.Module} {im : Image} {os : List Output} (reads_ : ∀ a, byteAt m a = memory os a)
    {es : List Entry} (joined : Joined es os) (order : es.Pairwise Before) {input : bald_wasm_image_data.Input} {oi di : Std.Usize} {e : Entry}
    (mem : e ∈ es) (given : Given input (oi, di) e) {f s p : Nat} {info : WasmLink.Segment} {body : ByteArray}
    (copy : ∀ o c, input.patcher.inputs.objects.val[oi.val]? = some o → o.data.val[di.val]? = some c → WasmField.bytes c.bytes.val = body.toList ∧
      core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize c.relocs = ok true)
    (inside : p+pieceSize (WasmLink.Meaning.Segment.strings info) body p ≤ body.size)
    (known : KnownString l m f s p (e.2.1.val+p) info body) : l.Placed m im (e.2.1.val+p) (.data f s p) := by
  obtain ⟨o, c, ho, hc, -, bytes⟩ := given.bytes
  obtain ⟨same, plain⟩ := copy o c ho hc
  have is : e.2.2.1 = .Borrowed c.bytes := by
    rcases bytes with ⟨is, -⟩ | ⟨other, -⟩
    · exact is
    · have := WasmRun.same (plain.symm.trans other); cases this
  have length : c.bytes.val.length = body.size := by
    have := congrArg List.length same
    rw [WasmLink.Meaning.toList_data] at this
    simpa [WasmField.bytes] using this
  refine string_placed reads_ joined order mem known ⟨?_, fun i lt => ?_⟩ <;> simp only [Entry.chunk, WasmSegment.text, is]
  · rw [length]; exact inside
  · rw [← same]
    simp only [WasmField.bytes, List.getElem?_map]
    cases c.bytes.val[p+i]? with
    | none => rfl
    | some b => exact congrArg some (LinkBytes.raw_ofNat _ _ rfl).symm

#print axioms holds_row
#print axioms pooled_placed
#print axioms alone_placed

end WasmDataPlaced
