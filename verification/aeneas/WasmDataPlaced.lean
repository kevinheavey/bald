import WasmPatchContents
import WasmSegmentGather
import WasmSegmentMove
import WasmLinkMemory

/-! Stage `Data` of the claim: the bytes of each kept segment are at its address when the module starts. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Link Image byteAt writes actives origin?)
open CoreLink (Codec)
open LinkBytes (raw)
namespace WasmDataPlaced
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open WasmSegment (Chunk reads Entry Joined Given Before Sized chunk)
variable {σ τ υ : Type} [bald_wasm_patch.Foreign σ] [bald_wasm_patch.Calls σ] [bald_wasm_image_data.Foreign τ] [bald_wasm_image_data.Calls τ]
  [bald_wasm_segments.Foreign υ] [bald_wasm_segments.Calls υ]

abbrev Output := bald_wasm_image_data.bald_wasm_segments.segments.Output

/-- The bytes that output segments fill memory with, stored or not. -/
def memory (os : List Output) (a : Nat) : UInt8 := raw (reads (os.map chunk) a)

theorem raw_zero : raw 0#u8 = 0 := rfl

theorem list_bytes (l : List Std.U8) : (LinkBytes.bytes l).toList = l.map raw := by
  rw [WasmLink.Meaning.toList_data]; simp [LinkBytes.bytes]

theorem byte_at (l : List Std.U8) (i : Nat) : ((LinkBytes.bytes l).data[i]?).getD 0 = raw (l[i]?.getD 0#u8) := by
  have : (LinkBytes.bytes l).data = (l.map raw).toArray := by simp [LinkBytes.bytes]
  rw [this, List.getElem?_toArray, List.getElem?_map]
  cases l[i]? <;> rfl

/-- What a write of a chunk leaves. -/
theorem write_chunk {cs : List Chunk} (order : cs.Pairwise fun a b => a.stop ≤ b.1) {c : Chunk} (mem : c ∈ cs) {a : Nat} {v : UInt8}
    (h : (⟨c.1, c.2.length, LinkBytes.bytes c.2⟩ : WasmLink.Meaning.Write).byte? a = some v) : v = raw (reads cs a) := by
  unfold WasmLink.Meaning.Write.byte? at h
  split at h
  · next inside =>
    have le : c.1 ≤ a := inside.1
    have lt : a-c.1 < c.2.length := inside.2
    have := WasmSegment.reads_at order mem lt
    rw [show c.1+(a-c.1) = a by omega] at this
    rw [← Option.some.inj h, byte_at, this, List.getElem?_eq_getElem lt]; rfl
  · cases h

/-- A byte that is not zero is in a stored segment. -/
theorem stored_chunk {os : List Output} {a : Nat} (ne : memory os a ≠ 0) :
    ∃ o ∈ os, o.runtime.index.isSome = true ∧ (chunk o).1 ≤ a ∧ a < (chunk o).stop := by
  unfold memory reads at ne
  cases found : (os.map chunk).findSome? (·.byte? a) with
  | none => rw [found] at ne; exact absurd raw_zero ne
  | some v =>
    rw [found] at ne
    obtain ⟨c, mem, is⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨o, here, rfl⟩ := List.mem_map.mp mem
    clear mem
    unfold Chunk.byte? at is
    split at is
    rotate_left
    · cases is
    next le =>
    obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp is
    refine ⟨o, here, ?_, le, by unfold Chunk.stop; omega⟩
    cases index : o.runtime.index with
    | some => rfl
    | none =>
      have : v = 0#u8 := by rw [← at_]; simp [chunk, index]
      exact absurd (by rw [this]; exact raw_zero) ne

/-- What an active segment writes. -/
theorem mem_actives {m : WasmLink.Module} {w : WasmLink.Meaning.Write} : w ∈ actives m ↔
    ∃ d ∈ m.data.toList, ∃ e a, d.placement = .active 0 e ∧ origin? m e = some a ∧ w = ⟨a, d.bytes.size, d.bytes⟩ := by
  unfold actives
  simp only [List.mem_filterMap, List.mem_reverse]
  constructor
  · rintro ⟨d, mem, is⟩
    refine ⟨d, mem, ?_⟩
    split at is
    · next e p =>
      obtain ⟨a, at_, rfl⟩ := Option.map_eq_some_iff.mp is
      exact ⟨e, a, p, at_, rfl⟩
    · cases is
  · rintro ⟨d, mem, e, a, p, at_, rfl⟩
    exact ⟨d, mem, by simp [p, at_]⟩

/-! ### Reading the section -/

/-- A segment of the section. -/
def data (wide : Bool) (p : WasmData.Piece) : WasmLink.Data :=
  ⟨match p.1 with | none => .passive | some a => .active 0 (WasmLink.Tables.expression [WasmData.constant wide a.val]), LinkBytes.bytes p.2.val⟩

theorem constant_ok (wide : Bool) (a : Nat) : WasmLink.Tables.constants.ok [WasmData.constant wide a] = true := by
  have low := @Int.le_bmod a (2^64) (by decide)
  have high := @Int.bmod_lt a (2^64) (by decide)
  have low' := @Int.le_bmod a (2^32) (by decide)
  have high' := @Int.bmod_lt a (2^32) (by decide)
  have narrow : ∀ v : Int, -2^31 ≤ v → v < 2^31 → WasmLink.Tables.constants.ok [.i32 v] = true := fun v lo hi => by
    simp [WasmLink.Tables.constants, WasmLink.Tables.constant, Codec.choice, WasmLink.Tables.constantArm, WasmLink.Tables.Constant.tag, Codec.byte]
    show (Codec.signed 32).ok v = true
    simp only [Codec.signed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lo, hi⟩
  have broad : ∀ v : Int, -2^63 ≤ v → v < 2^63 → WasmLink.Tables.constants.ok [.i64 v] = true := fun v lo hi => by
    simp [WasmLink.Tables.constants, WasmLink.Tables.constant, Codec.choice, WasmLink.Tables.constantArm, WasmLink.Tables.Constant.tag, Codec.byte]
    show (Codec.signed 64).ok v = true
    simp only [Codec.signed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lo, hi⟩
  cases wide
  · exact narrow _ (by omega) (by omega)
  · exact broad _ (by omega) (by omega)

theorem data_put {wide : Bool} {p : WasmData.Piece} (fits : WasmData.Fits wide p) :
    WasmData.piece wide p = WasmLink.Tables.dataEntry.put (data wide p) ∧ WasmLink.Tables.dataEntry.ok (data wide p) = true := by
  obtain ⟨address, body⟩ := p
  have small : body.val.length < 2^32 := fits.1
  cases address with
  | none =>
    constructor
    · show Codec.u32.put 1 ++ Codec.u32.put body.val.length ++ _ = Codec.u32.put 1 ++ (ByteArray.empty ++ (Codec.u32.put (LinkBytes.bytes _).size ++ _))
      rw [LinkBytes.bytes_size, ByteArray.empty_append, ByteArray.append_assoc]
      rfl
    · show (Codec.u32.ok 1 && (true && decide ((LinkBytes.bytes body.val).size < 2^32))) = true
      rw [LinkBytes.bytes_size, decide_eq_true small]; rfl
  | some a =>
    have := WasmLink.Tables.expression_ok _ (constant_ok wide a.val)
    constructor
    · show Codec.u32.put 0 ++ _ ++ Codec.u32.put body.val.length ++ _ = Codec.u32.put 0 ++ (_ ++ (Codec.u32.put (LinkBytes.bytes _).size ++ _))
      rw [LinkBytes.bytes_size]
      simp only [ByteArray.append_assoc]
      rfl
    · show (Codec.u32.ok 0 && (WasmLink.Tables.expr.ok _ && decide ((LinkBytes.bytes body.val).size < 2^32))) = true
      rw [LinkBytes.bytes_size, decide_eq_true small, this]; rfl

/-- **`emit_data`'s section reads as its segments.** -/
theorem pieces_read {wide : Bool} {ps : List WasmData.Piece} (fits : ∀ p ∈ ps, WasmData.Fits wide p) (few : ps.length < 2^32) :
    WasmLink.Tables.dataSection.get (Codec.u32.put ps.length ++ CoreLink.putAll (WasmData.piece wide) ps) = .ok (ps.map (data wide)).toArray := by
  have all : CoreLink.putAll (WasmData.piece wide) ps = CoreLink.putAll WasmLink.Tables.dataEntry.put (ps.map (data wide)) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [CoreLink.putAll_cons, List.map_cons, CoreLink.putAll_cons, (data_put (fits p (by simp))).1,
        ih (fun q h => fits q (by simp [h])) (by simp at few; omega)]
  rw [all, show ps.length = (ps.map (data wide)).length by simp]
  exact WasmLink.Meaning.data_section (by simpa using few) (by
    intro d mem
    obtain ⟨p, here, rfl⟩ := List.mem_map.mp mem
    exact (data_put (fits p here)).2)

/-- What the start function clears. `Startup` owes that it stays off the data that is not zero. -/
def Clears (m : WasmLink.Module) (os : List Output) : Prop :=
  ∀ e, WasmLink.Meaning.startEffects? m = some e → ∀ z ∈ e.zeros, ∀ a, z.1 ≤ a → a < z.1+z.2 → reads (os.map chunk) a = 0#u8

theorem memory_ok {m : WasmLink.Module} {os : List Output} (alone : WasmLink.Meaning.sharedMemory m = false) (clears : Clears m os)
    (stored : ∀ a, memory os a ≠ 0 → ∃ w ∈ actives m, (w.byte? a).isSome = true)
    (right : ∀ w ∈ actives m, ∀ a v, w.byte? a = some v → v = memory os a) (a : Nat) : byteAt m a = memory os a := by
  refine WasmLink.Meaning.byteAt_eq (fun w mem => ?_) (fun a ne => ?_) a
  · unfold writes at mem
    rw [alone] at mem
    rcases List.mem_append.mp mem with mem | mem
    · cases e_ : WasmLink.Meaning.startEffects? m with
      | none => simp [e_] at mem
      | some e =>
        simp [e_] at mem
        obtain ⟨start, size, z, rfl⟩ := mem
        intro a v h
        unfold WasmLink.Meaning.Write.byte? at h
        split at h
        rotate_left
        · cases h
        next inside =>
        have one : start ≤ a := inside.1
        have two : a-start < size := inside.2
        have := clears e e_ _ z a one (by show a < start+size; omega)
        rw [← Option.some.inj h]
        unfold memory
        rw [this]
        simp [raw_zero]
    · exact right w mem
  · obtain ⟨w, mem, is⟩ := stored a ne
    exact ⟨w, by unfold writes; exact List.mem_append_right _ mem, is⟩

/-- **What the segments of a module with fixed addresses write:** each stored output segment. -/
theorem static_actives {m : WasmLink.Module} {os : List Output} {wide : Bool} {ps : List WasmData.Piece} (fits : ∀ p ∈ ps, WasmData.Fits wide p)
    (section_ : m.data = (ps.map (data wide)).toArray)
    (same : (ps.filterMap fun p => p.1.map fun a => (a.val, p.2.val)) = (os.filter (·.runtime.index.isSome)).map chunk) (w : WasmLink.Meaning.Write) :
    w ∈ actives m ↔ ∃ c ∈ (os.filter (·.runtime.index.isSome)).map chunk, w = ⟨c.1, c.2.length, LinkBytes.bytes c.2⟩ := by
  rw [mem_actives, section_, ← same]
  simp only [List.mem_filterMap, List.mem_map]
  have origin : ∀ p ∈ ps, ∀ a, p.1 = some a → origin? m (WasmLink.Tables.expression [WasmData.constant wide a.val]) = some a.val := by
    intro p mem a e
    refine WasmLink.Meaning.origin_constant ?_
    unfold WasmData.constant
    cases wide with
    | true => exact WasmLink.Meaning.constant_wide (by scalar_tac)
    | false => exact WasmLink.Meaning.constant_narrow ((fits p mem).2 rfl a e)
  constructor
  · rintro ⟨d, ⟨p, mem, rfl⟩, e, a, active, at_, rfl⟩
    cases h : p.1 with
    | none => simp [data, h] at active
    | some b =>
      simp [data, h] at active
      subst active
      rw [origin p mem b h] at at_
      cases at_
      exact ⟨_, ⟨p, mem, by rw [h]; rfl⟩, by simp [data]⟩
  · rintro ⟨c, ⟨p, mem, h⟩, rfl⟩
    obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, ⟨p, mem, rfl⟩, _, b.val, by simp [data, e], origin p mem b e, by simp [data]⟩

/-- **Memory of a module with fixed addresses.** Each stored output segment is an active segment. -/
theorem static_memory {m : WasmLink.Module} {os : List Output} (alone : WasmLink.Meaning.sharedMemory m = false) (clears : Clears m os)
    (order : (os.map chunk).Pairwise fun a b => a.stop ≤ b.1) {wide : Bool} {ps : List WasmData.Piece} (fits : ∀ p ∈ ps, WasmData.Fits wide p)
    (section_ : m.data = (ps.map (data wide)).toArray)
    (same : (ps.filterMap fun p => p.1.map fun a => (a.val, p.2.val)) = (os.filter (·.runtime.index.isSome)).map chunk) (a : Nat) :
    byteAt m a = memory os a := by
  have active := static_actives fits section_ same
  refine memory_ok alone clears (fun a ne => ?_) (fun w mem a v h => ?_) a
  · obtain ⟨o, mem, index, le, lt⟩ := stored_chunk ne
    refine ⟨_, (active _).mpr ⟨chunk o, List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, index⟩), rfl⟩, ?_⟩
    unfold WasmLink.Meaning.Write.byte?
    unfold Chunk.stop at lt
    rw [ite_eq_left ⟨le, by show a-(chunk o).1 < (chunk o).2.length; omega⟩]
    rfl
  · obtain ⟨c, from_, rfl⟩ := (active w).mp mem
    obtain ⟨o, here, rfl⟩ := List.mem_map.mp from_
    exact write_chunk order (List.mem_map_of_mem (List.mem_filter.mp here).1) h

/-- Segments that are not stored are zeros, so leaving them out changes nothing. -/
theorem stored_reads {os : List Output} (order : (os.map chunk).Pairwise fun a b => a.stop ≤ b.1) (a : Nat) :
    reads ((os.filter (·.runtime.index.isSome)).map chunk) a = reads (os.map chunk) a := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have ih := ih order
    cases index : o.runtime.index with
    | some k =>
      rw [List.filter_cons, ite_eq_left (by rw [index]; rfl), List.map_cons, List.map_cons]
      unfold reads at ih ⊢
      rw [List.findSome?_cons, List.findSome?_cons]
      split
      · rfl
      · exact ih
    | none =>
      rw [List.filter_cons, ite_eq_right (by rw [index]; decide), ih, List.map_cons]
      unfold reads
      rw [List.findSome?_cons]
      split
      · next v h =>
        have zero : v = 0#u8 := by
          unfold Chunk.byte? at h
          split at h
          · obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp h
            rw [← at_]; simp [chunk, index]
          · cases h
        have lt : a < (chunk o).stop := by
          refine Decidable.byContradiction fun ge => ?_
          rw [WasmSegment.Chunk.byte_none (.inr (by omega))] at h
          cases h
        rw [zero, List.findSome?_eq_none_iff.mpr fun c mem => WasmSegment.Chunk.byte_none (.inl (Nat.lt_of_lt_of_le lt (first c mem)))]
        rfl
      · rfl

/-! ### Movable modules -/

/-- The segment that has all data of a movable module. -/
def based (base : Nat) (b : List Std.U8) : WasmLink.Data := ⟨.active 0 (WasmLink.Tables.expression [.global base]), LinkBytes.bytes b⟩

def passive (b : List Std.U8) : WasmLink.Data := ⟨.passive, LinkBytes.bytes b⟩

theorem size_le {α : Type} {put : α → ByteArray} {xs : List α} {x : α} (mem : x ∈ xs) : (put x).size ≤ (CoreLink.putAll put xs).size := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [CoreLink.putAll_cons, ByteArray.size_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih mem; omega

theorem putAll_append {α : Type} {put : α → ByteArray} (xs ys : List α) :
    CoreLink.putAll put (xs ++ ys) = CoreLink.putAll put xs ++ CoreLink.putAll put ys := by
  induction xs with
  | nil => simp [CoreLink.putAll]
  | cons x xs ih => rw [List.cons_append, CoreLink.putAll_cons, CoreLink.putAll_cons, ih, ByteArray.append_assoc]

theorem putAll_map {α β : Type} {f : α → β} {put : β → ByteArray} (xs : List α) : CoreLink.putAll put (xs.map f) = CoreLink.putAll (put ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, CoreLink.putAll_cons, CoreLink.putAll_cons, ih]; rfl

theorem putAll_congr {α : Type} {f g : α → ByteArray} {xs : List α} (same : ∀ x ∈ xs, f x = g x) : CoreLink.putAll f xs = CoreLink.putAll g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [CoreLink.putAll_cons, CoreLink.putAll_cons, same x (by simp), ih fun y h => same y (by simp [h])]

/-- **`emit_movable`'s section reads as its segments.** -/
theorem moved_read {count base : Nat} {ps : List (Slice Std.U8)} {all : Option (List Std.U8)} {own : List bald_wasm_segments.segments.Output}
    (counted : count = ps.length+all.toList.length+own.length) (small : (WasmData.moved count base ps all own).size < 2^32) (low : base < 2^32) :
    WasmLink.Tables.dataSection.get (WasmData.moved count base ps all own) =
      .ok (ps.map (fun p => passive p.val) ++ all.toList.map (based base) ++ own.map fun o => passive (WasmData.text o.bytes)).toArray := by
  have blob_size : ∀ b : List Std.U8, b.length ≤ (Codec.blob.put (LinkBytes.bytes b)).size := fun b => by
    show _ ≤ (Codec.u32.put _ ++ _).size
    rw [ByteArray.size_append, LinkBytes.bytes_size]; omega
  have one : Codec.u32.put 1 = CoreLink.single (raw 1#u8) := by
    show CoreLink.putUnsigned 1 = _
    rw [CoreLink.putUnsigned]; rfl
  have rest : ∀ b : List Std.U8, b.length < 2^32 → WasmLink.Tables.dataEntry.put (passive b) = CoreLink.single (raw 1#u8) ++ Codec.blob.put (LinkBytes.bytes b) ∧
      WasmLink.Tables.dataEntry.ok (passive b) = true := fun b small => by
    constructor
    · show Codec.u32.put 1 ++ (ByteArray.empty ++ _) = _
      rw [ByteArray.empty_append, one]; rfl
    · show (Codec.u32.ok 1 && (true && decide ((LinkBytes.bytes b).size < 2^32))) = true
      rw [LinkBytes.bytes_size, decide_eq_true small]; rfl
  have whole : ∀ b : List Std.U8, b.length < 2^32 → WasmLink.Tables.dataEntry.put (based base b) = WasmData.whole base b ∧
      WasmLink.Tables.dataEntry.ok (based base b) = true := fun b small => by
    have expr : WasmLink.Tables.constants.ok [.global base] = true := by
      simp [WasmLink.Tables.constants, WasmLink.Tables.constant, Codec.choice, WasmLink.Tables.constantArm, WasmLink.Tables.Constant.tag, Codec.byte]
      show Codec.u32.ok base = true
      simpa [Codec.u32, Codec.unsigned] using low
    constructor
    · show Codec.u32.put 0 ++ (WasmLink.Tables.expression [.global base] ++ _) = _
      have zero : Codec.u32.put 0 = CoreLink.single (raw 0#u8) := by
        show CoreLink.putUnsigned 0 = _
        rw [CoreLink.putUnsigned]; rfl
      have code : WasmLink.Tables.expression [.global base] = CoreLink.single (raw 35#u8) ++ (Codec.u32.put base ++ CoreLink.single (raw 11#u8)) := by
        simp [WasmLink.Tables.expression, WasmLink.Tables.constants, ByteArray.append_assoc]; rfl
      have two : LinkBytes.bytes [0#u8, 35#u8] = CoreLink.single (raw 0#u8) ++ CoreLink.single (raw 35#u8) := rfl
      rw [zero, code, WasmData.whole, two]
      simp only [ByteArray.append_assoc]
      rfl
    · show (Codec.u32.ok 0 && (WasmLink.Tables.expr.ok _ && decide ((LinkBytes.bytes b).size < 2^32))) = true
      rw [LinkBytes.bytes_size, decide_eq_true small, WasmLink.Tables.expression_ok _ expr]; rfl
  unfold WasmData.moved at small ⊢
  simp only [ByteArray.size_append] at small
  have few : ∀ p ∈ ps, p.val.length < 2^32 := fun p mem => by
    have := size_le (put := WasmData.piece false) (List.mem_map_of_mem (f := (none, ·)) mem)
    rw [WasmData.piece_size] at this
    have : p.val.length ≤ _ := Nat.le_trans (Nat.le_add_left _ _) this
    omega
  have few' : ∀ o ∈ own, (WasmData.text o.bytes).length < 2^32 := fun o mem => by
    have := size_le (put := WasmData.template) mem
    change (CoreLink.single (raw 1#u8) ++ Codec.blob.put (LinkBytes.bytes (WasmData.text o.bytes))).size ≤ _ at this
    rw [ByteArray.size_append] at this
    have := blob_size (WasmData.text o.bytes)
    omega
  have few'' : ∀ b ∈ all.toList, b.length < 2^32 := fun b mem => by
    cases all with
    | none => cases mem
    | some b' =>
      cases List.mem_singleton.mp mem
      have := blob_size b
      simp only [Option.map, Option.getD, WasmData.whole, ByteArray.size_append] at small
      omega
  have some_ : ∀ b : List Std.U8, 1 ≤ (CoreLink.single (raw 1#u8) ++ Codec.blob.put (LinkBytes.bytes b)).size := fun b => by
    rw [ByteArray.size_append, CoreLink.size_single]; omega
  have counts : count < 2^32 := by
    have a := WasmLink.Tables.size_putAll (WasmData.piece false) (ps.map (none, ·)) fun p mem => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
      rw [WasmData.passive_piece]; exact some_ _
    have b := WasmLink.Tables.size_putAll WasmData.template own fun o _ => some_ _
    rw [List.length_map] at a
    cases all with
    | none => simp at counted; omega
    | some w =>
      have := blob_size w
      simp only [Option.map, Option.getD, WasmData.whole, ByteArray.size_append, CoreLink.size_single] at small
      simp at counted; omega
  let items := ps.map (fun p => passive p.val) ++ all.toList.map (based base) ++ own.map fun o => passive (WasmData.text o.bytes)
  have length : count = items.length := by simp [items, counted, Nat.add_assoc]
  have written : CoreLink.putAll (WasmData.piece false) (ps.map (none, ·)) ++ (((all.map (WasmData.whole base)).getD .empty) ++ CoreLink.putAll WasmData.template own) =
      CoreLink.putAll WasmLink.Tables.dataEntry.put items := by
    simp only [items, putAll_append]
    rw [ByteArray.append_assoc]
    congr 1
    · rw [putAll_map (f := fun p : Slice Std.U8 => passive p.val), putAll_map]
      exact putAll_congr fun p mem => by
        exact (WasmData.passive_piece false p).trans (rest _ (few p mem)).1.symm
    · congr 1
      · cases all with
        | none => rfl
        | some w =>
          show _ = CoreLink.putAll _ [based base w]
          rw [CoreLink.putAll_cons, (whole w (few'' w (by simp))).1]
          simp [CoreLink.putAll]
      · rw [putAll_map]
        exact putAll_congr fun o mem => (rest _ (few' o mem)).1.symm
  rw [written, length]
  refine WasmLink.Meaning.data_section (by rw [← length]; exact counts) fun d mem => ?_
  simp only [items, List.mem_append, List.mem_map] at mem
  rcases mem with (⟨p, mem, rfl⟩ | ⟨w, mem, rfl⟩) | ⟨o, mem, rfl⟩
  · exact (rest _ (few p mem)).2
  · exact (whole w (few'' w mem)).2
  · exact (rest _ (few' o mem)).2

/-- **Memory of a movable module,** counted from the base that a loader gives it. -/
theorem movable_memory {m : WasmLink.Module} {os : List Output} (alone : WasmLink.Meaning.sharedMemory m = false) (clears : Clears m os)
    {base : Nat} (low : base < 2^32) {kind} (global : WasmLink.Meaning.importedGlobal? m base = some ⟨kind, 0⟩)
    {before after : List (List Std.U8)} {all : Option (List Std.U8)}
    (section_ : m.data = (before.map passive ++ all.toList.map (based base) ++ after.map passive).toArray)
    (empty : all = none → os.filter (·.runtime.index.isSome) = [])
    (full : ∀ b, all = some b → (∀ o ∈ os.filter (·.runtime.index.isSome), (chunk o).stop ≤ b.length) ∧
      ∀ a, (lt : a < b.length) → b[a] = reads (os.map chunk) a) (a : Nat) :
    byteAt m a = memory os a := by
  have active : ∀ w, w ∈ actives m ↔ ∃ b, all = some b ∧ w = ⟨0, b.length, LinkBytes.bytes b⟩ := by
    intro w
    rw [mem_actives, section_]
    have origin := WasmLink.Meaning.origin_base low global
    constructor
    · rintro ⟨d, mem, e, a, active, at_, rfl⟩
      simp only [List.mem_append, List.mem_map, Option.mem_toList] at mem
      rcases mem with (⟨_, _, rfl⟩ | ⟨b, h, rfl⟩) | ⟨_, _, rfl⟩
      · cases active
      · cases active
        rw [origin] at at_
        cases at_
        exact ⟨b, h, by simp [based]⟩
      · cases active
    · rintro ⟨b, rfl, rfl⟩
      exact ⟨based base b, by simp, _, 0, rfl, origin, by simp [based]⟩
  refine memory_ok alone clears (fun a ne => ?_) (fun w mem a v h => ?_) a
  · obtain ⟨o, mem, index, le, lt⟩ := stored_chunk ne
    have here : o ∈ os.filter (·.runtime.index.isSome) := List.mem_filter.mpr ⟨mem, index⟩
    cases h : all with
    | none => rw [empty h] at here; cases here
    | some b =>
      have := (full b h).1 o here
      refine ⟨_, (active _).mpr ⟨b, h, rfl⟩, ?_⟩
      unfold WasmLink.Meaning.Write.byte?
      rw [ite_eq_left ⟨Nat.zero_le _, by show a-0 < b.length; omega⟩]
      rfl
  · obtain ⟨b, h', rfl⟩ := (active w).mp mem
    unfold WasmLink.Meaning.Write.byte? at h
    split at h
    · next inside =>
      have lt : a < b.length := by have := inside.2; simpa using this
      rw [← Option.some.inj h, byte_at]
      unfold memory
      rw [← (full b h').2 a lt]
      simp [lt]
    · cases h

/-! ### Each segment -/

/-- The patcher that `join` calls is the one of `bald-wasm-patch`. Each translation has its own copy of these types. -/
def Linked (patcher : bald_wasm_image_data.bald_wasm_patch.Patcher → bald_wasm_patch.Patcher) : Prop :=
  ∀ p oi di places before v after, bald_wasm_image_data.bald_wasm_patch.Patcher.patch_data p oi di places before = ok (.Ok v, after) →
    ∃ places' before' after', bald_wasm_patch.Patcher.patch_data (patcher p) oi di places' before' = ok (.Ok v, after')

/-- What the earlier steps say of data segment `s` of file `f`, at address `n`: which segment of Bald's it is, and that layout gave it
room, away from the null address. -/
structure Known (input : bald_wasm_image_data.Input) (patcher : bald_wasm_patch.Patcher) (object : Nat → Nat) (l : Link) (m : WasmLink.Module)
    (im : Image) (used : Nat → WasmLink.Fixup → Prop) (f s n : Nat) (oi di : Std.Usize) : Prop where
  segment : ∃ info body fixups, l.segment? f s = some (info, body, fixups) ∧ di.val = s ∧
    WasmLink.Meaning.Segment.strings info = false ∧ n+body.size ≤ WasmLink.Meaning.memorySize m ∧ n%2^info.align = 0 ∧
    (WasmLink.Meaning.isMovable m = true → info.align ≤ WasmLink.Meaning.memoryAlign m) ∧
    -- Bald's copy, in both translations.
    (∀ o c, input.patcher.inputs.objects.val[oi.val]? = some o → o.data.val[di.val]? = some c → WasmField.bytes c.bytes.val = body.toList ∧
      (core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize c.relocs = ok true → fixups = [])) ∧
    ∃ o c, patcher.inputs.objects.val[oi.val]? = some o ∧ o.data.val[di.val]? = some c ∧ WasmField.bytes c.bytes.val = body.toList ∧
      WasmPatch.Read patcher object l im used f oi c (some n) fixups
  low : 0 < n ∨ WasmLink.Meaning.isMovable m = true
  address : ∀ row, bald_wasm_image_data.bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index input.patcher.data_addrs oi = ok row →
    ∀ a, row.val[di.val]? = some (some a) → a.val = n

/-- **Data.** If memory has what the output segments say, then each kept segment has its address and the bytes that the claim asks for. -/
theorem data_placed {patcher : bald_wasm_image_data.bald_wasm_patch.Patcher → bald_wasm_patch.Patcher} (linked : Linked patcher)
    {input : bald_wasm_image_data.Input} {object : Nat → Nat} {l : Link} {m : WasmLink.Module} {im : Image} {used : Nat → WasmLink.Fixup → Prop}
    (laid : WasmPatch.Laid (patcher input.patcher) object l m im used) {os : List Output} (reads_ : ∀ a, byteAt m a = memory os a)
    {es : List Entry} (joined : Joined es os) (order : es.Pairwise Before) {oi di : Std.Usize} {e : Entry} (mem : e ∈ es) (given : Given input (oi, di) e)
    {f s n : Nat} (at_ : im.at (.data f s 0) = some n)
    (known : Known input (patcher input.patcher) object l m im used f s n oi di) : l.Placed m im n (.data f s 0) := by
  obtain ⟨info, body, fixups, segment, rfl, plain, room, aligned, align, copy, o', c', object', chunk', copy', read⟩ := known.segment
  obtain ⟨row, hrow, cell⟩ := given.address
  obtain ⟨o, c, ho, hc, -, bytes⟩ := given.bytes
  have address : e.2.1.val = n := known.address row hrow _ cell
  obtain ⟨same, none_⟩ := copy o c ho hc
  have length : ∀ l : List Std.U8, (WasmField.bytes l).length = l.length := fun l => by simp [WasmField.bytes]
  have size : body.toList.length = body.size := by rw [WasmLink.Meaning.toList_data]; simp
  have contents : l.Contents m im false f n body.toList fixups (WasmField.bytes (WasmSegment.text e.2.2.1)) ∧
      (WasmSegment.text e.2.2.1).length = body.size := by
    rcases bytes with ⟨is, empty⟩ | ⟨-, v, before, after, is, run⟩
    · cases none_ empty
      rw [is]
      refine ⟨⟨[], ?_, nofun⟩, ?_⟩
      · show WasmLink.Meaning.Same false 0 body.toList [] (WasmField.bytes c.bytes.val) []
        rw [same]; exact .rest
      · show c.bytes.val.length = _
        rw [← length, same, size]
    · obtain ⟨places, before', after', run⟩ := linked _ _ _ _ _ _ _ run
      obtain ⟨-, contents, len⟩ := WasmPatch.data_ok laid object' chunk' read at_ segment run
      rw [is]
      rw [copy'] at contents
      refine ⟨contents, ?_⟩
      show v.val.length = _
      rw [len, ← length, copy', size]
  refine WasmLink.Meaning.data_placed segment plain known.low room aligned align contents.1 (by rw [length]; exact contents.2) fun i lt => ?_
  rw [length] at lt
  have here := joined.at_ order mem (i := i) lt
  rw [show e.chunk.1 = n from address] at here
  rw [reads_]
  unfold memory
  rw [here]
  show raw _ = (WasmField.bytes (WasmSegment.text e.2.2.1))[i]
  simp only [WasmField.bytes, List.getElem_map]
  exact LinkBytes.raw_ofNat _ _ rfl

#print axioms static_memory
#print axioms movable_memory
#print axioms moved_read
#print axioms data_placed

end WasmDataPlaced
