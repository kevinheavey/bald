import WasmDataPlaced
import WasmSegmentNumber
import WasmLinkPrepareBoot

/-! The pieces of memory that start-up code fills are the segments that `join` makes and `number` counts. So they lie as `Laid` asks: apart from each other, with
the thread-locals in one block and nothing else there, and each stored one is a data segment of the module. -/
open Aeneas Aeneas.Std Result
open bald_wasm_image_data WasmSegment WasmDataPlaced WasmSegmentNumber
namespace WasmSegmentPieces
set_option linter.unusedSimpArgs false

abbrev Out := bald_wasm_image_data.bald_wasm_segments.segments.Output
abbrev Piece := WasmLink.Meaning.Chunk

/-- What the code for memory gets of a segment. -/
def piece (o : Out) : Piece := ⟨o.runtime.index.map (·.val), o.runtime.address.val, o.runtime.size.val, o.runtime.tls⟩

/-- What layout says of the block: thread-locals are in it, and all else is outside. Without thread-locals, the block is empty and at the start of the data. -/
structure Blocked (es : List Entry) (base size : Nat) : Prop where
  inside : ∀ e ∈ es, e.2.2.2.1 = true → base ≤ e.chunk.1 ∧ e.chunk.stop ≤ base+size
  outside : ∀ e ∈ es, e.2.2.2.1 = false → e.chunk.stop ≤ base ∨ base+size ≤ e.chunk.1
  some_ : (∃ e ∈ es, e.2.2.2.1 = true ∧ (size = 0 ∨ e.chunk.1 < e.chunk.stop)) ∨ size = 0 ∧ ∀ e ∈ es, base ≤ e.chunk.1

theorem low (e : Entry) : e.chunk.1 ≤ e.chunk.stop := Nat.le_add_right _ _

/-- A segment is in the block, or outside. -/
theorem run_blocked {es : List Entry} {os : List Out} (joined : Joined es os) (order : es.Pairwise Before) {base size : Nat}
    (block : Blocked es base size) {o : Out} (mem : o ∈ os) :
    if o.runtime.tls then base ≤ (chunk o).1 ∧ (chunk o).stop ≤ base+size else (chunk o).stop ≤ base ∨ base+size ≤ (chunk o).1 := by
  obtain ⟨gs, flat, runs⟩ := joined.runs
  -- The inputs before the segment, its own, and those after.
  obtain ⟨before, g, after, all, run⟩ : ∃ before g after, es = before ++ g ++ after ∧ Run o g := by
    subst flat
    clear joined order block
    induction runs with
    | nil => cases mem
    | @cons x g os gs one rest ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨[], g, gs.flatten, by simp, one⟩
      · obtain ⟨before, g', after, e, run⟩ := ih mem
        exact ⟨g ++ before, g', after, by simp [e], run⟩
  obtain ⟨a, ha, start⟩ := run.first
  obtain ⟨z, hz, stop⟩ := run.last
  have ma := List.mem_of_head? ha
  have mz := List.mem_of_getLast? hz
  have own : ∀ {e}, e ∈ g → e ∈ es := fun m => by rw [all]; simp [m]
  rw [← start, ← stop]
  have la := low a
  have lz := low z
  cases local_ : o.runtime.tls with
  | true =>
    simp only [ite_true]
    exact ⟨(block.inside a (own ma) (by rw [run.local_ a ma, local_])).1, (block.inside z (own mz) (by rw [run.local_ z mz, local_])).2⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have oa := block.outside a (own ma) (by rw [run.local_ a ma, local_])
    have oz := block.outside z (own mz) (by rw [run.local_ z mz, local_])
    rcases block.some_ with ⟨t, mt, is, large⟩ | ⟨rfl, start⟩
    · have it := block.inside t mt is
      have lt := low t
      rw [all] at mt order
      have : t.chunk.stop ≤ a.chunk.1 ∨ z.chunk.stop ≤ t.chunk.1 := by
        rcases List.mem_append.mp mt with mt | mt
        · rcases List.mem_append.mp mt with mt | mt
          · left
            exact (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.2 t mt a ma
          · rw [run.local_ t mt, local_] at is; cases is
        · right
          exact (List.pairwise_append.mp order).2.2 z (List.mem_append_right _ mz) t mt
      omega
    · have := start a (own ma)
      omega

/-- **The pieces lie as the claim needs them.** `first` are the segments that come before in the module. -/
theorem laid_ok {out : WasmLink.Module} {b : WasmLink.Meaning.Block} {es : List Entry} {os ys : List Out} {n m : Nat}
    (joined : Joined es os) (order : es.Pairwise Before) (block : Blocked es b.base b.size) (counted : Numbered false n os ys m)
    (shared : WasmLink.Meaning.sharedMemory out = true) (passive : ∀ d ∈ out.data, ∀ i e, d.placement ≠ .active i e) :
    WasmLink.Meaning.Laid out b (ys.map piece) := by
  have same := counted.same
  -- What `number` leaves as it is.
  have back : ∀ y ∈ ys, ∃ o ∈ os, (piece y).address = (chunk o).1 ∧ (piece y).address+(piece y).size = (chunk o).stop ∧ y.runtime.tls = o.runtime.tls := by
    intro y my
    have : ∀ {os ys : List Out}, List.Forall₂ (fun a b => b.name = a.name ∧ b.bytes = a.bytes ∧ b.runtime.address = a.runtime.address ∧
        b.runtime.size = a.runtime.size ∧ b.runtime.tls = a.runtime.tls ∧ (b.runtime.index = none ↔ a.runtime.index = none)) os ys → y ∈ ys →
        ∃ o ∈ os, y.runtime.address = o.runtime.address ∧ y.runtime.size = o.runtime.size ∧ y.runtime.tls = o.runtime.tls := by
      intro os ys h
      induction h with
      | nil => exact nofun
      | @cons o y' os ys one rest ih =>
        intro my
        rcases List.mem_cons.mp my with rfl | my
        · exact ⟨o, List.mem_cons_self, one.2.2.1, one.2.2.2.1, one.2.2.2.2.1⟩
        · obtain ⟨o, mo, h⟩ := ih my; exact ⟨o, List.mem_cons_of_mem _ mo, h⟩
    obtain ⟨o, mo, h1, h2, h3⟩ := this same my
    refine ⟨o, mo, ?_, ?_, h3⟩
    · simp [piece, chunk, h1]
    · rw [(joined.sized o mo).stop]; simp [piece, h1, h2]
  refine ⟨?_, ?_, ?_, shared, passive⟩
  · have go : ∀ {os ys : List Out}, (∀ o ∈ os, Sized o) → os.Pairwise (fun a b => (chunk a).stop ≤ (chunk b).1) →
        List.Forall₂ (fun a b => b.name = a.name ∧ b.bytes = a.bytes ∧ b.runtime.address = a.runtime.address ∧
          b.runtime.size = a.runtime.size ∧ b.runtime.tls = a.runtime.tls ∧ (b.runtime.index = none ↔ a.runtime.index = none)) os ys →
        (ys.map piece).Pairwise WasmLink.Meaning.Chunk.Apart := by
      intro os ys sized apart h
      induction h with
      | nil => exact .nil
      | @cons o y os ys one rest ih =>
        obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
        refine List.pairwise_cons.mpr ⟨fun q mq => .inl ?_, ih (fun o m => sized o (List.mem_cons_of_mem _ m)) apart⟩
        obtain ⟨y', my, rfl⟩ := List.mem_map.mp mq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp my
        have hi' : i < os.length := by rw [rest.length_eq]; exact hi
        have pair := List.forall₂_iff_get.mp rest |>.2 i hi' hi
        have le := first os[i] (List.getElem_mem hi')
        rw [(sized o List.mem_cons_self).stop] at le
        simp only [chunk] at le
        simp only [List.get_eq_getElem] at pair
        simp only [piece, one.2.2.1, one.2.2.2.1, pair.2.2.1]
        exact le
    exact go joined.sized joined.apart same
  · intro p mp
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp mp
    obtain ⟨o, mo, start, stop, local_⟩ := back y my
    have := run_blocked joined order block mo
    rw [stop, start, show (piece y).local_ = o.runtime.tls from local_]
    exact this
  · intro p mp q mq lp lq some_ e
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp mp
    obtain ⟨z, mz, rfl⟩ := List.mem_map.mp mq
    simp only [piece] at lp lq some_ e
    cases hy : y.runtime.index with
    | none => rw [hy] at some_; exact some_ rfl
    | some j =>
      rw [hy] at e
      obtain ⟨k, hz, same⟩ := Option.map_eq_some_iff.mp e.symm
      have : y = z := by
        have a := (counted.placed.2 y my j hy).2
        have b := (counted.placed.2 z mz k hz).2
        rw [same] at b
        exact Option.some.inj (a.symm.trans b)
      rw [this, lq] at lp; cases lp

/-- **Each piece can be filled**: it is in memory, and its data is in the segment that the code names. -/
theorem filled_ok {out : WasmLink.Module} {wide : Bool} {es : List Entry} {os ys : List Out} {m : Nat} {first : List WasmLink.Data}
    (joined : Joined es os) (counted : Numbered false first.length os ys m)
    (stored_ : out.data = (first ++ (stored ys).map fun o => passive (text o.bytes)).toArray)
    (room : ∀ e ∈ es, e.chunk.stop ≤ WasmLink.Meaning.memorySize out)
    (some_ : ∀ o ∈ os, o.runtime.address.val < 2^(if wide then 64 else 32)) :
    ∀ p ∈ ys.map piece, p.Good out wide [] := by
  intro p mp
  obtain ⟨y, my, rfl⟩ := List.mem_map.mp mp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp my
  have hi' : i < os.length := by rw [counted.same.length_eq]; exact hi
  have pair := List.forall₂_iff_get.mp counted.same |>.2 i hi' hi
  simp only [List.get_eq_getElem] at pair
  obtain ⟨_, bytes, address, size, _, index⟩ := pair
  have mo := List.getElem_mem hi'
  have sized := joined.sized _ mo
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := joined.stop _ room _ mo
    rw [sized.stop] at this
    simp only [piece, address, size]; exact this
  · simp only [piece, address]; exact some_ _ mo
  · exact (ys[i]).runtime.size.hBounds
  · intro s is
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp is
    have there := counted.data (first := first) (out := fun o => passive (text o.bytes)) my hk
    refine ⟨LinkBytes.bytes (text ys[i].bytes), ?_, ?_, by simp⟩
    · rw [stored_, List.getElem?_toArray]; exact there
    · have full := sized.bytes fun none_ => by rw [index.mpr none_] at hk; cases hk
      rw [LinkBytes.bytes_size, bytes, full]
      simp [piece, size]

#print axioms run_blocked
#print axioms laid_ok
#print axioms filled_ok
end WasmSegmentPieces
