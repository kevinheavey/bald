import SinkSimulation
import FileScan

/-! The chunk that a parallel scan fills holds what the theorem about the scan of a file says. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows ScanSection FileScan SinkSimulation
namespace ChunkTables
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

abbrev members (l : List Nat) : Set Nat := {n | n ∈ l}

/-- The chunk's lists hold these tables. `starts` cuts the edges into rows; its numbers have 32 bits. -/
structure Holds (c : Chunk) (x : List (Set Nat) × Findings) : Prop where
  cuts : ∃ cs : List (List Nat), c.edges.val.map GcEdgeWord.Edge.raw = cs.flatten ∧ x.1 ++ [x.2.edges] = cs.map members ∧
    cs.length = c.starts.val.length + 1 ∧ ∀ k n, c.starts.val[k]? = some n → n.val = (cs.take (k+1)).flatten.length % 2^32
  seen : x.2.seen = members (c.referenced.val.map (·.val))
  free : x.2.free = members (c.collectable.val.map (·.val))
  pins : x.2.pins = members (c.pinned.val.map (·.val))
  words : x.2.words = c.fdes.val.map (·.val)

theorem added (l : List Nat) (n : Nat) : members (l ++ [n]) = insert n (members l) := by ext m; simp [or_comm]

private theorem narrow (n : Std.Usize) : (UScalar.cast .U32 n : Std.U32).val = n.val % 2^32 := UScalar.cast_val_eq ..

/-- A push that returned. -/
private theorem push_sim {A : Type} {v : alloc.vec.Vec A} {x : A} {f : alloc.vec.Vec A → Chunk} {y : List (Set Nat) × Findings}
    (h : ∀ w : alloc.vec.Vec A, w.val = v.val ++ [x] → Holds (f w) y) :
    Sim (do let w ← alloc.vec.Vec.push v x; ok (f w)) (ok y) Holds := by
  intro z ran
  obtain ⟨w,one,two⟩ := PartialLoop.bound ran
  exact ⟨y,rfl,ok_injective two ▸ h w (PartialLoop.pushed w one)⟩

theorem extended_words {v w : alloc.vec.Vec Std.U32} {ws : Slice Std.U32}
    (one : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v ws = ok w) : w.val = v.val ++ ws.val := by
  by_cases room : v.val.length + ws.val.length ≤ Std.Usize.max
  · obtain ⟨w',ran',is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU32 v ws (fun _ _ => rfl) room)
    rw [one] at ran'
    exact ok_injective ran' ▸ is
  · unfold alloc.vec.Vec.extend_from_slice at one
    rw [dite_eq_right room] at one
    simp at one

theorem chunk_sinks : Sinks Chunk.Insts.Bald_gc_section_scanSink tables Holds where
  begin_ c x here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨⟨cs,edges,rows,count,starts⟩,h1,h2,h3,h4⟩ := here
    have step : Chunk.Insts.Bald_gc_section_scanSink.begin c = (do
        let w ← alloc.vec.Vec.push c.starts (UScalar.cast .U32 (alloc.vec.Vec.len c.edges))
        ok {c with starts := w}) := Straight.pass rfl _
    change Sim (Chunk.Insts.Bald_gc_section_scanSink.begin c) _ _
    rw [step]
    refine push_sim (f := fun w => {c with starts := w}) fun w pushed => ⟨⟨cs ++ [[]],by simp [edges],?_,by simp [pushed,count],?_⟩,h1,h2,h3,h4⟩
    · rw [List.map_append,← rows]
      simp [members]
    intro k n at_
    dsimp only at at_ starts count
    rw [pushed] at at_
    by_cases old : k < c.starts.val.length
    · rw [List.getElem?_append_left old] at at_
      rw [List.take_append_of_le_length (by omega)]
      exact starts k n at_
    · rw [List.getElem?_append_right (by omega)] at at_
      obtain ⟨zero,is⟩ := List.getElem?_eq_some_iff.mp at_
      have k_ : k = c.starts.val.length := by simp at zero; omega
      subst k_
      simp only [Nat.sub_self,List.getElem_cons_zero] at is
      rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),← edges,← is,narrow]
      simp
  edge c x e here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨⟨cs,edges,rows,count,starts⟩,h1,h2,h3,h4⟩ := here
    refine push_sim (f := fun w => {c with edges := w}) fun w pushed => ⟨?_,h1,h2,h3,h4⟩
    obtain ⟨init,last,rfl⟩ : ∃ init last, cs = init ++ [last] := ⟨_,_,(List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
    dsimp only at rows count starts edges ⊢
    rw [List.map_append,List.map_singleton] at rows
    obtain ⟨r_,f_⟩ := List.append_inj' rows rfl
    refine ⟨init ++ [last ++ [GcEdgeWord.Edge.raw e]],by simp [pushed,edges],?_,by simpa using count,?_⟩
    · rw [List.map_append,List.map_singleton,r_,added,← List.singleton_inj.mp f_]
    · intro k n at_
      have inside : k < c.starts.val.length := (List.getElem?_eq_some_iff.mp at_).1
      have := starts k n at_
      simp only [List.length_append,List.length_singleton] at count
      rw [List.take_append_of_le_length (by omega)] at this ⊢
      exact this
  referenced c x n few here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨cuts,h1,h2,h3,h4⟩ := here
    have step : Chunk.Insts.Bald_gc_section_scanSink.referenced c n = (do
        let w ← alloc.vec.Vec.push c.referenced (UScalar.cast .U32 n)
        ok {c with referenced := w}) := Straight.pass rfl _
    change Sim (Chunk.Insts.Bald_gc_section_scanSink.referenced c n) _ _
    rw [step]
    refine push_sim (f := fun w => {c with referenced := w}) fun w pushed => ⟨cuts,?_,h2,h3,h4⟩
    dsimp only at h1 ⊢
    rw [pushed,List.map_append,List.map_singleton,added,← h1,narrow,Nat.mod_eq_of_lt few]
  collectable c x n few here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨cuts,h1,h2,h3,h4⟩ := here
    have step : Chunk.Insts.Bald_gc_section_scanSink.collectable c n = (do
        let w ← alloc.vec.Vec.push c.collectable (UScalar.cast .U32 n)
        ok {c with collectable := w}) := Straight.pass rfl _
    change Sim (Chunk.Insts.Bald_gc_section_scanSink.collectable c n) _ _
    rw [step]
    refine push_sim (f := fun w => {c with collectable := w}) fun w pushed => ⟨cuts,h1,?_,h3,h4⟩
    dsimp only at h2 ⊢
    rw [pushed,List.map_append,List.map_singleton,added,← h2,narrow,Nat.mod_eq_of_lt few]
  pin c x n here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨cuts,h1,h2,h3,h4⟩ := here
    refine push_sim (f := fun w => {c with pinned := w}) fun w pushed => ⟨cuts,h1,h2,?_,h4⟩
    dsimp only at h3 ⊢
    rw [pushed,List.map_append,List.map_singleton,added,← h3]
  fde c x n here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨cuts,h1,h2,h3,h4⟩ := here
    refine push_sim (f := fun w => {c with fdes := w}) fun w pushed => ⟨cuts,h1,h2,h3,?_⟩
    dsimp only at h4 ⊢
    rw [pushed,List.map_append,List.map_singleton,← h4]
  fdes c x ws here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨w,one,two⟩ := PartialLoop.bound ran
    refine ⟨_,rfl,ok_injective two ▸ ⟨cuts,h1,h2,h3,?_⟩⟩
    have grown := extended_words one
    dsimp only at h4 ⊢
    rw [grown,List.map_append,← h4]
  personality c x n here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨cuts,h1,h2,h3,h4⟩ := here
    exact push_sim (f := fun w => {c with personalities := w}) fun w _ => ⟨cuts,h1,h2,h3,h4⟩

/-- No findings. -/
def none_ : Findings := ⟨∅,∅,∅,∅,[]⟩

/-- `scan_chunk` returns what its sections add, one after the other. -/
theorem chunk_exact [Calls σ] {obj : bald_input_types.ObjectFile} (sound : Sound obj) (start stop : Std.Usize) (small : stop.val ≤ 2^32)
    (under : ∀ si : Std.Usize, si.val < stop.val → Under (σ := σ) obj si) {c : Chunk}
    (run : scan_chunk obj ⟨start,stop⟩ = ok (.Ok c)) :
    ∃ rows f, Scanned obj stop.val start.val ([],none_) (rows,f) ∧ Holds c (rows,f) ∧ AllCovered obj rows f := by
  unfold scan_chunk at run
  obtain ⟨c0,fresh,run⟩ := ScanFrames.split run
  obtain ⟨⟨r,c1⟩,scan,run⟩ := ScanFrames.split run
  have empty : Holds c0 ([],none_) := by
    simp only [Chunk.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok] at fresh
    rw [← ok_injective fresh]
    exact ⟨⟨[[]],by simp,by simp [none_,members],by simp,by simp⟩,by simp [none_,members],by simp [none_,members],
      by simp [none_,members],by simp [none_]⟩
  obtain ⟨⟨r',x⟩,scan',same,holds⟩ := sections_sim chunk_sinks obj ⟨start,stop⟩ small empty _ scan
  dsimp only at same holds run
  subst same
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,core.convert.FromSame.from] at run
  | Ok u =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain rfl := core.result.Result.Ok.inj (ok_injective run)
    obtain ⟨scanned,covers⟩ := sections_exact tables_hold sound stop small under _ start rfl scan'
    exact ⟨x.1,x.2,scanned,holds,covers fun E mem k n _ _ there => by
      have : E = ∅ := by simpa [none_] using mem
      rw [this] at there
      exact absurd there (Set.notMem_empty n)⟩

#print axioms chunk_sinks
#print axioms chunk_exact
end ChunkTables
