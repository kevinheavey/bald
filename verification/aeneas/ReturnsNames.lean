import ReturnsSymbols
import GroupErrors

/-! Hashing the names of the globals returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes ParseReturns bald_par
namespace bald_input_parse
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_parse_tables bald_input_parse_groups
-- Each overflow mode needs one of two tactics, and only one mode needs the bounds.
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

/-- The names of these symbols start in the table. -/
def Inside (names : Slice Std.U8) (l : List Sym) : Prop := ∀ x ∈ l, x.st_name.val < names.val.length

theorem row_returns {keys} {names : Slice Std.U8} {x : Sym} (h : x.st_name.val < names.val.length) :
    Returns (global_row (σ := σ) keys names x) := by
  unfold global_row
  refine step (Quiet.bald_input_name_c_str_hash2 _ _ _ h) fun r _ => ?_
  obtain ⟨n,a,b⟩ := r
  refine step value fun _ _ => step value fun _ _ => ?_
  over _f _e
  exact value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem store_returns {T : Type} {s : Slice T} {i : Std.Usize} {x} (h : i.val < s.val.length) : Returns (Slice.update s i x) := by
  unfold Slice.update
  rw [List.getElem?_eq_getElem h]
  exact value

theorem hash_loop_returns {keys} {names : Slice Std.U8} {globals : Slice Sym} {it} {rows : Slice GsymMeta} (at_ : Before globals 0 it)
    (inside : Inside names globals.val) (size : globals.val.length ≤ rows.val.length) :
    Returns (hash_run_loop (σ := σ) it keys names rows) := by
  unfold hash_run_loop
  refine looped (fun a => ∃ k, Before globals k a.1 ∧ globals.val.length ≤ a.2.val.length) (fun a => globals.val.length - a.1.iter.i)
    ?_ ?_ _ ⟨0,at_,size⟩
  · rintro ⟨it,rs⟩ ⟨k,at_,size⟩
    unfold hash_run_loop.body
    refine step (next_returns at_) fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,_⟩ := next_ok at_ run
    · exact value
    · refine step (row_returns (inside x (List.mem_of_getElem? here))) fun m _ => ?_
      have := (List.getElem?_eq_some_iff.mp here).1
      exact step (store_returns (by dsimp only at size; omega)) fun _ _ => value
  · rintro ⟨it,rs⟩ y ⟨k,at_,size⟩ run
    dsimp only at run
    unfold hash_run_loop.body at run
    peel run with r step_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ step_
    · cases same run
    peel run with m _m
    peel run with s wrote
    cases same run
    have lt := (List.getElem?_eq_some_iff.mp here).1
    refine ⟨⟨k+1,at',by dsimp only at size ⊢; rw [(slot_ok wrote).2,List.length_set]; exact size⟩,?_⟩
    dsimp only at at_ at' ⊢
    rw [at_.1,at'.1]
    dsimp only
    omega

theorem hash_run_returns {keys} {names : Slice Std.U8} {globals : Slice Sym} {rows : Slice GsymMeta}
    (inside : Inside names globals.val) (size : rows.val.length = globals.val.length) :
    Returns (hash_run (σ := σ) keys names globals rows) := by
  unfold hash_run
  obtain ⟨⟨a,b⟩,run,_⟩ := Straight.result
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨Slice.len globals⟩ rows
      (by change globals.val.length ≤ rows.val.length; omega))
  refine step ⟨_,run⟩ fun r cut => ?_
  obtain ⟨part,back⟩ := r
  obtain ⟨rfl,_⟩ := whole_ok (by simp [size]) cut
  refine step value fun i iter => step value fun it enum => ?_
  cases same iter
  cases same enum
  exact step (hash_loop_returns ⟨rfl,rfl⟩ inside (by omega)) fun _ _ => value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem each_returns {α β : Type} {f : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, Returns (f x)) → Returns (each f xs)
  | [],_ => value
  | x :: xs,h => by
    unfold each
    exact step (h x (.head _)) fun _ _ => step (each_returns fun y mem => h y (.tail _ mem)) fun _ _ => value

theorem hash_globals_returns {par keys} {names : Slice Std.U8} {globals : Slice Sym} {rows : Slice GsymMeta}
    (inside : Inside names globals.val) (size : rows.val.length = globals.val.length) :
    Returns (hash_globals (σ := σ) par keys names globals rows) := by
  unfold hash_globals
  dsimp only
  split
  · exact hash_run_returns inside size
  have pos : 0 < hash_globals.RUN.val := by simp [hash_globals.RUN]
  refine step ⟨_,ParLaws.chunks_mut_ok par rows pos⟩ fun r a => ?_
  cases same ((ParLaws.chunks_mut_ok par rows pos).symm.trans a)
  refine step ⟨_,ParLaws.chunks_ok par globals pos⟩ fun c b => ?_
  cases same ((ParLaws.chunks_ok par globals pos).symm.trans b)
  obtain ⟨_,zip_⟩ := ParLaws.zip_ok (out := inferInstance) (z := (⟨par,globals,hash_globals.RUN⟩ : rayon.slice.chunks.Chunks Sym))
    (into := .Blanket (rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Sym))
    (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice GsymMeta)
    (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Sym)
    (fun _ => ⟨par,globals,hash_globals.RUN⟩) (ParLaws.gives_chunks_mut par rows hash_globals.RUN) fun _ => rfl
  refine step ⟨_,zip_⟩ fun r zipped => ?_
  cases same (zip_.symm.trans zipped)
  refine step ?_ fun _ _ => value
  obtain ⟨items_,drives,all_⟩ := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice GsymMeta)
    (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Sym)
    (ParLaws.gives_chunks_mut par rows hash_globals.RUN) (ParLaws.gives_chunks par globals hash_globals.RUN)
  have sizes : (pieces hash_globals.RUN.val rows).map (·.val.length) = (pieces hash_globals.RUN.val globals).map (·.val.length) := by
    apply List.ext_getElem
    · simp [ParLaws.pieces_length,size]
    · intro i a b
      simp only [List.length_map] at a b
      simp only [List.getElem_map,ParLaws.pieces_get _ _ i a,ParLaws.pieces_get _ _ i b,List.length_take,List.length_drop,size]
  -- Each pair of pieces has equal lengths, and names of the globals.
  have pair : ∀ p ∈ (pieces hash_globals.RUN.val rows).zip (pieces hash_globals.RUN.val globals),
      p.1.val.length = p.2.val.length ∧ Inside names p.2.val := by
    intro p mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.length_zip] at lt
    rw [List.getElem_zip]
    refine ⟨?_,fun x here => ?_⟩
    · have := congrArg (fun l => l[i]?) sizes
      simpa [List.getElem?_eq_getElem (show i < (pieces hash_globals.RUN.val rows).length by omega),
        List.getElem?_eq_getElem (show i < (pieces hash_globals.RUN.val globals).length by omega)] using this
    · refine inside x ?_
      rw [← ParLaws.pieces_flatten _ pos]
      exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.getElem_mem _),here⟩
  unfold rayon.iter.ParallelIterator.for_each.default
  refine step ⟨_,drives⟩ fun items drive => ?_
  cases same (drives.symm.trans drive)
  refine step ?_ fun outs each_ => ?_
  · rw [all_]
    refine each_returns fun p mem => ?_
    obtain ⟨len,ins⟩ := pair p mem
    exact hash_run_returns ins len
  · rw [all_] at each_
    have lens : outs.map (·.val.length) = (pieces hash_globals.RUN.val rows).map (·.val.length) := by
      have ran := (each_run each_).imp fun p y run => run
      have same_ : List.Forall₂ (fun (p : Slice GsymMeta × Slice Sym) (y : Slice GsymMeta) => y.val.length = p.1.val.length)
          ((pieces hash_globals.RUN.val rows).zip (pieces hash_globals.RUN.val globals)) outs := by
        obtain ⟨n,at_⟩ := List.forall₂_iff_get.mp ran
        refine List.forall₂_iff_get.mpr ⟨n,fun i a b => ?_⟩
        obtain ⟨len,_⟩ := pair _ (List.getElem_mem a)
        exact (hash_run_ok len (at_ i a b)).1
      obtain ⟨n,at_⟩ := List.forall₂_iff_get.mp same_
      have count : (pieces hash_globals.RUN.val rows).length = (pieces hash_globals.RUN.val globals).length := by
        simpa using congrArg List.length sizes
      simp only [List.length_zip] at n
      apply List.ext_getElem
      · simp only [List.length_map]; omega
      · intro i a b
        simp only [List.length_map] at a b
        have := at_ i (by simp only [List.length_zip]; omega) a
        simpa using this
    have total : (outs.map (·.val)).flatten.length = rows.val.length := by
      rw [← ParLaws.pieces_flatten _ pos (s := rows),List.length_flatten,List.length_flatten,List.map_map,List.map_map]
      exact congrArg List.sum lens
    refine step ?_ fun _ _ => value
    change Returns (if h : outs.map (·.val.length) = (pieces hash_globals.RUN.val rows).map (·.val.length) ∧
        (outs.map (·.val)).flatten.length = rows.val.length then
      ok (⟨par,.from (outs.map (·.val)).flatten (h.2 ▸ rows.property),hash_globals.RUN⟩ : rayon.slice.chunks.ChunksMut GsymMeta)
      else fail .panic)
    rw [dite_eq_left ⟨lens,total⟩]
    exact value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem rest_returns {T : Type} {s : Slice T} {a : Std.Usize} (h : a.val ≤ s.val.length) :
    Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := a }) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · exact value
  · rename_i no
    exact (no h).elim

theorem fresh_returns {par storage keys} {t : SymbolTables (σ := σ)} {heads} (inside : Inside t.strtab t.symbols.val)
    (first : t.first_global.val ≤ t.symbols.val.length)
    (alone : ∀ hs lengths row, heads = some (hs,lengths) → t.first_global.val < t.symbols.val.length →
      Returns (standalone (σ := σ) t hs lengths row)) : Returns (fresh_metadata (σ := σ) par storage keys t heads) := by
  unfold fresh_metadata
  refine step (rest_returns first) fun globals part => ?_
  have tail := tail_ok part
  refine step value fun blank zeros => ?_
  have size : blank.val.length = globals.val.length := by cases same zeros; simp
  refine step (hash_globals_returns (fun x mem => inside x (List.mem_of_mem_drop (by rw [← tail]; exact mem))) size) fun rows hash => ?_
  have len := (hashed_rows size hash).length_eq
  refine either (fun one => ?_) (fun _ => value)
  cases heads with
  | none => exact value
  | some p =>
    obtain ⟨h,lengths⟩ := p
    have one : globals.val.length = 1 := by simpa using congrArg UScalar.val one
    have there : (0#usize : Std.Usize).val < rows.val.length := by simp; omega
    refine step (slot_there there) fun gm got_ => ?_
    refine step (alone _ _ _ rfl (by rw [tail,List.length_drop] at one; omega)) fun b _ => ?_
    refine either (fun _ => ?_) (fun _ => value)
    over _i _e
    refine step value fun _ _ => ?_
    refine step ?_ fun r _ => by obtain ⟨_,_⟩ := r; exact value
    unfold Slice.index_mut_usize
    exact step (slot_there there) fun _ _ => value

theorem metadata_returns {par storage keys} {t : SymbolTables (σ := σ)} {lookup heads ready} (inside : Inside t.strtab t.symbols.val)
    (first : t.first_global.val ≤ t.symbols.val.length)
    (alone : ∀ hs lengths row, heads = some (hs,lengths) → t.first_global.val < t.symbols.val.length →
      Returns (standalone (σ := σ) t hs lengths row)) :
    Returns (global_symbol_metadata (σ := σ) par storage keys t lookup heads ready) := by
  unfold global_symbol_metadata
  refine either (fun _ => value) (fun _ => ?_)
  refine step (by first | exact minus first | exact value) fun _ _ => ?_
  over b _b
  refine step (either (fun _ => step (rest_returns first) fun _ _ => by called) (fun _ => value)) fun _ _ => ?_
  have fresh := fresh_returns (par := par) (storage := storage) (keys := keys) (heads := heads) inside first alone
  split
  · split
    · exact fresh
    · exact either (fun _ => fresh) (fun _ => either (fun _ => value) (fun _ => fresh))
  · exact value

end bald_input_parse
