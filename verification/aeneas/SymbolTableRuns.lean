import SymbolPlaces
import ParLaws

/-! The whole dynamic symbol table: several threads fill runs of rows, and each row gets the symbol that belongs there, however the runs
are divided among the threads. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_symbols
open PartialLoop (Gives)
open bald_layout_types (CopyAlias)
open bald_elf_abi (Sym)
open SymbolPlaces (Right Ascending)
namespace SymbolTableRuns
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

variable {M S : Type} (inst : MakeRows M S)

/-- One run. -/
theorem run_filled (rows : Slice Sym) (start : Std.Usize) (aliases : Slice CopyAlias) (f : M) (up : Ascending aliases.val)
    (positive : 0 < start.val) (small : start.val+rows.val.length ≤ Std.Usize.max) :
    Gives (fill_run inst rows start aliases f) fun r => ∀ slots, r.1 = .Ok slots → r.2.val.length = rows.val.length ∧
      ∀ (k : Nat) s, r.2.val[k]? = some s → Right inst f aliases.val (start.val+k) s := by
  unfold fill_run
  refine Gives.step fun made ran => ?_
  have filled := SymbolPlaces.placed _ rows start aliases f _ up positive small made ran
  obtain ⟨r,table,slots⟩ := made
  dsimp only [Std.uncurry]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    refine Gives.step fun r back => Gives.ret fun slots eq => ?_
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
    dsimp only at eq
    rw [← back] at eq
    cases eq
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    exact Gives.ret fun _ _ => filled rfl

theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → ys.length = xs.length ∧
    ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = ok y
  | [], ys, h => by
    obtain rfl : [] = ys := by simpa [bald_par.each] using h
    simp
  | x :: xs, ys, h => by
    simp only [bald_par.each] at h
    obtain ⟨y,one,h⟩ := PartialLoop.bound h
    obtain ⟨rest,more,h⟩ := PartialLoop.bound h
    obtain rfl : y :: rest = ys := by simpa using h
    obtain ⟨len,all_⟩ := each_at more
    refine ⟨by simp [len],fun i z at_ => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at at_; exact ⟨x,rfl,at_ ▸ one⟩
    | succ i => simp only [List.getElem?_cons_succ] at at_ ⊢; exact all_ i z at_

/-- A property of every row, from the runs. -/
theorem flat {α : Type} {P : Nat → α → Prop} : ∀ (l : List (List α)) (start : Nat → Nat), (∀ i b, l[i]? = some b → ∀ (j : Nat) s, b[j]? = some s → P (start i+j) s) →
    (∀ i b, l[i]? = some b → i+1 < l.length → start (i+1) = start i+b.length) → ∀ (k : Nat) s, l.flatten[k]? = some s → P (start 0+k) s
  | [], _, _, _, k, s, at_ => by simp at at_
  | b :: l, start, each_, next, k, s, at_ => by
    rw [List.flatten_cons] at at_
    by_cases lt : k < b.length
    · rw [List.getElem?_append_left lt] at at_
      exact each_ 0 b rfl k s at_
    · rw [List.getElem?_append_right (by omega)] at at_
      have some_ : l ≠ [] := by rintro rfl; simp at at_
      have pos := List.length_pos_iff.mpr some_
      have := flat l (fun i => start (i+1)) (fun i => each_ (i+1)) (fun i c is lt => next (i+1) c is (by simpa using lt)) _ s at_
      rw [next 0 b rfl (by simpa using pos)] at this
      rwa [show start 0+b.length+(k-b.length) = start 0+k by omega] at this

/-- The runs of the table, each with the place for its slots. -/
abbrev Over (S : Type) := rayon.iter.enumerate.Enumerate (rayon.iter.zip.Zip (rayon.slice.chunks.ChunksMut Sym)
  (rayon.slice.IterMut (core.result.Result (alloc.vec.Vec S) anyhow.Error)))
abbrev over (S : Type) := rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
  (rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Sym)
    (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT (core.result.Result (alloc.vec.Vec S) anyhow.Error)))
/-- What a worker does with its run. -/
abbrev work := fill_runs.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairMut5SliceSymMut6ResultVecErrorTuple.call inst

theorem first_is {α β : Type} {m : Result α} {x : α} {k : α → Result β} (h : m = ok x) : (m >>= k) = k x := by
  rw [h]
  exact bind_tc_ok _ _

/-- The program without the steps that only make iterators. -/
theorem runs_is {par : bald_par.Par} {rows : Slice Sym} {aliases : Slice CopyAlias} {f : M}
    {runs : Slice (core.result.Result (alloc.vec.Vec S) anyhow.Error)} (pos : 0 < RUN.val) : fill_runs inst par rows aliases f runs = (do
      let items ← (over S).drive (⟨⟨⟨par,rows,RUN⟩,⟨par,runs⟩⟩⟩ : Over S)
      let out ← bald_par.each (work inst (aliases,f)) items.all
      let i ← bald_par.LendsTwo.put (⟨⟨⟨par,rows,RUN⟩,⟨par,runs⟩⟩⟩ : Over S) out
      ok (i.base.a.slice,i.base.b.slice)) := by
  unfold fill_runs
  refine (first_is (ParLaws.chunks_mut_ok _ _ pos)).trans ?_
  refine (first_is (ParLaws.iter_mut_ok par runs)).trans ?_
  refine (first_is (ParLaws.zip_parallel _ (ParLaws.gives_chunks_mut par rows RUN))).trans ?_
  refine (first_is rfl).trans ?_
  exact (bind_assoc_eq _ _ _).trans (congrArg (Bind.bind _) (funext fun items => (bind_assoc_eq _ _ _).trans
    (congrArg (Bind.bind _) (funext fun out => (bind_assoc_eq _ _ _).trans (congrArg (Bind.bind _) (funext fun i => bind_tc_ok _ _))))))

theorem put_chunks {α : Type} {i j : rayon.slice.chunks.ChunksMut α} {out : List (Slice α)} (put : bald_par.Lends.put i out = ok j) :
    j.slice.val = (out.map (·.val)).flatten ∧ out.map (·.val.length) = (bald_par.pieces i.size.val i.slice).map (·.val.length) := by
  simp only [bald_par.Lends.put] at put
  split at put
  · rename_i h
    obtain rfl := show _ = j by simpa using put
    exact ⟨Slice.from_val _ _,h.1⟩
  · simp at put

/-- If no run fails, each row holds the symbol that belongs there. -/
theorem table_filled (par : bald_par.Par) (rows : Slice Sym) (aliases : Slice CopyAlias) (f : M)
    (runs : Slice (core.result.Result (alloc.vec.Vec S) anyhow.Error)) (up : Ascending aliases.val) (small : 1+rows.val.length ≤ Std.Usize.max)
    (many : runs.val.length = (rows.val.length+4095)/4096) :
    Gives (fill_runs inst par rows aliases f runs) fun r => r.2.val.length = runs.val.length ∧ ((∀ x ∈ r.2.val, ∃ slots, x = .Ok slots) →
      r.1.val.length = rows.val.length ∧ ∀ (k : Nat) s, r.1.val[k]? = some s → Right inst f aliases.val (1+k) s) := by
  have run_ : RUN.val = 4096 := by unfold RUN; rfl
  have pos : 0 < RUN.val := by omega
  have count : (bald_par.pieces RUN.val rows).length = runs.val.length := by rw [ParLaws.pieces_length,many,run_]; rfl
  have top := runs.property
  obtain ⟨ys,numbers,items,places⟩ := ParLaws.numbered_ok ((bald_par.pieces RUN.val rows).zip runs.val) 0 (by simp; omega)
  obtain ⟨r,drive,all⟩ := ParLaws.gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
    (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Sym)
    (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT (core.result.Result (alloc.vec.Vec S) anyhow.Error)))
    (ParLaws.gives_zip (ParLaws.gives_chunks_mut par rows RUN) (ParLaws.gives_iter_mut par runs)) numbers
  rw [runs_is inst pos]
  refine Gives.step fun r' driven => ?_
  obtain rfl : r = r' := by simpa only [ok.injEq] using drive.symm.trans driven
  refine Gives.step fun out worked => ?_
  rw [all] at worked
  obtain ⟨many_out,calls⟩ := each_at worked
  have long : ys.length = runs.val.length := by rw [← List.length_map (f := (·.2)),items,List.length_zip,count,Nat.min_self]
  refine Gives.step fun i put => Gives.ret ?_
  obtain ⟨z,zipped,rest⟩ := PartialLoop.bound put
  obtain rfl := show _ = i by simpa only [ok.injEq] using rest
  obtain ⟨a,left,rest⟩ := PartialLoop.bound zipped
  obtain ⟨b,right,rest⟩ := PartialLoop.bound rest
  obtain rfl := show _ = z by simpa only [ok.injEq] using rest
  have results := ParLaws.iter_mut_put right
  obtain ⟨table,sizes⟩ := put_chunks left
  dsimp only at results table sizes ⊢
  refine ⟨by rw [results,List.length_map]; omega,fun fine => ?_⟩
  -- What each run gives.
  have each_ : ∀ (i : Nat) y, out[i]? = some y → 1+i*4096+y.1.val.length ≤ 1+rows.val.length ∧ (i+1 < out.length → y.1.val.length = 4096) ∧
      ∀ (k : Nat) s, y.1.val[k]? = some s → Right inst f aliases.val (1+i*4096+k) s := by
    intro i y at_
    obtain ⟨x,at_x,called⟩ := calls i y at_
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have number : x.1.val = i := by
      have := congrArg (·[i]?) places
      simpa [List.getElem?_map,at_x,List.getElem?_range',show i < min (bald_par.pieces RUN.val rows).length runs.val.length by omega] using this
    have pair : ((bald_par.pieces RUN.val rows).zip runs.val)[i]? = some x.2 := by rw [← items,List.getElem?_map,at_x]; rfl
    obtain ⟨n,piece,old⟩ := x
    dsimp only at number pair
    obtain ⟨at_p,-⟩ := List.getElem?_zip_eq_some.mp pair
    have lt_p : i < (bald_par.pieces RUN.val rows).length := by omega
    have piece_ : piece.val = (rows.val.drop (i*4096)).take 4096 := by
      have at_p : (bald_par.pieces RUN.val rows)[i]? = some piece := at_p
      rw [List.getElem?_eq_getElem lt_p,Option.some.injEq] at at_p
      rw [← at_p,ParLaws.pieces_get,run_]
    have size := congrArg List.length piece_
    rw [List.length_take,List.length_drop] at size
    have inside : i*4096 < rows.val.length := by rw [count,many] at lt_p; omega
    obtain ⟨m,a0,b0,v0⟩ := Straight.timesSize n RUN (by rw [number,run_]; omega)
    have m_ : m.val = i*4096 := by rw [v0,number,run_]
    obtain ⟨start,a1,b1,v1⟩ := Straight.plusSize 1#usize m (by simp; omega)
    have start_ : start.val = 1+i*4096 := by rw [v1,m_]; rfl
    have filled : Gives (work inst (aliases,f) (n,piece,old)) fun y => ∀ slots, y.2 = .Ok slots → y.1.val.length = piece.val.length ∧
        ∀ (k : Nat) s, y.1.val[k]? = some s → Right inst f aliases.val (start.val+k) s := by
      unfold work fill_runs.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairMut5SliceSymMut6ResultVecErrorTuple.call
      simp only [uncurry,lift,a0,b0,a1,b1,bind_ok,bind_tc_ok]
      exact Gives.step fun ⟨_,_⟩ ran => Gives.ret (run_filled inst piece start aliases f up (by omega) (by omega) _ ran)
    obtain ⟨slots,ok_⟩ := fine y.2 (by rw [results]; exact List.mem_map.2 ⟨_,List.mem_of_getElem? at_,rfl⟩)
    obtain ⟨same,right⟩ := filled y called slots ok_
    refine ⟨by omega,fun more => ?_,fun k s at_s => by rw [← start_]; exact right k s at_s⟩
    rw [many_out,long,many] at more
    omega
  constructor
  · rw [table,List.length_flatten,List.map_map]
    have : (out.map (·.1)).map (·.val.length) = (bald_par.pieces RUN.val rows).map (·.val.length) := sizes
    rw [List.map_map] at this ⊢
    rw [show ((List.length ∘ fun x : Slice Sym => x.val) ∘ fun x : Slice Sym × core.result.Result (alloc.vec.Vec S) anyhow.Error => x.1) =
      (fun x : Slice Sym => x.val.length) ∘ (·.1) from rfl,this]
    have whole := congrArg List.length (ParLaws.pieces_flatten RUN.val pos rows)
    rwa [List.length_flatten,List.map_map] at whole
  · intro k s at_s
    rw [table] at at_s
    have at_run : ∀ (i : Nat) b, ((out.map (·.1)).map (·.val))[i]? = some b → ∃ y, out[i]? = some y ∧ b = y.1.val := by
      intro i b at_
      rw [List.map_map,List.getElem?_map] at at_
      obtain ⟨y,at_y,is⟩ := Option.map_eq_some_iff.mp at_
      exact ⟨y,at_y,is.symm⟩
    have := flat (P := fun n s => Right inst f aliases.val n s) _ (fun i => 1+i*4096) (fun i b at_ j s at_j => by
      obtain ⟨y,at_y,rfl⟩ := at_run i b at_
      exact (each_ i y at_y).2.2 j s at_j) (fun i b at_ more => by
      obtain ⟨y,at_y,rfl⟩ := at_run i b at_
      have := (each_ i y at_y).2.1 (by simpa using more)
      omega) k s at_s
    simpa using this

#print axioms table_filled
end SymbolTableRuns
