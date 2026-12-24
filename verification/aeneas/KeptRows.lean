import ElfReplaceSymtab
import ParLaws
import PartialLoop
import Straight

/-! The rows of `.symtab` that a relink keeps: `retained` asks about each row by itself and leaves the order alone. -/
open Aeneas Aeneas.Std Result ControlFlow bald_par bald_elf_replace_symtab
open core.iter.traits.iterator (Iterator)
open PartialLoop (Gives)
namespace KeptRows
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Sym := bald_elf_replace_elf.Symbol
abbrev Answer (α : Type) := core.result.Result α String

/-- The rows that stay, in order, or the first refusal. -/
def picked (row : Sym → Answer (Option Sym)) : List Sym → Answer (List Sym)
  | [] => .Ok []
  | s :: rest => match row s, picked row rest with
    | .Err e, _ => .Err e
    | .Ok _, .Err e => .Err e
    | .Ok now, .Ok more => .Ok (now.toList ++ more)

/-- `rows` came before. -/
def after (rows : List Sym) : Answer (List Sym) → Answer (List Sym)
  | .Ok more => .Ok (rows ++ more)
  | .Err e => .Err e

def plain : Answer (alloc.vec.Vec Sym) → Answer (List Sym)
  | .Ok v => .Ok v.val
  | .Err e => .Err e

theorem after_after (a b : List Sym) (r : Answer (List Sym)) : after a (after b r) = after (a ++ b) r := by
  cases r <;> simp [after]

theorem picked_append (row : Sym → Answer (Option Sym)) (xs ys : List Sym) : picked row (xs ++ ys) =
    match picked row xs with
    | .Ok a => after a (picked row ys)
    | .Err e => .Err e := by
  induction xs with
  | nil => simp only [List.nil_append,picked]; cases picked row ys <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append,picked,ih]
    cases row x <;> cases picked row xs <;> simp only [after]
    cases picked row ys <;> simp

theorem picked_step {row : Sym → Answer (Option Sym)} {s : Sym} {rest : List Sym} {rows : List Sym} {now : Option Sym}
    (is : row s = .Ok now) : after rows (picked row (s :: rest)) = after (rows ++ now.toList) (picked row rest) := by
  simp only [picked,is]
  cases picked row rest <;> simp [after]

private theorem cloned (v : alloc.vec.Vec Sym) (s : Slice Sym) :
    Gives (alloc.vec.Vec.extend_from_slice bald_elf_replace_elf.Symbol.Insts.CoreCloneClone v s) fun w => w.val = v.val ++ s.val := by
  intro w ran
  by_cases room : v.val.length + s.val.length ≤ Std.Usize.max
  · obtain ⟨u,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec bald_elf_replace_elf.Symbol.Insts.CoreCloneClone v s
      (fun _ _ => rfl) room)
    rw [ran] at run
    obtain rfl : w = u := by simpa using run
    exact is
  · unfold alloc.vec.Vec.extend_from_slice at ran
    split at ran
    · rename_i h; exact absurd h room
    · simp at ran

private theorem same_value {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem same_error {α : Type} (e : String) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame String)
      (core.result.Result.Err e) = ok (core.result.Result.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

section
variable {T : Type} (fn : core.ops.function.Fn T (Sym × Bool) (Answer (Option Sym))) (keep : T) (global : Bool)
  (row : Sym → Answer (Option Sym)) (symbols : Slice Sym)

/-- One row at a time. -/
private theorem alone (asks : ∀ s ∈ symbols.val, fn.call keep (s,global) = ok (row s)) (spare : Std.Usize)
    (rows : alloc.vec.Vec Sym) (none_ : rows.val = []) :
    Gives (retained.retained_loop0 fn ⟨symbols,0⟩ symbols global spare keep rows) fun r => plain r = picked row symbols.val := by
  unfold retained.retained_loop0
  refine Gives.loops (fun x : core.slice.iter.Iter Sym × alloc.vec.Vec Sym => x.1.slice = symbols ∧
    picked row symbols.val = after x.2.val (picked row (symbols.val.drop x.1.i))) ?_ ⟨rfl,?_⟩
  · rintro ⟨it,rows⟩ ⟨same,sofar⟩
    dsimp only at same sofar ⊢
    unfold retained.retained_loop0.body
    refine Gives.step fun ⟨o,it'⟩ next => ?_
    have ⟨slice,stop,more⟩ := PartialLoop.next_element _ next
    dsimp only at slice stop more
    cases o with
    | none =>
      have ⟨end_,_⟩ := stop rfl
      rw [same] at end_
      rw [List.drop_eq_nil_of_le end_] at sofar
      dsimp only
      refine Gives.step fun cap _ => ?_
      refine Gives.step fun room _ => ?_
      split
      · refine Gives.step fun _ _ => Gives.step fun fresh made => Gives.ret ?_
        have := cloned _ _ _ made
        simp only [plain,sofar,picked,after,List.append_nil]
        rw [show fresh.val = _ from this]
        simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.deref]
      · refine Gives.ret ?_
        simp [plain,sofar,picked,after]
    | some s =>
      obtain ⟨at_,step⟩ := more s rfl
      rw [same] at at_
      have here := List.mem_of_getElem? at_
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
      rw [List.drop_eq_getElem_cons lt,is] at sofar
      show Gives (fn.call keep (s,global) >>= _) _
      rw [Straight.pass (asks s here)]
      cases ask : row s with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        refine Gives.step fun r made => Gives.ret ?_
        have : r = .Err e := by simpa using made.symm.trans (same_error e)
        simp [this,plain,sofar,picked,ask,after]
      | Ok now =>
        rw [picked_step ask,← step] at sofar
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        cases now with
        | none => exact Gives.ret ⟨slice.trans same,by simpa using sofar⟩
        | some kept =>
          dsimp only
          refine Gives.step fun cap _ => ?_
          refine Gives.step fun grown grew => ?_
          have : grown = rows := by
            split at grew
            · obtain ⟨_,_,grew⟩ := PartialLoop.bound grew
              obtain ⟨_,_,grew⟩ := PartialLoop.bound grew
              obtain ⟨_,_,grew⟩ := PartialLoop.bound grew
              simpa [alloc.vec.Vec.reserve_exact] using grew.symm
            · simpa using grew.symm
          subst this
          refine Gives.step fun w push => Gives.ret ⟨slice.trans same,?_⟩
          have := PartialLoop.pushed _ push
          dsimp only
          rw [this,sofar]; rfl
  · simp only [none_,List.drop_zero]
    cases picked row symbols.val <;> simp [after]

/-- Several threads, each with its share of the rows. -/
def turned : Answer (Option Sym) → Option (Answer Sym)
  | .Ok none => none
  | .Ok (some x) => some (.Ok x)
  | .Err e => some (.Err e)

/-- What `collect` makes of results: all values, or the first error. -/
def gathered {α : Type} : List (Answer α) → List α × Option String
  | [] => ([],none)
  | .Ok x :: rest => (x :: (gathered rest).1,(gathered rest).2)
  | .Err e :: _ => ([],some e)

private theorem walked {I α : Type} {it : Iterator I (Answer α)} {i : I} {xs : List (Answer α)} (h : it.Yields i xs)
    {body : I × List α → Result (ControlFlow (I × List α) (List α × Option String))}
    (ends : ∀ i j l, it.next i = ok (none,j) → body (i,l) = ok (done (l,none)))
    (good : ∀ i j l x, it.next i = ok (some (.Ok x),j) → body (i,l) = ok (cont (j,l ++ [x])))
    (bad : ∀ i j l e, it.next i = ok (some (.Err e),j) → body (i,l) = ok (done (l,some e))) :
    ∀ l : List α, loop body (i,l) = ok (l ++ (gathered xs).1,(gathered xs).2) := by
  induction h with
  | nil stop => intro l; rw [loop.eq_def,ends _ _ _ stop]; simp [gathered]
  | @cons s t x xs step _ ih =>
    intro l
    rw [loop.eq_def]
    cases x with
    | Ok x => simp only [good _ _ _ _ step,bind_ok,gathered]; rw [ih]; simp
    | Err e => simp [bad _ _ _ _ step,gathered]

private theorem listed {α : Type} (l : List α) :
    ({ next := fun xs => ok (xs.head?,xs.tail) } : Iterator (List α) α).Yields l l := by
  induction l with
  | nil => exact .nil (t := []) rfl
  | cons x l ih => exact .cons rfl ih

/-- Collecting results into a vector, if it returns. -/
private theorem collected {I α : Type} {it : Iterator I (Answer α)} {i : I} {xs : List (Answer α)} (h : it.Yields i xs) :
    Gives (core.iter.traits.iterator.Iterator.collect.default it
      (core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult String (core.iter.traits.collect.FromIteratorVec α)) i)
      fun r => match r, (gathered xs).2 with
        | .Ok v, none => v.val = (gathered xs).1
        | .Err e, some e' => e = e'
        | _, _ => False := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok]
  refine Gives.step fun r run => ?_
  have := (walked h (by intro i j l n; simp [n]) (by intro i j l x n; simp [n]) (by intro i j l e n; simp [n]) []).symm.trans run
  obtain rfl : ((gathered xs).1,(gathered xs).2) = r := by simpa using this
  dsimp only
  cases stop : (gathered xs).2 with
  | some e => exact Gives.ret rfl
  | none =>
    refine Gives.step fun v made => Gives.ret ?_
    simp only [alloc.vec.FromIteratorVec.from_iter,bind_ok] at made
    rw [(listed _).contents] at made
    simp only [bind_ok,List.reverse_nil,List.nil_append] at made
    split at made
    · have := show _ = v by simpa using made
      rw [← this]; simp
    · simp at made

private theorem gathered_turned (row : Sym → Answer (Option Sym)) (xs : List Sym) :
    picked row xs = match (gathered (xs.filterMap fun s => turned (row s))).2 with
      | none => .Ok (gathered (xs.filterMap fun s => turned (row s))).1
      | some e => .Err e := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [picked,ih,List.filterMap_cons]
    generalize xs.filterMap (fun s => turned (row s)) = rest
    rcases row x with (_ | y) | e
    · simp only [turned]
      rcases gathered rest with ⟨l,_ | e⟩ <;> rfl
    · simp only [turned,gathered]
      rcases gathered rest with ⟨l,_ | e⟩ <;> rfl
    · simp only [turned,gathered]

/-- One thread's share. -/
private theorem share (part : Slice Sym) (asks : ∀ s ∈ part.val, fn.call keep (s,global) = ok (row s)) :
    Gives ((retained.retained.closure.Insts.CoreOpsFunctionFnTupleShared5SliceSymbolResultVecSymbolString fn).call
      (keep,global) part) fun r => plain r = picked row part.val := by
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice part 0).filterMap
    (retained.retained.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6SymbolOptionResultSymbolString fn) (keep,global)
    (fun s => turned (row s)) (by
      intro s here
      refine (Straight.pass (asks s (by simpa using here)) _).trans ?_
      rcases row s with (_ | y) | e <;> simp [core.result.ResultOptionE.transpose,turned])
  rw [List.drop_zero] at yields
  refine Gives.step (m := core.slice.Slice.iter part) fun it start => ?_
  obtain rfl : (⟨part,0⟩ : core.slice.iter.Iter Sym) = it := by simpa [core.slice.Slice.iter] using start
  refine Gives.step fun fm start => ?_
  obtain rfl : _ = fm := by simpa [core.iter.traits.iterator.Iterator.filter_map.default] using start
  refine Gives.imp (collected yields) fun r is => ?_
  rw [gathered_turned]
  cases r <;> cases stop : (gathered (part.val.filterMap fun s => turned (row s))).2 <;> simp_all [plain]

private theorem joined {F : Slice Sym → Result (Answer (alloc.vec.Vec Sym))} : ∀ {parts : List (Slice Sym)}
    {shares : List (Answer (alloc.vec.Vec Sym))}, each F parts = ok shares →
    (∀ p ∈ parts, Gives (F p) fun r => plain r = picked row p.val) →
    picked row (parts.map (·.val)).flatten = match (gathered shares).2 with
      | none => .Ok ((gathered shares).1.map (·.val)).flatten
      | some e => .Err e
  | [], shares, ran, _ => by
    obtain rfl : [] = shares := by simpa [each] using ran
    rfl
  | p :: parts, shares, ran, right => by
    unfold each at ran
    obtain ⟨r,first,ran⟩ := PartialLoop.bound ran
    obtain ⟨rest,others,ran⟩ := PartialLoop.bound ran
    obtain rfl : r :: rest = shares := by simpa using ran
    have now := right p (by simp) r first
    have more := joined others fun q hq => right q (by simp [hq])
    simp only [List.map_cons,List.flatten_cons]
    rw [picked_append,← now,more]
    cases r with
    | Err e => rfl
    | Ok v => simp only [plain,gathered]; split <;> simp_all [after]

private theorem in_order (vs : Slice (alloc.vec.Vec Sym)) (rows : alloc.vec.Vec Sym) :
    Gives (retained.retained_loop2 ⟨vs,0⟩ rows) fun w => w.val = rows.val ++ (vs.val.map (·.val)).flatten := by
  unfold retained.retained_loop2
  refine Gives.loops (fun x : core.slice.iter.Iter (alloc.vec.Vec Sym) × alloc.vec.Vec Sym => x.1.slice = vs ∧
    x.2.val ++ ((vs.val.drop x.1.i).map (·.val)).flatten = rows.val ++ (vs.val.map (·.val)).flatten) ?_ ⟨rfl,by simp⟩
  rintro ⟨it,out⟩ ⟨same,sofar⟩
  dsimp only at same sofar ⊢
  unfold retained.retained_loop2.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  have ⟨slice,stop,more⟩ := PartialLoop.next_element _ next
  dsimp only at slice stop more
  cases o with
  | none =>
    have ⟨end_,_⟩ := stop rfl
    rw [same] at end_
    rw [List.drop_eq_nil_of_le end_] at sofar
    exact Gives.ret (by simpa using sofar)
  | some v =>
    obtain ⟨at_,step⟩ := more v rfl
    rw [same] at at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    rw [List.drop_eq_getElem_cons lt,is] at sofar
    refine Gives.step fun w add => Gives.ret ⟨slice.trans same,?_⟩
    have := show w.val = _ from cloned _ _ _ add
    dsimp only
    rw [this,← sofar,step]
    simp [alloc.vec.Vec.deref]

private theorem appended {I : Type} {it : Iterator I (Slice Sym)} {i : I} {xs : List (Slice Sym)} (h : it.Yields i xs) (par : Par)
    (pool : Option rayon_core.thread_pool.ThreadPool) : ∀ rows : alloc.vec.Vec Sym,
    Gives (bald_parallel_write.append_runs bald_elf_replace_elf.Symbol.Insts.CoreMarkerCopy it par pool rows i)
      fun w => w.val = rows.val ++ (xs.map (·.val)).flatten := by
  unfold bald_parallel_write.append_runs
  induction h with
  | nil stop =>
    intro rows
    rw [loop.eq_def]
    refine Gives.step fun r ran => ?_
    simp only [stop,bind_ok,uncurry] at ran
    obtain rfl : _ = r := by simpa using ran
    exact Gives.ret (by simp)
  | cons step _ ih =>
    intro rows
    rw [loop.eq_def]
    refine Gives.step fun r ran => ?_
    simp only [step,bind_ok,uncurry] at ran
    obtain ⟨w,add,ran⟩ := PartialLoop.bound ran
    obtain rfl : _ = r := by simpa using ran
    refine Gives.imp (ih w) fun u is => ?_
    rw [is,show w.val = _ from cloned _ _ _ add]
    simp

/-- **A relink keeps the rows that `keep` keeps, as it returns them and in their order, or refuses for the first row
that it refuses.** This holds for any number of threads and however they divide the table. `keep` must return for each
row, and may not depend on when it is asked. -/
theorem kept_rows (asks : ∀ s ∈ symbols.val, fn.call keep (s,global) = ok (row s)) (par : Par) (spare : Std.Usize) :
    Gives (retained.retained fn par symbols global spare keep) fun r => plain r = picked row symbols.val := by
  have alone' : ∀ rows : alloc.vec.Vec Sym, rows.val = [] →
      Gives (retained.retained_loop1 fn ⟨symbols,0⟩ symbols global spare keep rows) fun r => plain r = picked row symbols.val :=
    fun rows none_ => alone fn keep global row symbols asks spare rows none_
  unfold retained.retained
  refine Gives.step fun n size => ?_
  have pos : 0 < n.val := by
    obtain ⟨m,run,is⟩ := Straight.sizeOne 13#i32 (by decide)
    have : retained.retained.CHUNK = ok m := by unfold retained.retained.CHUNK; exact run
    rw [size] at this
    obtain rfl : n = m := by simpa using this
    rw [is]; exact Nat.two_pow_pos _
  split
  · refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun it start => ?_
    obtain rfl : (⟨symbols,0⟩ : core.slice.iter.Iter Sym) = it := by
        simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using start
    exact alone fn keep global row symbols asks spare _ rfl
  · refine Gives.step fun threads _ => ?_
    split
    · refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun it start => ?_
      obtain rfl : (⟨symbols,0⟩ : core.slice.iter.Iter Sym) = it := by
        simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using start
      exact alone' _ rfl
    · rw [ParLaws.chunks_ok par symbols pos]
      refine Gives.step fun c cut => ?_
      obtain rfl : _ = c := by simpa using cut
      refine Gives.step fun m made => ?_
      obtain rfl : _ = m := by simpa [rayon.iter.ParallelIterator.map.default] using made
      refine Gives.step fun shares ran => ?_
      have each_ := ParLaws.collect_map (ParLaws.gives_chunks par symbols n) _ _ ran
      have all_ := joined row each_ fun p hp => share fn keep global row p fun s hs => asks s (by
        rw [← ParLaws.pieces_flatten n.val pos symbols]
        exact List.mem_flatten_of_mem (List.mem_map_of_mem hp) hs)
      rw [ParLaws.pieces_flatten n.val pos symbols] at all_
      refine Gives.step fun ii start => ?_
      obtain rfl := same_value start
      refine Gives.step fun r gather => ?_
      have got := collected (core.iter.traits.iterator.Iterator.Yields.ofVec shares) r gather
      rw [all_]
      cases r with
      | Err e =>
        cases stop : (gathered shares.val).2 with
        | none => simp [stop] at got
        | some e' =>
          simp only [stop] at got
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          intro r made
          have : r = .Err e := by simpa using made.symm.trans (same_error e)
          rw [this,got]; rfl
      | Ok vs =>
        cases stop : (gathered shares.val).2 with
        | some e => simp [stop] at got
        | none =>
          simp only [stop] at got
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          refine Gives.step fun it start => ?_
          obtain rfl : (⟨vs.deref,0⟩ : core.slice.iter.Iter (alloc.vec.Vec Sym)) = it := by simpa [core.slice.Slice.iter,alloc.vec.IntoIteratorSharedVec.into_iter] using start
          refine Gives.step fun _ _ => Gives.step fun total _ => Gives.step fun _ _ => ?_
          split
          · refine Gives.step fun it start => ?_
            obtain rfl : (⟨vs.deref,0⟩ : core.slice.iter.Iter (alloc.vec.Vec Sym)) = it := by simpa [core.slice.Slice.iter,alloc.vec.IntoIteratorSharedVec.into_iter] using start
            refine Gives.step fun rows add => Gives.ret ?_
            simp only [plain]
            rw [show rows.val = _ from in_order _ _ _ add]
            simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.deref,got]
          · refine Gives.step fun it start => ?_
            obtain rfl : (⟨vs.deref,0⟩ : core.slice.iter.Iter (alloc.vec.Vec Sym)) = it := by simpa [core.slice.Slice.iter,alloc.vec.IntoIteratorSharedVec.into_iter] using start
            refine Gives.step fun runs start => ?_
            obtain rfl : _ = runs := by simpa [core.iter.traits.iterator.Iterator.map.default] using start
            refine Gives.step fun rows add => Gives.ret ?_
            have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice vs.deref 0).map
              (P.Insts.CoreOpsFunctionFnMutTupleShared0VecShared0Slice Sym alloc.alloc.Global)
              (alloc.vec.Vec.as_slice alloc.alloc.Global) alloc.vec.Vec.deref (fun _ _ => by
                simp [P.Insts.CoreOpsFunctionFnMutTupleShared0VecShared0Slice.call_mut,alloc.vec.Vec.as_slice])
            simp only [plain]
            rw [show rows.val = _ from appended yields _ _ _ _ add]
            simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.deref,got,Function.comp_def]
end

#print axioms kept_rows
end KeptRows
