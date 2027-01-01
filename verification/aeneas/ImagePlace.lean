import InputCacheWriter
import CacheBytes

/-! Where a cache file keeps the tables of each input: one after the other, none on another. -/
open Aeneas Aeneas.Std Result
namespace ImagePlace
open CacheImage CacheFields CacheWrites CacheBytes bald_input_cache_writer bald_input_cache_writer.bald_input_cache_image
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

abbrev Record (σ : Type) [Foreign σ] := bald_input_cache_records.Record (σ := σ)

/-- The tables of `r` are one after the other from `p` on, and the next ones start at `e`. A symbol has `symbol` bytes. -/
structure Laid {T : Type} (symbol p : Nat) (r : Record σ) (row : Row T) (e : Nat) : Prop where
  «meta» : row.meta.val = p
  sig : row.sig.val = row.meta.val + r.meta.val.length * symbol
  seclens : row.seclens.val = row.sig.val + r.sig.val.length * symbol
  gc : row.gc.val = up (row.seclens.val + r.seclens.val.length * 4)
  mergescan : row.mergescan.val = up (row.gc.val + row.gc_len.val)
  patch : row.patch.val = up (row.mergescan.val + row.mergescan_len.val)
  next : e = up (row.patch.val + row.patch_len.val)

theorem take_ok {p n o e : Std.Usize} (run : take p n = ok (some o,e)) : o = p ∧ e.val = p.val + n.val := by
  unfold take at run
  cases s : Std.Usize.checked_add p n with
  | none => simp [lift,s,core.option.FromResidual.from_residual] at run
  | some m =>
    obtain ⟨rfl,rfl⟩ : p = o ∧ m = e := by simpa [lift,s] using run
    exact ⟨rfl,sum_exact s⟩
theorem align_ok {p e : Std.Usize} (run : align p = ok (.Ok (),e)) : e.val = up p.val := by
  unfold align at run
  cases s : Std.Usize.checked_next_multiple_of p 8#usize with
  | none => simp [lift,s,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some m =>
    obtain rfl : m = e := by simpa [lift,s,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch] using run
    exact next_exact s

/-- A run through `?` whose state goes on. -/
theorem through {α β γ δ : Type} {x : Result (Option α × β)} {K : Option α × β → Result (Option γ × δ)} {y : γ} {z : δ}
    (run : (x >>= K) = ok (some y,z)) (stop : ∀ s, ∃ z, K (none,s) = ok (none,z)) : ∃ v s, x = ok (some v,s) ∧ K (some v,s) = ok (some y,z) := by
  obtain ⟨⟨o,s⟩,here,run⟩ := bound run
  cases o with
  | none => obtain ⟨z,no⟩ := stop s; rw [no] at run; simp at run
  | some v => exact ⟨v,s,here,run⟩
/-- The same through `.ok()?`. -/
theorem through_ok {α ε β γ δ : Type} {x : Result (core.result.Result α ε × β)} {K : core.result.Result α ε × β → Result (Option γ × δ)} {y : γ} {z : δ}
    (run : (x >>= K) = ok (some y,z)) (stop : ∀ f s, ∃ z, K (.Err f,s) = ok (none,z)) : ∃ v s, x = ok (.Ok v,s) ∧ K (.Ok v,s) = ok (some y,z) := by
  obtain ⟨⟨o,s⟩,here,run⟩ := bound run
  cases o with
  | Err f => obtain ⟨z,no⟩ := stop f s; rw [no] at run; simp at run
  | Ok v => exact ⟨v,s,here,run⟩

variable [Calls σ]

/-- What `size_of_val` says of a slice: symbols have `symbol` bytes, and section lengths four. -/
structure Measures (σ : Type) [Foreign σ] [Calls σ] (symbol : Nat) : Prop where
  symbols : ∀ s : Slice bald_input_facts.member.GsymMeta, ∃ n, core.mem.size_of_val (σ := σ) s = ok n ∧ n.val = s.val.length * symbol
  lengths : ∀ s : Slice (bald_input_types.SectionNameLength (σ := σ)), ∃ n, core.mem.size_of_val (σ := σ) s = ok n ∧ n.val = s.val.length * 4

theorem row_placed {T : Type} {symbol : Nat} (sizes : Measures σ symbol) {r : Record σ} {len : Encoded T} {row : Row T} {p e : Std.Usize} (run : place_row (σ := σ) r len p = ok (some row,e)) :
    Laid symbol p.val r row e.val := by
  obtain ⟨n1,c1,v1⟩ := sizes.symbols r.meta
  obtain ⟨n2,c2,v2⟩ := sizes.symbols r.sig
  obtain ⟨n3,c3,v3⟩ := sizes.lengths r.seclens
  unfold place_row at run
  simp only [c1,bind_ok,bind_tc_ok] at run
  obtain ⟨_,p1,h1,run1⟩ := through run (fun _ => ⟨_,by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  obtain ⟨rfl,t1⟩ := take_ok h1
  simp only [uncurry,some_try,c2,bind_ok,bind_tc_ok] at run1
  obtain ⟨_,p2,h2,run2⟩ := through run1 (fun _ => ⟨_,by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  obtain ⟨rfl,t2⟩ := take_ok h2
  simp only [uncurry,some_try,c3,bind_ok,bind_tc_ok] at run2
  obtain ⟨_,p3,h3,run3⟩ := through run2 (fun _ => ⟨_,by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  obtain ⟨rfl,t3⟩ := take_ok h3
  simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run3
  obtain ⟨_,p4,h4,run4⟩ := through_ok run3 (fun _ _ => ⟨_,by simp only [uncurry,core.result.Result.ok,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  have t4 := align_ok h4
  simp only [uncurry,core.result.Result.ok,some_try,bind_ok,bind_tc_ok] at run4
  obtain ⟨_,p5,h5,run5⟩ := through run4 (fun _ => ⟨_,by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  obtain ⟨rfl,t5⟩ := take_ok h5
  simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run5
  obtain ⟨_,p6,h6,run6⟩ := through_ok run5 (fun _ _ => ⟨_,by simp only [uncurry,core.result.Result.ok,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  have t6 := align_ok h6
  simp only [uncurry,core.result.Result.ok,some_try,bind_ok,bind_tc_ok] at run6
  obtain ⟨_,p7,h7,run7⟩ := through run6 (fun _ => ⟨_,by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  obtain ⟨rfl,t7⟩ := take_ok h7
  simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run7
  obtain ⟨_,p8,h8,run8⟩ := through_ok run7 (fun _ _ => ⟨_,by simp only [uncurry,core.result.Result.ok,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  have t8 := align_ok h8
  simp only [uncurry,core.result.Result.ok,some_try,bind_ok,bind_tc_ok] at run8
  obtain ⟨_,p9,h9,run9⟩ := through run8 (fun _ => ⟨_,by simp only [uncurry,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  obtain ⟨rfl,t9⟩ := take_ok h9
  simp only [uncurry,some_try,bind_ok,bind_tc_ok] at run9
  obtain ⟨_,p10,h10,run10⟩ := through_ok run9 (fun _ _ => ⟨_,by simp only [uncurry,core.result.Result.ok,none_try,bind_ok,bind_tc_ok,none_out]; rfl⟩)
  have t10 := align_ok h10
  simp only [uncurry,core.result.Result.ok,some_try,bind_ok,bind_tc_ok] at run10
  simp only [Result.ok.injEq,Prod.mk.injEq,Option.some.injEq] at run10
  obtain ⟨rfl,rfl⟩ := run10
  exact ⟨rfl,by rw [t1,v1],by rw [t2,v2],by rw [t4,t3,v3],by rw [t6,t5],by rw [t8,t7],by rw [t10,t9]⟩

/-- Where the paths of `l` end that start at `p`. -/
def pathsEnd (p : Nat) (l : List (Record σ)) : Nat := p + (l.map fun r => (Slice.val r.path).length).sum

omit [Calls σ] in
theorem paths_behind {i : core.slice.iter.Iter (Record σ)} {l : List (Record σ)} (items : (core.iter.traits.iterator.IteratorSliceIter (Record σ)).Yields i l) :
    ∀ {p q : Std.Usize}, behind_paths_loop i p = ok (some q) → q.val = up (pathsEnd p.val l) := by
  induction items with
  | nil stop =>
    intro p q run
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    rw [behind_paths_loop,loop.eq_1] at run
    unfold behind_paths_loop.body at run
    simp only [stop,lift,uncurry,bind_ok,bind_tc_ok,Result.ok.injEq] at run
    simpa [pathsEnd] using next_exact run
  | @cons i j r l step _ ih =>
    intro p q run
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some r,j) := step
    have len : core.str.Str.len r.path = ok (Slice.len r.path) := rfl
    cases s : Std.Usize.checked_add p (Slice.len r.path) with
    | none =>
      rw [behind_paths_loop,loop.eq_1] at run
      unfold behind_paths_loop.body at run
      simp only [step,len,lift,s,uncurry,none_try,none_out,bind_ok,bind_tc_ok,Result.ok.injEq,reduceCtorEq] at run
    | some m =>
      rw [behind_paths_loop,round (y := (j,m)) (by dsimp only; unfold behind_paths_loop.body; simp only [step,len,lift,s,uncurry,some_try,bind_ok,bind_tc_ok])] at run
      have := ih run
      rw [this,sum_exact s]; simp [pathsEnd,Nat.add_assoc]

/-- Each row has what `one` gives, from a place to the next. -/
inductive Chain {T : Type} (one : Nat → Record σ → Row T → Nat → Prop) : Nat → List (Record σ) → List (Row T) → Nat → Prop
  | nil (p : Nat) : Chain one p [] [] p
  | cons {p m e : Nat} {r : Record σ} {s : Row T} {l : List (Record σ)} {k : List (Row T)} : one p r s m → Chain one m l k e → Chain one p (r :: l) (s :: k) e

omit [Foreign σ] [Calls σ] in
private theorem pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · obtain rfl := ok_injective run
    simp
  · simp at run

theorem rows_placed {T F : Type} {symbol : Nat} (sizes : Measures σ symbol) (fn : core.ops.function.FnMut F (Record σ) (Option (Encoded T))) {i : core.slice.iter.Iter (Record σ)} {l : List (Record σ)}
    (items : (core.iter.traits.iterator.IteratorSliceIter (Record σ)).Yields i l) : ∀ {f : F} {p e : Std.Usize} {rows out : alloc.vec.Vec (Row T)}, place_loop (σ := σ) fn i f p rows = ok (some (out,e)) →
      ∃ k, out.val = rows.val ++ k ∧ Chain (Laid symbol) p.val l k e.val := by
  induction items with
  | nil stop =>
    intro f p e rows out run
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    rw [place_loop,loop.eq_1] at run
    unfold place_loop.body at run
    simp only [stop,uncurry,bind_ok,bind_tc_ok,Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨[],by simp,.nil _⟩
  | @cons i j r l step _ ih =>
    intro f p e rows out run
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some r,j) := step
    rw [place_loop,loop.eq_1] at run
    obtain ⟨z,body,run⟩ := bound run
    dsimp only at body
    unfold place_loop.body at body
    simp only [step,uncurry,bind_ok,bind_tc_ok] at body
    obtain ⟨⟨o,f'⟩,call,body⟩ := bound body
    cases o with
    | none => simp only [uncurry,none_try,none_out,bind_ok,bind_tc_ok,Result.ok.injEq] at body; subst body; simp at run
    | some len =>
      simp only [uncurry,some_try,bind_ok,bind_tc_ok] at body
      obtain ⟨⟨o,m⟩,made,body⟩ := bound body
      cases o with
      | none => simp only [uncurry,none_try,none_out,bind_ok,bind_tc_ok,Result.ok.injEq] at body; subst body; simp at run
      | some row =>
        simp only [uncurry,some_try,bind_ok,bind_tc_ok] at body
        obtain ⟨v,push,body⟩ := bound body
        obtain rfl := ok_injective body
        have vv := pushed push
        obtain ⟨k,ov,chain⟩ := ih run
        exact ⟨row :: k,by rw [ov,vv]; simp,.cons (row_placed sizes made) chain⟩

/-- **Every record gets places for its tables.** They are behind all paths, those of one record after those of another. -/
theorem placed {T F : Type} {symbol : Nat} (sizes : Measures σ symbol) (fn : core.ops.function.FnMut F (Record σ) (Option (Encoded T))) {records : Slice (Record σ)} {f : F} {p e : Std.Usize}
    {rows : alloc.vec.Vec (Row T)} (run : place (σ := σ) fn records p f = ok (some (rows,e))) : Chain (Laid symbol) (up (pathsEnd p.val records.val)) records.val rows.val e.val := by
  have items : (core.iter.traits.iterator.IteratorSliceIter (Record σ)).Yields ⟨records,0⟩ records.val := by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice records 0
  unfold place at run
  obtain ⟨m,h1,run⟩ := was run (by simp only [none_out])
  have h1 : behind_paths_loop ⟨records,0⟩ p = ok (some m) := by simpa [behind_paths,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using h1
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok] at run
  obtain ⟨k,kv,chain⟩ := rows_placed sizes fn items run
  rw [paths_behind items h1] at chain
  have : rows.val = k := by simpa [alloc.vec.Vec.with_capacity] using kv
  rwa [this]

#print axioms placed
