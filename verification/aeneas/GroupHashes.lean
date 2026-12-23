import InputParse
import ParLaws
import ParseLoops

/-! Each row of the global table holds the length and the hashes of the name
of its symbol, also when threads share the work. -/
open Aeneas Aeneas.Std Result ParseRun bald_par
namespace bald_input_parse
open bald_input_parse_groups
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_input_facts.member (GsymMeta)
open bald_elf_abi (Sym)

/-- The row for a name at `off`. -/
def Hashed (keys : bald_input_name.NameHashKeys (σ := σ)) (names : Slice Std.U8) (off : Std.U32) (m : GsymMeta) : Prop :=
  ∃ n, bald_input_name.c_str_hash2 keys names off = ok (n,m.h,m.c) ∧ m.len.val = n.val.length % 2^32

theorem global_row_ok {keys} {names : Slice Std.U8} {x : Sym} {m} (h : global_row (σ := σ) keys names x = ok m) :
    Hashed keys names x.st_name m := by
  unfold global_row at h
  peel h with r hash
  obtain ⟨n,a,b⟩ := r
  peel h with i1 cast
  peel h with i2 wide
  peel h with i3 flags
  cases same h
  refine ⟨n,hash,?_⟩
  rw [← same cast,UScalar.cast_val_eq]
  rfl

theorem hash_loop_ok {keys} {names : Slice Std.U8} {globals : Slice Sym} {it rows out} (at_ : Before globals 0 it)
    (h : hash_run_loop (σ := σ) it keys names rows = ok out) :
    out.val.length = rows.val.length ∧ ∀ (i : Nat) (x : Sym), globals.val[i]? = some x → ∃ m, out.val[i]? = some m ∧ Hashed keys names x.st_name m := by
  refine loop_ok (Inv := fun (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Sym) × Slice GsymMeta) =>
      ∃ k ≤ globals.val.length, Before globals k x.1 ∧ x.2.val.length = rows.val.length ∧
        ∀ i < k, ∀ s : Sym, globals.val[i]? = some s → ∃ m, x.2.val[i]? = some m ∧ Hashed keys names s.st_name m)
    (left := fun x => globals.val.length - x.1.count.val)
    (Post := fun out => out.val.length = rows.val.length ∧
      ∀ (i : Nat) (s : Sym), globals.val[i]? = some s → ∃ m, out.val[i]? = some m ∧ Hashed keys names s.st_name m)
    ?_ ?_ _ _ ⟨0,Nat.zero_le _,at_,rfl,fun i lt => absurd lt (Nat.not_lt_zero i)⟩ h
  · rintro ⟨it,rs⟩ y ⟨k,le,here,size,inv⟩ step
    simp only [hash_run_loop.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,s,rfl,pos,this,there⟩ := next_ok here next
    · simp at step
    peel step with m row
    peel step with rs' wrote
    cases same step
    have lt := (List.getElem?_eq_some_iff.mp this).1
    have new := slot_ok wrote
    refine ⟨⟨k+1,lt,there,by dsimp only at *; rw [new.2,List.length_set,size],fun j small s' get => ?_⟩,?_⟩
    · dsimp only at *
      rw [new.2,put new.1]
      by_cases e : i.val = j
      · rw [← e,pos,this] at get
        cases get
        exact ⟨m,by simp [e],global_row_ok row⟩
      · obtain ⟨m',get',is⟩ := inv j (by omega) s' get
        exact ⟨m',by simp [e,get'],is⟩
    · have a := here.2
      have b := there.2
      dsimp only at *
      omega
  · rintro ⟨it,rs⟩ z ⟨k,le,here,size,inv⟩ step
    simp only [hash_run_loop.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,done⟩ | ⟨i,s,rfl,pos,this,there⟩ := next_ok here next
    · cases same step
      exact ⟨size,fun i s get => inv i (by have := (List.getElem?_eq_some_iff.mp get).1; omega) s get⟩
    · peel step with m row
      peel step with rs' wrote
      simp at step

/-- A slice up to its own length is the whole slice. -/
theorem whole_ok {T : Type} {s t : Slice T} {n : Std.Usize} {back} (size : n.val = s.val.length)
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := n } = ok (t,back)) :
    t = s ∧ ∀ u : Slice T, u.val.length = s.val.length → back u = u := by
  obtain ⟨⟨a,b⟩,run,val,_,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨n⟩ s (by change n.val ≤ s.val.length; omega))
  have eq : (a,b) = (t,back) := same (run.symm.trans h)
  cases eq
  refine ⟨Slice.ext _ _ ?_,fun u len => Slice.ext _ _ ?_⟩
  · simp only at val
    rw [val]; simp [List.slice,← size]
  · rw [put u]
    simp [List.setSlice!,len]

theorem hash_run_ok {keys} {names : Slice Std.U8} {globals : Slice Sym} {rows out} (size : rows.val.length = globals.val.length)
    (h : hash_run (σ := σ) keys names globals rows = ok out) :
    out.val.length = rows.val.length ∧ List.Forall₂ (fun x m => Hashed keys names (Sym.st_name x) m) globals.val out.val := by
  unfold hash_run at h
  dsimp only at h
  peel h with r cut
  obtain ⟨part,back⟩ := r
  peel h with i1 iter
  peel h with it enum
  peel h with done loop
  cases same h
  obtain ⟨rfl,keep⟩ := whole_ok (by simp [size]) cut
  have at_ : Before globals 0 it := by
    cases same iter
    cases same enum
    exact ⟨rfl,rfl⟩
  obtain ⟨len,each_⟩ := hash_loop_ok at_ loop
  rw [keep done len]
  refine ⟨len,List.forall₂_iff_get.mpr ⟨by omega,fun i a b => ?_⟩⟩
  obtain ⟨m,get,is⟩ := each_ i _ (List.getElem?_eq_getElem a)
  rw [List.getElem?_eq_getElem b] at get
  cases get
  exact is

theorem each_run {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys →
    List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], _, h => by cases same h; exact .nil
  | x :: xs, _, h => by
    unfold each at h
    peel h with y first
    peel h with ys rest
    cases same h
    exact .cons first (each_run rest)

/-- Pieces of equal lengths, each with related entries, make related lists. -/
theorem joined {A B : Type} {R : B → A → Prop} : ∀ {rs : List (Slice A)} {gs : List (Slice B)} {ys : List (Slice A)},
    rs.map (·.val.length) = gs.map (·.val.length) →
    List.Forall₂ (fun (x : Slice A × Slice B) y => x.1.val.length = x.2.val.length → List.Forall₂ R x.2.val y.val) (rs.zip gs) ys →
    List.Forall₂ R (gs.map (·.val)).flatten (ys.map (·.val)).flatten
  | [], [], _, _, h => by cases h; exact .nil
  | r :: rs, g :: gs, _, size, h => by
    simp only [List.map_cons,List.cons.injEq] at size
    cases h with
    | cons first rest => exact List.rel_append (first size.1) (joined size.2 rest)
  | [], _ :: _, _, size, _ => by simp at size
  | _ :: _, [], _, size, _ => by simp at size

theorem hashed_rows {par keys} {names : Slice Std.U8} {globals : Slice Sym} {rows out} (size : rows.val.length = globals.val.length)
    (h : hash_globals (σ := σ) par keys names globals rows = ok out) :
    List.Forall₂ (fun x m => Hashed keys names (Sym.st_name x) m) globals.val out.val := by
  unfold hash_globals at h
  dsimp only at h
  split at h
  · exact (hash_run_ok size h).2
  · peel h with r a
    obtain ⟨cm,back⟩ := r
    peel h with c b
    peel h with z zipped
    obtain ⟨z,unzip⟩ := z
    peel h with z1 ran
    cases same h
    have pos : 0 < hash_globals.RUN.val := by simp [hash_globals.RUN]
    cases same ((ParLaws.chunks_mut_ok par rows pos).symm.trans a)
    cases same ((ParLaws.chunks_ok par globals pos).symm.trans b)
    obtain ⟨_,zip_⟩ := ParLaws.zip_ok (out := inferInstance) (z := (⟨par,globals,hash_globals.RUN⟩ : rayon.slice.chunks.Chunks Sym))
      (into := .Blanket (rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Sym))
      (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice GsymMeta)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Sym)
      (fun _ => ⟨par,globals,hash_globals.RUN⟩) (ParLaws.gives_chunks_mut par rows hash_globals.RUN) fun _ => rfl
    cases same (zip_.symm.trans zipped)
    obtain ⟨items_,drives,all_⟩ := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice GsymMeta)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Sym)
      (ParLaws.gives_chunks_mut par rows hash_globals.RUN) (ParLaws.gives_chunks par globals hash_globals.RUN)
    unfold rayon.iter.ParallelIterator.for_each.default at ran
    replace ran := bind_ok.mp ran
    obtain ⟨items,drive,ran⟩ := ran
    cases same (drives.symm.trans drive)
    replace ran := bind_ok.mp ran
    obtain ⟨outs,each_,put_⟩ := ran
    rw [all_] at each_
    replace put_ := bind_ok.mp put_
    obtain ⟨cm',store,put_⟩ := put_
    cases same put_
    have rows_ : cm'.slice.val = (outs.map (·.val)).flatten := by
      change (if h : outs.map (·.val.length) = (pieces hash_globals.RUN.val rows).map (·.val.length) ∧
          (outs.map (·.val)).flatten.length = rows.val.length then
        ok (⟨par,.from (outs.map (·.val)).flatten (h.2 ▸ rows.property),hash_globals.RUN⟩ : rayon.slice.chunks.ChunksMut GsymMeta)
        else fail .panic) = _ at store
      split at store
      · cases same store; simp
      · simp at store
    have sizes : (pieces hash_globals.RUN.val rows).map (·.val.length) = (pieces hash_globals.RUN.val globals).map (·.val.length) := by
      apply List.ext_getElem
      · simp [ParLaws.pieces_length,size]
      · intro i a b
        simp only [List.length_map] at a b
        simp only [List.getElem_map,ParLaws.pieces_get _ _ i a,ParLaws.pieces_get _ _ i b,List.length_take,List.length_drop,size]
    have all := joined (R := fun x m => Hashed keys names (Sym.st_name x) m) sizes
      ((each_run each_).imp fun x y run size => (hash_run_ok size run).2)
    rw [ParLaws.pieces_flatten _ pos] at all
    show List.Forall₂ _ _ cm'.slice.val
    rw [rows_]
    exact all

#print axioms hashed_rows
end bald_input_parse
