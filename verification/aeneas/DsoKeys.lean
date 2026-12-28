import DsoRecords
import ParseLoops

/-! The list of the names that a library defines, as the parser collects it. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic.bald_dso_definitions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The names without a version, with their symbols. -/
def KeyListBuilder.names (b : KeyListBuilder) : List (List Std.U8 × Nat) := (b.keys.val.zip b.symbols.val).map fun r => (r.1.val,r.2.val)

/-- The names with a version, written out. -/
def KeyListBuilder.written (b : KeyListBuilder) : List (List Std.U8 × Nat) :=
  b.versioned.val.map fun (start,len,i) => ((b.bytes.val.drop start.val).take len.val,i.val)

/-- Each name has a symbol, and each versioned name is inside the text. -/
structure KeyListBuilder.Sound (b : KeyListBuilder) : Prop where
  paired : b.symbols.val.length = b.keys.val.length
  inside : ∀ v ∈ b.versioned.val, v.1.val + v.2.1.val ≤ b.bytes.val.length
  prefixes : b.pairs = true → List.Forall₂ (fun k v => List.IsPrefix k.val v.1) b.keys.val b.written

private theorem append_pair {ks : List (Slice Std.U8)} {vs : List (List Std.U8 × Nat)}
    (paired : List.Forall₂ (fun k v => List.IsPrefix k.val v.1) ks vs) (k : Slice Std.U8) (v : List Std.U8) (i : Nat) :
    List.Forall₂ (fun k v => List.IsPrefix k.val v.1) (ks ++ [k]) (vs ++ [(k.val ++ v,i)]) := by
  induction paired with
  | nil => exact .cons ⟨v,rfl⟩ .nil
  | cons h _ ih => exact .cons h ih

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← same h]; simp
  · exact (failed h).elim

theorem extended {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) :
    w.val = v.val ++ s.val := by
  by_cases room : v.val.length + s.val.length ≤ Std.Usize.max
  · obtain ⟨w',run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)
    rw [same (h.symm.trans run)]; exact is
  · unfold alloc.vec.Vec.extend_from_slice at h
    rw [dite_eq_right room] at h; exact (failed h).elim

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- What a definition adds to the list. -/
theorem push_ok {b b' : KeyListBuilder} {text : Slice Std.U8} {i : Std.Usize} {hidden : Bool} {version : Option (Slice Std.U8)}
    (run : b.push text i hidden version = ok b') (small : i.val < 2^32) (sound : b.Sound) :
    b'.Sound ∧ b'.later = b.later ∧ b'.names = b.names ++ (if hidden then [] else [(text.val,i.val)]) ∧
      b'.written = b.written ++ (version.elim [] fun v => [(text.val ++ 64#u8 :: v.val,i.val)]) := by
  have cut : (UScalar.cast .U32 i : Std.U32).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  unfold KeyListBuilder.push at run
  peel run with flag pair
  have pair : flag = (!hidden && version.isSome) := by
    cases hidden <;> cases version <;> cases same pair <;> rfl
  peel run with r first
  obtain ⟨v,v1⟩ := r
  have added : hidden = false → v.val = b.keys.val ++ [text] := by
    rintro rfl
    simp only [Bool.false_eq_true,ite_false] at first
    peel first with v2 one
    peel first with n is
    peel first with v3 two
    cases same first
    exact pushed one
  have first : v1.val.length = v.val.length ∧
      (v.val.zip v1.val).map (fun r => (r.1.val,r.2.val)) = b.names ++ (if hidden then [] else [(text.val,i.val)]) := by
    cases hidden with
    | true => cases same first; exact ⟨sound.paired,by simp [KeyListBuilder.names]⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at first
      peel first with v2 one
      peel first with n is
      peel first with v3 two
      cases same first
      cases same is
      have one := pushed one
      have two := pushed two
      refine ⟨by rw [one,two]; simp [sound.paired],?_⟩
      rw [one,two,List.zip_append sound.paired.symm]
      simp [KeyListBuilder.names,cut]
  cases version with
  | none =>
    cases same run
    exact ⟨⟨first.1,sound.inside,by simp [pair]⟩,rfl,first.2,by simp [KeyListBuilder.written]⟩
  | some version =>
    peel run with a add1
    peel run with c add2
    peel run with n is
    peel run with v2 three
    peel run with v3 four
    peel run with v4 five
    peel run with v5 six
    cases same run
    cases same is
    have three := pushed three
    have text_ : v5.val = b.bytes.val ++ (text.val ++ 64#u8 :: version.val) := by
      rw [extended six,pushed five,extended four]; simp
    have room : b.bytes.val.length + (text.val.length + 1 + version.val.length) ≤ Std.Usize.max := by
      have := v5.property; rw [text_] at this; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this
    have a_ : a.val = text.val.length + 1 := by
      first
        | exact plus add1
        | rw [← same add1,Std.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp; scalar_tac)
    have c_ : c.val = text.val.length + 1 + version.val.length := by
      first
        | rw [plus add2,a_]; rfl
        | rw [← same add2,Std.Usize.wrapping_add_val_eq,a_]; exact Nat.mod_eq_of_lt (by simp; scalar_tac)
    have old : ∀ x ∈ b.versioned.val, ((v5.val.drop x.1.val).take x.2.1.val) = (b.bytes.val.drop x.1.val).take x.2.1.val := by
      intro x mem
      have := sound.inside x mem
      rw [text_,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    have wrote : v2.val.map (fun (start,len,n) => ((v5.val.drop start.val).take len.val,n.val)) =
        b.written ++ [(text.val ++ 64#u8 :: version.val,i.val)] := by
      rw [three,List.map_append]
      congr 1
      · exact List.map_congr_left fun x mem => by
          show ((v5.val.drop x.1.val).take x.2.1.val,x.2.2.val) = _
          rw [old x mem]
      · have start : (alloc.vec.Vec.len b.bytes).val = b.bytes.val.length := by simp
        show [((v5.val.drop (alloc.vec.Vec.len b.bytes).val).take c.val,(UScalar.cast .U32 i : Std.U32).val)] = [(text.val ++ 64#u8 :: version.val,i.val)]
        rw [cut,start,text_,List.drop_left,c_,List.take_of_length_le (by simp; omega)]
    refine ⟨⟨first.1,?_,?_⟩,rfl,first.2,wrote⟩
    · intro x mem
      change x ∈ v2.val at mem
      change _ ≤ v5.val.length
      rw [three] at mem
      rw [text_,List.length_append]
      rcases List.mem_append.mp mem with mem | mem
      · have := sound.inside x mem; omega
      · obtain rfl := List.mem_singleton.mp mem
        simp [c_]; omega
    · intro matched
      change (b.pairs && flag) = true at matched
      rw [pair] at matched
      have ⟨pairs,showing⟩ : b.pairs = true ∧ hidden = false := by simpa using matched
      change List.Forall₂ (fun k v => List.IsPrefix k.val v.1) v.val
        (v2.val.map fun (start,len,n) => ((v5.val.drop start.val).take len.val,n.val))
      rw [wrote,added showing]
      exact append_pair (sound.prefixes pairs) _ _ _

/-! # Runs of symbols -/

def KeyListBuilder.alone (b : KeyListBuilder) : KeyListBuilder := .mk b.keys b.symbols b.versioned b.bytes (alloc.vec.Vec.new _) b.pairs

/-- The runs that a builder has queued, its own first. -/
def KeyListBuilder.runs (b : KeyListBuilder) : List KeyListBuilder := b.alone :: b.later.val

theorem popped {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o} (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    (o = none ∧ alloc.vec.Vec.val it = []) ∨ ∃ x, o = some x ∧ alloc.vec.Vec.val it = x :: alloc.vec.Vec.val it' := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · cases same h; exact .inl ⟨rfl,by assumption⟩
  · rename_i hd tl is
    cases same h; exact .inr ⟨hd,rfl,is.trans (congrArg (hd :: ·) (alloc.vec.Vec.from_val tl _).symm)⟩

theorem extend_ok {α : Type} {v w u : alloc.vec.Vec α} (h : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w = ok u) :
    u.val = v.val ++ w.val := by
  unfold alloc.vec.Vec.extend at h
  peel h with it start
  obtain rfl : w = it := same start
  refine loop_ok (fun x : alloc.vec.Vec α × alloc.vec.into_iter.IntoIter α => x.1.val ++ alloc.vec.Vec.val x.2 = v.val ++ w.val)
    (fun x => (alloc.vec.Vec.val x.2).length) (fun u => u.val = v.val ++ w.val) ?_ ?_ _ _ rfl h
  · rintro ⟨v1,it⟩ y inv step
    unfold alloc.vec.Vec.extendStep at step
    peel step with r next
    obtain ⟨o,rest⟩ := r
    rcases popped next with ⟨rfl,_⟩ | ⟨x,rfl,is⟩
    · cases same step
    · peel step with out more
      cases same step
      change v1.val ++ alloc.vec.Vec.val it = _ at inv
      show out.val ++ alloc.vec.Vec.val rest = _ ∧ (alloc.vec.Vec.val rest).length < (alloc.vec.Vec.val it).length
      rw [pushed more,is,← inv,is]
      simp
  · rintro ⟨v1,it⟩ y inv step
    unfold alloc.vec.Vec.extendStep at step
    peel step with r next
    obtain ⟨o,rest⟩ := r
    rcases popped next with ⟨rfl,is⟩ | ⟨x,rfl,is⟩
    · cases same step
      change v1.val ++ alloc.vec.Vec.val it = _ at inv
      rw [is,List.append_nil] at inv; exact inv
    · peel step with out more
      cases same step

theorem taken {α : Type} {v : alloc.vec.Vec α} {r} (h : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault α) v = ok r) :
    r = (v,alloc.vec.Vec.new α) := by
  have start : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault α) v = ok (v,alloc.vec.Vec.new α) := by
    unfold core.mem.take; exact Straight.pass rfl _
  exact same (h.symm.trans start)

theorem append_ok {b l b' : KeyListBuilder} (run : b.append l = ok b') : b'.alone = b.alone ∧ b'.runs = b.runs ++ l.runs := by
  unfold KeyListBuilder.append at run
  peel run with r take
  obtain rfl := taken take
  peel run with v one
  peel run with v2 two
  cases same run
  have one := pushed one
  have two := extend_ok two
  refine ⟨rfl,?_⟩
  show b.alone :: v2.val = b.alone :: b.later.val ++ l.alone :: l.later.val
  rw [two,one]
  simp; rfl

/-- What the proofs assume of storage and the final join. A fresh slice has the requested fill byte. `retain` keeps bytes for the
length of the link, and `join_runs` copies the parts of all runs into two arrays, some of them on other threads. -/
structure Joins (σ : Type) [Foreign σ] [Calls σ] : Prop where
  keep : ∀ {T : Type} (o : bald_arena_core.StorageOwner (σ := σ)) (x : T), bald_arena_core.StorageOwner.retain o x = ok x
  fill : ∀ {st n s}, bald_input_storage.LinkStorage.slice (σ := σ) core.marker.CopyU8 st n 64#u8 = ok s →
    s.val = List.replicate n.val 64#u8
  join : ∀ {K T : Type} {copy : core.marker.Copy K} {f : core.ops.function.Fn T (Std.Usize × Std.Usize × Std.Usize) K} {par}
    {runs : alloc.vec.Vec (alloc.vec.Vec K × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))} {spell : T} {out},
    join_runs (σ := σ) copy f par runs spell = ok out →
    out.2.val = runs.val.flatMap (·.2.1.val) ++ runs.val.flatMap (·.2.2.val.map (·.2.2)) ∧
    ∃ spelled : List (List K), out.1.val = runs.val.flatMap (·.1.val) ++ spelled.flatten ∧ spelled.length = runs.val.length ∧
      ∀ (r : Std.Usize) (h : r.val < runs.val.length) (h' : r.val < spelled.length),
        List.Forall₂ (fun v k => f.call spell (r,v.1,v.2.1) = ok k) runs.val[r.val].2.2.val spelled[r.val]

open core.iter.traits.iterator in
theorem sum_ok {I : Type} {it : Iterator I Std.Usize} {add : Std.Usize → Std.Usize → Result Std.Usize}
    (plus : ∀ a b : Std.Usize, a.val + b.val ≤ Std.Usize.max → ∃ c, add a b = ok c ∧ c.val = a.val + b.val) {i : I} {xs}
    (yields : it.Yields i xs) : ∀ z : Std.Usize, z.val + (xs.map (·.val)).sum ≤ Std.Usize.max →
      ∃ r, loop (core.iter.traits.accum.sumStep it add) (i,z) = ok r ∧ r.val = z.val + (xs.map (·.val)).sum := by
  induction yields with
  | nil stop =>
    intro z _
    exact ⟨z,LoopRounds.last (by simp [core.iter.traits.accum.sumStep,stop]),by simp⟩
  | @cons s t x xs step _ ih =>
    intro z small
    simp only [List.map_cons,List.sum_cons] at small ⊢
    obtain ⟨c,run,is⟩ := plus z x (by omega)
    obtain ⟨r,rest,isR⟩ := ih c (by omega)
    exact ⟨r,(LoopRounds.more (by simp [core.iter.traits.accum.sumStep,step,run])).trans rest,by omega⟩

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _

def KeyListBuilder.parts (b : KeyListBuilder) := (b.keys,b.symbols,b.versioned)

set_option linter.unusedSimpArgs false in
/-- Reusing the prefix changes addresses while preserving every slice. -/
theorem prefixes_ok {b : KeyListBuilder} (sound : b.Sound) (pairs : b.pairs = true) (i : Std.Usize) :
    KeyListBuilder.place_loop b.keys b.versioned (alloc.vec.Vec.deref b.bytes) i = ok b.keys := by
  induction n : b.keys.val.length - i.val using Nat.strongRecOn generalizing i with
  | _ n ih =>
    unfold KeyListBuilder.place_loop
    by_cases h : i.val < b.keys.val.length
    · have h' : i < alloc.vec.Vec.len b.keys := by scalar_tac
      have together := sound.prefixes pairs
      have hw : i.val < b.written.length := together.length_eq ▸ h
      have hv : i.val < b.versioned.val.length := by simpa [KeyListBuilder.written] using hw
      obtain ⟨key,rk,ek⟩ := Straight.result (alloc.vec.Vec.index_usize_spec b.keys i h)
      obtain ⟨⟨a,len,owner⟩,rv,ev⟩ := Straight.result (alloc.vec.Vec.index_usize_spec b.versioned i hv)
      obtain ⟨⟨_,back⟩,rm,_,back_⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec b.keys i h)
      have ev : (a,len,owner) = b.versioned.val[i.val] := ev
      have ek : key = b.keys.val[i.val] := ek
      have fits := sound.inside (a,len,owner) (ev.symm ▸ List.getElem_mem hv)
      have pref := together.get h hw
      simp only [List.get_eq_getElem,KeyListBuilder.written,List.getElem_map,← ev] at pref
      have pref : List.IsPrefix key.val ((b.bytes.val.drop a.val).take len.val) := by rw [ek]; exact pref
      have small : key.val.length ≤ len.val := pref.length_le.trans (List.length_take_le _ _)
      have room : a.val + key.val.length ≤ b.bytes.val.length := by dsimp only at fits; omega
      obtain ⟨z,plus,wrap,z_⟩ := Straight.plusSize a (Slice.len key) (by have := b.bytes.property; scalar_tac)
      have z_ : z.val = a.val + key.val.length := by simpa using z_
      have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          (alloc.vec.Vec.deref b.bytes) ⟨a,z⟩ = ok key := by
        simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
        rw [ite_eq_left ⟨show a.val ≤ z.val by omega,show z.val ≤ (alloc.vec.Vec.deref b.bytes).val.length by rw [deref_val]; omega⟩]
        congr 1
        apply Slice.ext
        simp [List.slice,deref_val,z_]
        obtain ⟨tail,is⟩ := pref
        have take := congrArg (List.take key.val.length) is
        rw [List.take_take,Nat.min_eq_left small,List.take_left] at take
        exact take.symm
      have replace : back key = b.keys := by
        rw [back_,ek]
        apply alloc.vec.Vec.ext
        simp
        exact List.set_getElem_self h
      obtain ⟨j,inc,wrapInc,j_⟩ := Straight.plusSize i 1#usize (by have := b.keys.property; scalar_tac)
      have j_ : j.val = i.val + 1 := j_
      refine (LoopRounds.more (y := (b.keys,j)) ?_).trans (ih _ (by omega) j rfl)
      simp only [KeyListBuilder.place_loop.body,ite_eq_left h',alloc.vec.Vec.index_slice_index,
        alloc.vec.Vec.index_mut_slice_index,rv,rk,rm,Std.bind_ok,uncurry,lift,plus,inc,wrap,wrapInc,cut,replace]
    · apply LoopRounds.last
      have stop : ¬ i < alloc.vec.Vec.len b.keys := by scalar_tac
      simp [KeyListBuilder.place_loop.body,stop]

theorem place_ok (joins : Joins σ) {b : KeyListBuilder} (sound : b.Sound) {storage so}
    (owner : bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) storage = ok so) :
    b.place (σ := σ) storage = ok (b.parts,alloc.vec.Vec.deref b.bytes) := by
  unfold KeyListBuilder.place
  simp only [owner,Std.bind_ok,joins.keep]
  split
  · rename_i pairs
    split
    · rw [prefixes_ok sound pairs,Std.bind_ok]; rfl
    · rfl
  · rfl


theorem finish_loop_ok (joins : Joins σ) {runs : alloc.vec.Vec KeyListBuilder} {storage lists bytes}
    (sound : ∀ r ∈ runs.val, r.Sound)
    (h : KeyListBuilder.finish_loop (σ := σ) runs storage (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (lists,bytes)) :
    lists.val = runs.val.map KeyListBuilder.parts ∧ bytes.val.map (·.val) = runs.val.map (·.bytes.val) := by
  unfold KeyListBuilder.finish_loop at h
  refine loop_ok (fun x : alloc.vec.into_iter.IntoIter KeyListBuilder × _ × alloc.vec.Vec (Slice Std.U8) =>
      x.2.1.val ++ (alloc.vec.Vec.val x.1).map KeyListBuilder.parts = runs.val.map KeyListBuilder.parts ∧
        x.2.2.val.map (·.val) ++ (alloc.vec.Vec.val x.1).map (·.bytes.val) = runs.val.map (·.bytes.val) ∧
        ∀ r ∈ alloc.vec.Vec.val x.1, r.Sound)
    (fun x => (alloc.vec.Vec.val x.1).length)
    (fun u => u.1.val = runs.val.map KeyListBuilder.parts ∧ u.2.val.map (·.val) = runs.val.map (·.bytes.val)) ?_ ?_ _ _
    ⟨by simp,by simp,sound⟩ h
  · rintro ⟨it,l,b⟩ y ⟨inv1,inv2,good⟩ step
    unfold KeyListBuilder.finish_loop.body at step
    peel step with r next
    obtain ⟨o,rest⟩ := r
    rcases popped next with ⟨rfl,_⟩ | ⟨x,rfl,is⟩
    · cases same step
    · peel step with r put
      have owns := put
      unfold KeyListBuilder.place at owns
      peel owns with so owner
      rw [is,List.forall_mem_cons] at good
      obtain rfl := same ((place_ok joins good.1 owner).symm.trans put)
      peel step with l1 one
      peel step with b1 two
      cases same step
      dsimp only at inv1 inv2 ⊢
      rw [is] at inv1 inv2
      rw [pushed one,pushed two,is,← inv1,← inv2]
      simp [KeyListBuilder.parts,deref_val]
      exact good.2
  · rintro ⟨it,l,b⟩ y ⟨inv1,inv2,_⟩ step
    unfold KeyListBuilder.finish_loop.body at step
    peel step with r next
    obtain ⟨o,rest⟩ := r
    rcases popped next with ⟨rfl,is⟩ | ⟨x,rfl,is⟩
    · cases same step
      dsimp only at inv1 inv2 ⊢
      rw [is] at inv1 inv2
      exact ⟨by simpa using inv1,by simpa using inv2⟩
    · peel step with r put
      obtain ⟨⟨k,s,v⟩,data⟩ := r
      peel step with l1 one
      peel step with b1 two
      cases same step

theorem collected {α I : Type} {it : core.iter.traits.iterator.Iterator I α} {i : I} {xs : List α} (yields : it.Yields i xs) {v}
    (h : core.iter.traits.iterator.Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec α) i = ok v) : v.val = xs := by
  by_cases bound : xs.length ≤ Std.Usize.max
  · obtain ⟨w,run,is⟩ := yields.collect bound
    rw [same (h.symm.trans run)]; exact is
  · simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,Std.bind_ok] at h
    rw [yields.contents] at h
    simp only [Std.bind_ok,List.reverse_nil,List.nil_append,bound,↓reduceDIte] at h
    exact (failed h).elim

theorem zip_flatMap {α β γ : Type} (f : α → List β) (g : α → List γ) : ∀ xs : List α, (∀ x ∈ xs, (f x).length = (g x).length) →
    (xs.flatMap f).zip (xs.flatMap g) = xs.flatMap fun x => (f x).zip (g x)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.zip_append (h x List.mem_cons_self),
      zip_flatMap f g xs fun y mem => h y (List.mem_cons_of_mem _ mem)]

theorem zip_spelled {α β γ δ : Type} (g : α → List γ) (made : α → List δ) (q : β × γ → δ) : ∀ (xs : List α) (ss : List (List β)),
    ss.length = xs.length → (∀ r (h : r < xs.length) (h' : r < ss.length), ss[r].length = (g xs[r]).length ∧ (ss[r].zip (g xs[r])).map q = made xs[r]) →
    ss.flatten.length = (xs.flatMap g).length ∧ (ss.flatten.zip (xs.flatMap g)).map q = xs.flatMap made
  | [], [], _, _ => ⟨rfl,rfl⟩
  | x :: xs, s :: ss, size, h => by
    obtain ⟨a,b⟩ := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    obtain ⟨c,d⟩ := zip_spelled g made q xs ss (Nat.succ.inj size) fun r h1 h2 => h (r+1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
    dsimp only [List.getElem_cons_zero] at a b
    refine ⟨by simp only [List.flatten_cons,List.flatMap_cons,List.length_append]; omega,?_⟩
    rw [List.flatten_cons,List.flatMap_cons,List.flatMap_cons,List.zip_append a,List.map_append,b,d]

/-- The bytes of a name with a version, in the text of its run. -/
theorem cut_ok {bytes : alloc.vec.Vec (Slice Std.U8)} {r start len : Std.Usize} {k}
    (h : KeyListBuilder.finish.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsizeUsizeShared1SliceU8.call bytes (r,start,len) = ok k)
    (inside : r.val < bytes.val.length) (fits : start.val + len.val ≤ bytes.val[r.val].val.length) :
    k.val = (bytes.val[r.val].val.drop start.val).take len.val := by
  unfold KeyListBuilder.finish.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsizeUsizeShared1SliceU8.call at h
  peel h with s read
  peel h with i total
  have read := (alloc.vec.Vec.index_slice_index _ _).symm.trans read
  obtain ⟨s',run,isS⟩ := Straight.result (alloc.vec.Vec.index_usize_spec bytes r inside)
  have isS : s = bytes.val[r.val] := (same (read.symm.trans run)).trans isS
  rw [← isS] at fits ⊢
  have i_ : i.val = start.val + len.val := by have := fits; sum total under (Slice.len s)
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rw [← same h]
    simp [List.slice,i_]
  · exact (failed h).elim

theorem written_ok (text : List Std.U8) : ∀ (vs : List (Std.Usize × Std.Usize × Std.U32)) (ks : List (Slice Std.U8)),
    List.Forall₂ (fun v k => k.val = (text.drop v.1.val).take v.2.1.val) vs ks →
    ks.length = (vs.map (·.2.2)).length ∧ (ks.zip (vs.map (·.2.2))).map (fun r : Slice Std.U8 × Std.U32 => (r.1.val,r.2.val)) =
      vs.map fun (start,len,i) => ((text.drop start.val).take len.val,i.val)
  | [], [], _ => ⟨rfl,rfl⟩
  | v :: vs, k :: ks, .cons is rest => by
    obtain ⟨a,b⟩ := written_ok text vs ks rest
    refine ⟨by simpa using a,?_⟩
    rw [List.map_cons,List.zip_cons_cons,List.map_cons,List.map_cons,b,is]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The finished list has the names of all runs in order, and behind them the names with versions. -/
theorem finish_ok (joins : Joins σ) {b : KeyListBuilder} {par storage} {l : KeyList} (run : b.finish (σ := σ) par storage = ok l)
    (sound : ∀ r ∈ b.runs, r.Sound) :
    l.symbols.val.length = l.keys.val.length ∧ l.plain.val = (b.runs.flatMap KeyListBuilder.names).length ∧
      l.rows.map (fun r => (r.1.val,r.2.val)) = b.runs.flatMap KeyListBuilder.names ++ b.runs.flatMap KeyListBuilder.written := by
  unfold KeyListBuilder.finish at run
  peel run with t take
  obtain rfl := taken take
  peel run with first start
  cases same start
  peel run with c chain
  have go : core.iter.traits.iterator.Iterator.chain.default (core.iter.traits.iterator.IteratorOnce KeyListBuilder)
      (core.iter.traits.collect.IntoIteratorVec KeyListBuilder) ⟨some b.alone⟩ b.later = ok ⟨some ⟨some b.alone⟩,b.later⟩ := Straight.pass rfl _
  obtain rfl := same (go.symm.trans chain)
  peel run with runs gather
  have isRuns : runs.val = b.runs := collected (.chain (.once b.alone) (.ofVec b.later)) gather
  peel run with i iter
  cases same iter
  peel run with m mapping
  cases same mapping
  peel run with plain total
  peel run with it into
  cases same into
  peel run with lb copied
  obtain ⟨lists,bytes⟩ := lb
  obtain ⟨isLists,isBytes⟩ := finish_loop_ok joins (by rw [isRuns]; exact sound) copied
  peel run with out joined
  cases same run
  obtain ⟨isSymbols,spelled,isKeys,count,spells⟩ := joins.join joined
  have isLists : lists.val = b.runs.map KeyListBuilder.parts := by rw [isLists,isRuns]
  rw [isRuns] at isBytes
  rw [isLists] at isSymbols isKeys count
  have size : spelled.length = b.runs.length := by rw [count,List.length_map]
  have sizeB : bytes.val.length = b.runs.length := by simpa using congrArg List.length isBytes
  have few : b.runs.length ≤ Std.Usize.max := by rw [← isRuns]; exact runs.property
  have later := zip_spelled (fun x : KeyListBuilder => x.versioned.val.map (·.2.2)) KeyListBuilder.written
    (fun r : Slice Std.U8 × Std.U32 => (r.1.val,r.2.val)) b.runs spelled size (fun r h h' => by
      have hr : r < bytes.val.length := by rw [sizeB]; exact h
      have text_ : bytes.val[r].val = b.runs[r].bytes.val := by
        have := congrArg (·[r]?) isBytes
        simpa [List.getElem?_eq_getElem hr,List.getElem?_eq_getElem h] using this
      refine written_ok b.runs[r].bytes.val _ _ ?_
      have spell := spells (Usize.ofNatCore r (by scalar_tac)) (by rw [isLists,List.length_map]; exact h) h'
      simp only [isLists] at spell
      change List.Forall₂ _ (b.runs.map KeyListBuilder.parts)[r].2.2.val spelled[r] at spell
      rw [List.getElem_map] at spell
      refine List.forall₂_iff_get.mpr ⟨spell.length_eq,fun j h1 h2 => ?_⟩
      have one := (List.forall₂_iff_get.mp spell).2 j h1 h2
      have fits := (sound _ (List.getElem_mem h)).inside _ (List.get_mem _ ⟨j,h1⟩)
      rw [← text_] at fits ⊢
      exact cut_ok one hr fits)
  have names := zip_flatMap (fun x : KeyListBuilder => x.keys.val) (fun x => x.symbols.val) b.runs fun x mem => (sound x mem).paired.symm
  have lengths : (b.runs.flatMap fun x => x.keys.val).length = (b.runs.flatMap fun x => x.symbols.val).length := by
    rw [List.length_flatMap,List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun x mem => (sound x mem).paired.symm)
  simp only [List.flatMap_map] at isSymbols isKeys
  change out.2.val = (b.runs.flatMap fun x => x.symbols.val) ++ (b.runs.flatMap fun x => x.versioned.val.map (·.2.2)) at isSymbols
  change out.1.val = (b.runs.flatMap fun x => x.keys.val) ++ spelled.flatten at isKeys
  refine ⟨?_,?_,?_⟩
  · show out.2.val.length = out.1.val.length
    rw [isSymbols,isKeys,List.length_append,List.length_append,lengths,later.1]
  · have named : (b.runs.flatMap KeyListBuilder.names).length = (runs.val.map fun x => (alloc.vec.Vec.len x.keys).val).sum := by
      rw [List.length_flatMap,isRuns]
      refine congrArg List.sum (List.map_congr_left fun x mem => ?_)
      simp [KeyListBuilder.names,(sound x mem).paired]
    have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref runs) 0).map
      KeyListBuilder.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared1KeyListBuilderUsize () (fun x => alloc.vec.Vec.len x.keys)
      fun x _ => rfl
    rw [List.drop_zero,deref_val] at yields
    have fits : (b.runs.flatMap KeyListBuilder.names).length ≤ Std.Usize.max := by
      refine Nat.le_trans ?_ out.1.property
      rw [isKeys,List.length_append,List.length_flatMap,List.length_flatMap]
      refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun x mem => ?_))) (Nat.le_add_right _ _)
      simp [KeyListBuilder.names,(sound x mem).paired]
    have small : (0#usize : Std.Usize).val + ((runs.val.map fun x => alloc.vec.Vec.len x.keys).map (·.val)).sum ≤ Std.Usize.max := by
      rw [List.map_map]; show 0 + _ ≤ _; rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_of_eq named.symm) fits
    have done_ {r : Std.Usize} (is : r.val = (0#usize : Std.Usize).val + ((runs.val.map fun x => alloc.vec.Vec.len x.keys).map (·.val)).sum) :
        r.val = (b.runs.flatMap KeyListBuilder.names).length := by
      rw [is,named,List.map_map]; exact Nat.zero_add _
    first
      | obtain ⟨r,go,is⟩ := sum_ok (add := fun a b => a + b) (fun a b h => (Straight.plusSize a b h).imp fun _ h => ⟨h.1,h.2.2⟩) yields 0#usize small
        exact (congrArg (·.val) (same (total.symm.trans go))).trans (done_ is)
      | obtain ⟨r,go,is⟩ := sum_ok (add := fun a b => ok (UScalar.wrapping_add a b))
          (fun a b h => (Straight.plusSize a b h).imp fun _ h => ⟨congrArg ok h.2.1,h.2.2⟩) yields 0#usize small
        exact (congrArg (·.val) (same (total.symm.trans go))).trans (done_ is)
  · show (out.1.val.zip out.2.val).map _ = _
    rw [isSymbols,isKeys,List.zip_append lengths,List.map_append,later.2,names]
    congr 1
    rw [List.map_flatMap]; rfl

#print axioms push_ok
#print axioms append_ok
#print axioms finish_ok

end bald_dynamic.bald_dso_definitions
