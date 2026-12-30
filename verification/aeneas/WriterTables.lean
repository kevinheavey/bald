import ChunkTables
import DenseRank

/-! The serial scan of a file fills the file's own tables with what the theorem about the scan says. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows ScanSection FileScan SinkSimulation ChunkTables
open bald_gc_pre (Writers PackedBitmapMut)
namespace WriterTables
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- A call that also returns a function for the end of a borrow, without that function. -/
def drop {A : Type} (m : Result (Writers × A)) : Result Writers := do
  let (w,_) ← m
  ok w

/-- `Writers` as the scan uses it. Aeneas gives each method a second result, which says how the tables go back to their
owner. The scan does not look at it. -/
def writers : Sink Writers where
  begin w := drop (Writers.Insts.Bald_gc_section_scanSink.begin w)
  edge w e := drop (Writers.Insts.Bald_gc_section_scanSink.edge w e)
  referenced w n := drop (Writers.Insts.Bald_gc_section_scanSink.referenced w n)
  collectable w n := drop (Writers.Insts.Bald_gc_section_scanSink.collectable w n)
  pin w n := drop (Writers.Insts.Bald_gc_section_scanSink.pin w n)
  fde w x := drop (Writers.Insts.Bald_gc_section_scanSink.fde w x)
  fdes w xs := drop (Writers.Insts.Bald_gc_section_scanSink.fdes w xs)
  personality w n := drop (Writers.Insts.Bald_gc_section_scanSink.personality w n)

/-- The numbers of the set bits. -/
abbrev marked (words : List Std.U64) : Set Nat := {n | DenseRank.bit words n = true}

/-- The tables hold these findings. The first `next` offsets cut the first `initialized` edges into rows. -/
structure Fills (w : Writers) (x : List (Set Nat) × Findings) : Prop where
  edges : w.edges.initialized.val ≤ w.edges.edges.val.length
  offsets : w.offsets.next.val ≤ w.offsets.offsets.val.length
  cuts : ∃ cs : List (List Nat), (w.edges.edges.val.take w.edges.initialized.val).map GcEdgeWord.Edge.raw = cs.flatten ∧
    x.1 ++ [x.2.edges] = cs.map members ∧ cs.length = w.offsets.next.val + 1 ∧
    ∀ k n, k < w.offsets.next.val → w.offsets.offsets.val[k]? = some n → n.val = (cs.take (k+1)).flatten.length % 2^32
  seen : x.2.seen = marked w.referenced.words.val
  free : x.2.free = marked w.collectable.words.val
  pins : x.2.pins = members (w.pinned.val.map (·.val))
  words : x.2.words = w.fdes.val.map (·.val)

/-- Marking sets one bit. -/
theorem mark_exact (b : PackedBitmapMut) (n : Std.Usize) :
    PartialLoop.Gives (PackedBitmapMut.mark b n) fun r => marked r.1.words.val = insert n.val (marked b.words.val) := by
  obtain ⟨i,div_,i_⟩ := Straight.result (Std.Usize.div_spec n (y := 64#usize) (by simp))
  obtain ⟨j,rem_,j_⟩ := Straight.result (Std.Usize.rem_spec n (y := 64#usize) (by simp))
  have i_ : i.val = n.val / 64 := by simpa using i_
  have j_ : j.val = n.val % 64 := by simpa using j_
  have low : j.val < 64 := by rw [j_]; exact Nat.mod_lt _ (by decide)
  have up : (1#u64 <<< j : Result Std.U64) = ok ⟨1#64 <<< (n.val % 64)⟩ := by
    change UScalar.shiftLeft 1#u64 _ = _
    simp only [UScalar.shiftLeft,j_,UScalarTy.numBits,Nat.mod_lt _ (show 0 < 64 by decide),ite_true]
    rfl
  have up_wraps : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 j) = ⟨1#64 <<< (n.val % 64)⟩ := by
    have same : (UScalar.cast .U32 j : Std.U32).val = n.val % 64 := by
      rw [UScalar.cast_val_eq,j_]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [Straight.shlU64By _ _ (by rw [same]; exact Nat.mod_lt _ (by decide)),same]
    rfl
  intro r ran
  unfold PackedBitmapMut.mark at ran
  simp only [div_,rem_,up,up_wraps,lift,bind_ok] at ran
  try obtain ⟨_,_,ran⟩ := PartialLoop.bound (m := massert _) ran
  obtain ⟨⟨word,back⟩,taken,ran⟩ := PartialLoop.bound ran
  have inside : i.val < b.words.val.length := by
    by_contra out
    unfold Slice.index_mut_usize Slice.index_usize at taken
    simp [List.getElem?_eq_none (Nat.le_of_not_lt out)] at taken
  obtain ⟨⟨word',back'⟩,same,is,sets⟩ := Straight.result (Slice.index_mut_usize_spec b.words i inside)
  rw [taken] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective same)
  subst is sets
  rw [← ok_injective ran]
  ext m
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,DenseRank.bit]
  have new : (Slice.set b.words i (b.words.val[i.val] ||| ⟨1#64 <<< (n.val % 64)⟩)).val =
      b.words.val.set i.val (b.words.val[i.val] ||| ⟨1#64 <<< (n.val % 64)⟩) := by simp
  rw [new,List.getElem?_set]
  by_cases here : i.val = m / 64
  · have there : b.words.val[m / 64]? = some b.words.val[i.val] := by rw [← here]; exact List.getElem?_eq_getElem inside
    have or_ (x y : Std.U64) : (x ||| y).bv = x.bv ||| y.bv := rfl
    simp only [here,ite_true,show m / 64 < b.words.val.length by omega,there,Option.any_some,or_]
    rw [BitVec.getLsbD_or,show (1#64 <<< (n.val % 64)) = BitVec.twoPow 64 (n.val % 64) by simp [BitVec.twoPow],BitVec.getLsbD_twoPow]
    have : m % 64 < 64 := Nat.mod_lt _ (by decide)
    have same : n.val % 64 = m % 64 ↔ m = n.val := by omega
    simp [same,this,or_comm,Nat.mod_lt _ (show 0 < 64 by decide)]
  · simp only [here,ite_false]
    constructor
    · exact .inr
    · rintro (rfl | old)
      · exact absurd i_ here
      · exact old

theorem updated {A : Type} {s t : Slice A} {i : Std.Usize} {x : A} (h : Slice.update s i x = ok t) :
    i.val < s.val.length ∧ t.val = s.val.set i.val x := by
  have inside : i.val < s.val.length := by
    by_contra out
    unfold Slice.update at h
    simp [List.getElem?_eq_none (Nat.le_of_not_lt out)] at h
  obtain ⟨t',run,is⟩ := Straight.result (Slice.update_spec s i x inside)
  rw [h] at run
  obtain rfl := ok_injective run
  exact ⟨inside,by rw [is]; simp⟩

/-- Marking keeps the number of words. -/
theorem mark_size (b : PackedBitmapMut) (n : Std.Usize) : PartialLoop.Gives (PackedBitmapMut.mark b n) fun r => r.1.words.val.length = b.words.val.length := by
  intro r ran
  unfold PackedBitmapMut.mark at ran
  try obtain ⟨_,_,ran⟩ := PartialLoop.bound (m := massert _) ran
  obtain ⟨i,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨⟨word,back⟩,taken,ran⟩ := PartialLoop.bound ran
  have inside : i.val < b.words.val.length := by
    by_contra out
    unfold Slice.index_mut_usize Slice.index_usize at taken
    simp [List.getElem?_eq_none (Nat.le_of_not_lt out)] at taken
  obtain ⟨⟨word',back'⟩,same,is,sets⟩ := Straight.result (Slice.index_mut_usize_spec b.words i inside)
  rw [taken] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective same)
  subst sets
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  rw [← ok_injective ran]
  simp

/-- A call of `writers` that returned. -/
theorem dropped {A : Type} {m : Result (Writers × A)} {w : Writers} (h : drop m = ok w) : ∃ a, m = ok (w,a) := by
  obtain ⟨⟨w',a⟩,ran,fin⟩ := PartialLoop.bound h
  obtain rfl := ok_injective fin
  exact ⟨a,ran⟩

theorem next_up {n i : Std.Usize} (room : n.val < Std.Usize.max) (h : (n + 1#usize : Result Std.Usize) = ok i ∨ Std.Usize.wrapping_add n 1#usize = i) :
    i.val = n.val + 1 := by
  obtain ⟨z,add,wadd,is⟩ := Straight.plusSize n 1#usize (by simpa using room)
  have is : z.val = n.val + 1 := by simpa using is
  rcases h with h | h
  · rw [add] at h; rw [← ok_injective h,is]
  · rw [wadd] at h; rw [← h,is]

theorem writer_sinks : Sinks writers tables Fills where
  begin_ w x here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,⟨cs,edges,rows,count,starts⟩,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    refine ⟨_,rfl,?_⟩
    simp only [Writers.Insts.Bald_gc_section_scanSink.begin,bald_gc_pre.directory.EdgeWriter.len,
      bald_gc_pre.directory.OffsetWriter.begin_section,lift,bind_ok] at ran
    obtain ⟨⟨ow,_⟩,wrote,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    have pieces : ∃ t i, Slice.update w.offsets.offsets w.offsets.next (UScalar.cast .U32 w.edges.initialized) = ok t ∧
        ((w.offsets.next + 1#usize : Result Std.Usize) = ok i ∨ Std.Usize.wrapping_add w.offsets.next 1#usize = i) ∧ ow = ⟨t,i⟩ := by
      first
        | (obtain ⟨i,add,wrote⟩ := PartialLoop.bound wrote
           obtain ⟨_,_,wrote⟩ := PartialLoop.bound wrote
           obtain ⟨t,put,wrote⟩ := PartialLoop.bound wrote
           exact ⟨t,i,put,.inl add,(Prod.mk.inj (ok_injective wrote)).1.symm⟩)
        | (obtain ⟨t,put,wrote⟩ := PartialLoop.bound wrote
           exact ⟨t,_,put,.inr rfl,(Prod.mk.inj (ok_injective wrote)).1.symm⟩)
    obtain ⟨t,i,put,add,rfl⟩ := pieces
    obtain ⟨inside,t_⟩ := updated put
    have i_ := next_up (by have := w.offsets.offsets.property; scalar_tac) add
    refine ⟨e1,by dsimp only; rw [t_,List.length_set,i_]; exact inside,⟨cs ++ [[]],by simp [edges],?_,by simp [count,i_],?_⟩,h1,h2,h3,h4⟩
    · rw [List.map_append,← rows]
      simp [members]
    · intro k n low at_
      dsimp only at low at_ starts count edges
      rw [i_] at low
      rw [t_] at at_
      by_cases old : k = w.offsets.next.val
      · rw [old,List.getElem?_set_self inside] at at_
        rw [old,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),← edges,← Option.some.inj at_,UScalar.cast_val_eq]
        simp [Nat.min_eq_left e1]
      · rw [List.getElem?_set_ne (Ne.symm old)] at at_
        rw [List.take_append_of_le_length (by omega)]
        exact starts k n (by omega) at_
  edge w x e here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,⟨cs,edges,rows,count,starts⟩,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    refine ⟨_,rfl,?_⟩
    simp only [Writers.Insts.Bald_gc_section_scanSink.edge,bald_gc_pre.directory.EdgeWriter.push,lift,bind_ok] at ran
    obtain ⟨⟨ew,_⟩,wrote,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    have pieces : ∃ t i, Slice.update w.edges.edges w.edges.initialized e = ok t ∧
        ((w.edges.initialized + 1#usize : Result Std.Usize) = ok i ∨ Std.Usize.wrapping_add w.edges.initialized 1#usize = i) ∧ ew = ⟨t,i⟩ := by
      obtain ⟨t,put,wrote⟩ := PartialLoop.bound wrote
      first
        | (obtain ⟨i,add,wrote⟩ := PartialLoop.bound wrote
           exact ⟨t,i,put,.inl add,(Prod.mk.inj (ok_injective wrote)).1.symm⟩)
        | exact ⟨t,_,put,.inr rfl,(Prod.mk.inj (ok_injective wrote)).1.symm⟩
    obtain ⟨t,i,put,add,rfl⟩ := pieces
    obtain ⟨inside,t_⟩ := updated put
    have i_ := next_up (by have := w.edges.edges.property; scalar_tac) add
    obtain ⟨init,last,rfl⟩ : ∃ init last, cs = init ++ [last] := ⟨_,_,(List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
    dsimp only at rows count starts edges
    rw [List.map_append,List.map_singleton] at rows
    obtain ⟨r_,f_⟩ := List.append_inj' rows rfl
    refine ⟨by dsimp only; rw [t_,List.length_set,i_]; exact inside,o1,
      ⟨init ++ [last ++ [GcEdgeWord.Edge.raw e]],?_,?_,by simpa using count,?_⟩,h1,h2,h3,h4⟩
    · dsimp only
      rw [t_,i_,List.take_add_one,List.getElem?_set_self inside,List.take_set_of_le le_rfl,List.map_append,edges]
      simp
    · rw [List.map_append,List.map_singleton,r_,added,← List.singleton_inj.mp f_]
    · intro k n low at_
      have := starts k n low at_
      simp only [List.length_append,List.length_singleton] at count
      dsimp only at low
      rw [List.take_append_of_le_length (by omega)] at this ⊢
      exact this
  referenced w x n _ here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    unfold Writers.Insts.Bald_gc_section_scanSink.referenced at ran
    obtain ⟨⟨b,_⟩,wrote,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    exact ⟨_,rfl,e1,o1,cuts,by dsimp only at h1 ⊢; rw [mark_exact _ _ _ wrote,h1],h2,h3,h4⟩
  collectable w x n _ here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    unfold Writers.Insts.Bald_gc_section_scanSink.collectable at ran
    obtain ⟨⟨b,_⟩,wrote,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    exact ⟨_,rfl,e1,o1,cuts,h1,by dsimp only at h2 ⊢; rw [mark_exact _ _ _ wrote,h2],h3,h4⟩
  pin w x n here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    unfold Writers.Insts.Bald_gc_section_scanSink.pin at ran
    obtain ⟨v,push,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    exact ⟨_,rfl,e1,o1,cuts,h1,h2,by
      dsimp only at h3 ⊢; rw [PartialLoop.pushed _ push,List.map_append,List.map_singleton,added,← h3],h4⟩
  fde w x n here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    unfold Writers.Insts.Bald_gc_section_scanSink.fde at ran
    obtain ⟨v,push,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    exact ⟨_,rfl,e1,o1,cuts,h1,h2,h3,by
      dsimp only at h4 ⊢; rw [PartialLoop.pushed _ push,List.map_append,List.map_singleton,← h4]⟩
  fdes w x ws here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    unfold Writers.Insts.Bald_gc_section_scanSink.fdes at ran
    obtain ⟨v,push,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    exact ⟨_,rfl,e1,o1,cuts,h1,h2,h3,by
      dsimp only at h4 ⊢; rw [extended_words push,List.map_append,← h4]⟩
  personality w x n here := by
    obtain ⟨r,f⟩ := x
    obtain ⟨e1,o1,cuts,h1,h2,h3,h4⟩ := here
    intro z ran
    obtain ⟨_,ran⟩ := dropped ran
    unfold Writers.Insts.Bald_gc_section_scanSink.personality at ran
    obtain ⟨v,push,ran⟩ := PartialLoop.bound ran
    obtain ⟨rfl,-⟩ := Prod.mk.inj (ok_injective ran)
    exact ⟨_,rfl,e1,o1,cuts,h1,h2,h3,h4⟩

/-- Empty tables: nothing written, and no bit set. -/
structure Fresh (w : Writers) : Prop where
  edges : w.edges.initialized.val = 0
  offsets : w.offsets.next.val = 0
  referenced : ∀ x ∈ w.referenced.words.val, x = 0#u64
  collectable : ∀ x ∈ w.collectable.words.val, x = 0#u64
  pinned : w.pinned.val = []
  fdes : w.fdes.val = []

private theorem unmarked {words : List Std.U64} (h : ∀ x ∈ words, x = 0#u64) : marked words = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,DenseRank.bit]
  cases at_ : words[n / 64]? with
  | none => simp
  | some w =>
    rw [h w (List.mem_of_getElem? at_)]
    simp

theorem Fresh.fills {w : Writers} (fresh : Fresh w) : Fills w ([],none_) :=
  ⟨by rw [fresh.edges]; omega,by rw [fresh.offsets]; omega,
    ⟨[[]],by simp [fresh.edges],by simp [none_,members],by simp [fresh.offsets],by simp [fresh.offsets]⟩,
    (unmarked fresh.referenced).symm,(unmarked fresh.collectable).symm,by simp [none_,members,fresh.pinned],by simp [none_,fresh.fdes]⟩

/-- The serial scan of a file, which `file_pre` starts with empty tables. -/
theorem file_exact [Calls σ] {obj : bald_input_types.ObjectFile} (sound : Sound obj) (start stop : Std.Usize) (small : stop.val ≤ 2^32)
    (under : ∀ si : Std.Usize, si.val < stop.val → Under (σ := σ) obj si) {w w' : Writers} (fresh : Fresh w)
    (run : scan_sections writers obj ⟨start,stop⟩ w = ok (.Ok (),w')) :
    ∃ rows f, Scanned obj stop.val start.val ([],none_) (rows,f) ∧ Fills w' (rows,f) ∧ AllCovered obj rows f := by
  obtain ⟨⟨r',x⟩,scan',same,fills⟩ := sections_sim writer_sinks obj ⟨start,stop⟩ small fresh.fills _ run
  dsimp only at same fills
  subst same
  obtain ⟨scanned,covers⟩ := sections_exact tables_hold sound stop small under _ start rfl scan'
  exact ⟨x.1,x.2,scanned,fills,covers fun E mem k n _ _ there => by
    have : E = ∅ := by simpa [none_] using mem
    rw [this] at there
    exact absurd there (Set.notMem_empty n)⟩

#print axioms mark_exact
#print axioms writer_sinks
#print axioms file_exact
end WriterTables
