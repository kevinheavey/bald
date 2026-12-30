import MachoStartOrder

/-! The offsets that Bald writes for the initializers. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_init_offsets
open PartialLoop ParFold MachoStartRead MachoStartOrder
namespace MachoStartWrite
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

theorem viewed {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref; simp

abbrev Context := bald_macho_reloc_target.RelocTargetContext

/-- A number of 4 bytes as the image holds it. -/
def word (v : Std.U32) : List Std.U8 := (Array.to_slice (core.num.U32.to_le_bytes v)).val

theorem word_length (v : Std.U32) : (word v).length = 4 := by simp [word,Array.to_slice,core.num.U32.to_le_bytes]

/-- The 4 bytes at a place. -/
def part (out : List Std.U8) (a : Nat) : List Std.U8 := (out.drop a).take 4

theorem put_is {out out' : Slice Std.U8} {a : Std.Usize} {v : Std.U32} (room : a.val+4 ≤ Std.Usize.max) (run : put out a v = ok (true,out')) :
    out'.val.length = out.val.length ∧ part out'.val a.val = word v ∧ ∀ j, j < a.val ∨ a.val+4 ≤ j → out'.val[j]? = out.val[j]? := by
  unfold put at run
  obtain ⟨e,sum,run⟩ := bound run
  have wide : e.val = a.val+4 := by
    obtain ⟨y,checked,wraps,value⟩ := Straight.plusSize a 4#usize room
    have : e = y := by first
      | exact same (sum.symm.trans checked)
      | exact (same sum).symm.trans wraps
    rw [this,value]; rfl
  obtain ⟨⟨o,back⟩,lent,run⟩ := bound run
  change core.slice.index.SliceIndexRangeUsizeSlice.get_mut { start := a, «end» := e } out = _ at lent
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get_mut at lent
  split at lent
  swap; · cases same lent; cases same run
  rename_i inside
  cases same lent
  simp only [UScalar.le_equiv,Slice.length] at inside
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨p,copy,run⟩ := bound run
  unfold core.slice.Slice.copy_from_slice at copy
  split at copy
  swap; · simp at copy
  cases same copy
  have is := congrArg Prod.snd (same run)
  have len := word_length v
  have done : out'.val = out.val.take a.val++word v++out.val.drop (a.val+4) := by
    dsimp only at is
    rw [← is]
    rw [dite_eq_left (show (Array.to_slice (core.num.U32.to_le_bytes v)).length = e.val-a.val by
      show (word v).length = _; rw [len,wide]; omega),Slice.from_val]
    show out.val.take a.val ++ (word v).take (min (word v).length (out.val.length-a.val)) ++ out.val.drop (a.val+min (word v).length (out.val.length-a.val)) = _
    rw [len,show min 4 (out.val.length-a.val) = 4 by omega,← len,List.take_length]
  have low : (out.val.take a.val).length = a.val := by rw [List.length_take]; omega
  refine ⟨?_,?_,?_⟩
  · rw [done]; simp [len]; omega
  · rw [done,part,List.append_assoc,List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),List.nil_append]
    rw [← len,List.take_left]
  · intro j far
    rw [done]
    rcases far with lt | ge
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
    · rw [List.getElem?_append_right (by simp [len]; omega),List.getElem?_drop]
      congr 1
      simp [len]; omega
#print axioms put_is

theorem offset_is {t base : Std.U64} {v : Std.U32} (run : offset t base = ok (some v)) : base.val ≤ t.val ∧ v.val = t.val-base.val := by
  unfold offset at run
  split at run
  · cases same run
  rename_i ge
  have le : base.val ≤ t.val := Nat.le_of_not_lt ge
  obtain ⟨d,sub,run⟩ := bound run
  have is : d.val = t.val-base.val := by
    obtain ⟨w,checked,wraps,value⟩ := Straight.minus64 t base le
    have : d = w := by first
      | exact same (sub.symm.trans checked)
      | exact (same sub).symm.trans wraps
    rw [this,value]
  obtain ⟨m,h,run⟩ := bound run
  cases same h
  split at run
  · cases same run
  rename_i small
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  cases same run
  refine ⟨le,?_⟩
  have small : d.val ≤ 2^32-1 := Nat.le_of_not_lt small
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac),is]
#print axioms offset_is

/-- What the image holds for the functions of a table that starts at `d`: how far each is from the header. -/
def Stored (context : Context) (imports : bald_macho_core.Imports) (base : Std.U64) (s : bald_macho_init_offsets.Section) (d : Nat) (out : List Std.U8) : Prop :=
  ∀ (i : Nat) r, s.relocations.val[i]? = some r → ∃ o t v, bald_macho_ids.AtomId.impl.object s.atom = ok o ∧ target context imports o r = ok (.Ok t) ∧
    base.val ≤ t.val ∧ v.val = t.val-base.val ∧ part out (d+4*i) = word v

theorem part_same {a b : List Std.U8} {j : Nat} (h : ∀ k < 4, a[j+k]? = b[j+k]?) : part a j = part b j := by
  refine List.ext_getElem? fun k => ?_
  unfold part
  by_cases lt : k < 4
  · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop,h k lt]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]

theorem section_is {s : bald_macho_init_offsets.Section} {out out' : Slice Std.U8} {d : Std.Usize} {context : Context} {imports base}
    (room : d.val+4*s.relocations.val.length ≤ Std.Usize.max) (run : Section.write s out d context imports base = ok (.Ok (),out')) :
    out'.val.length = out.val.length ∧ Stored context imports base s d.val out'.val ∧
      ∀ j, j < d.val ∨ d.val+4*s.relocations.val.length ≤ j → out'.val[j]? = out.val[j]? := by
  unfold Section.write at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  have view : (alloc.vec.Vec.deref s.relocations).val = s.relocations.val := by unfold alloc.vec.Vec.deref; simp
  obtain ⟨xs,yields,items,places⟩ := PartialPicks.numbered (alloc.vec.Vec.deref s.relocations) 0#usize _ rfl
  rw [view] at items places
  have items : xs.map (·.2) = s.relocations.val := items
  have len : xs.length = s.relocations.val.length := by rw [← items,List.length_map]
  -- The place of an item is its number.
  have at_ {n : Nat} {p} (h : xs[n]? = some p) : p.1.val = n ∧ s.relocations.val[n]? = some p.2 := by
    have lt := (List.getElem?_eq_some_iff.mp h).1
    have a := congrArg (·[n]?) places
    have b := congrArg (·[n]?) items
    simp only [List.getElem?_map,h,Option.map_some] at a b
    rw [List.getElem?_range' (by simpa [← len] using lt)] at a
    simp only [Option.some.injEq] at a
    exact ⟨by rw [a]; simp,b.symm⟩
  let Upto (n : Nat) (w : List Std.U8) : Prop := w.length = out.val.length ∧
    (∀ (i : Nat) r, i < n → s.relocations.val[i]? = some r → ∃ o t v, bald_macho_ids.AtomId.impl.object s.atom = ok o ∧ target context imports o r = ok (.Ok t) ∧
      base.val ≤ t.val ∧ v.val = t.val-base.val ∧ part w (d.val+4*i) = word v) ∧
    ∀ j, j < d.val ∨ d.val+4*n ≤ j → w[j]? = out.val[j]?
  unfold Section.write_loop at run
  have all := PartialPicks.sweeps (pack := Prod.mk) (fun rest (w : Slice Std.U8) => ∃ before, xs = before++rest ∧ Upto before.length w.val)
    (fun r => r.1 = .Ok () → Upto xs.length r.2.val) ?_ ?_ yields (s := out) ⟨[],rfl,rfl,by simp,by simp⟩ run rfl
  · obtain ⟨a,b,c⟩ := all
    rw [len] at b c
    exact ⟨a,fun i r at_ => b i r (List.getElem?_eq_some_iff.mp at_).1 at_,c⟩
  · rintro i j ⟨k,r⟩ rest w q next ⟨before,split_,size,done,far⟩ h
    have h : Section.write_loop.body context s.atom d context.demangle imports base i w = ok q := h
    unfold Section.write_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨kth,rel⟩ := at_ (n := before.length) (p := (k,r)) (by rw [split_]; simp)
    dsimp only at kth rel
    have few : before.length < s.relocations.val.length := (List.getElem?_eq_some_iff.mp rel).1
    obtain ⟨o,object,h⟩ := bound h
    obtain ⟨_,aims,h⟩ := bound h
    replace h := tried h
    rcases h with ⟨t,rfl,h⟩ | ⟨e,rfl,h⟩
    swap
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
    obtain ⟨v,off,h⟩ := bound h
    cases v with
    | none =>
      obtain ⟨_,_,h⟩ := bound h
      exact .inr ⟨_,(same h).symm,nofun⟩
    | some v =>
      obtain ⟨i1,times,h⟩ := bound h
      obtain ⟨i2,sum,h⟩ := bound h
      have four : i1.val = k.val*4 := by
        obtain ⟨y,checked,wraps,value⟩ := Straight.timesSize k 4#usize (by have : (4#usize : Std.Usize).val = 4 := rfl; rw [this]; omega)
        have : i1 = y := by first
          | exact same (times.symm.trans checked)
          | exact (same times).symm.trans wraps
        rw [this,value]; rfl
      have place : i2.val = d.val+4*before.length := by
        obtain ⟨y,checked,wraps,value⟩ := Straight.plusSize d i1 (by rw [four]; omega)
        have : i2 = y := by first
          | exact same (sum.symm.trans checked)
          | exact (same sum).symm.trans wraps
        rw [this,value,four]; omega
      obtain ⟨⟨b,u⟩,puts,h⟩ := bound h
      cases b with
      | false =>
        obtain ⟨_,_,h⟩ := bound h
        exact .inr ⟨_,(same h).symm,nofun⟩
      | true =>
        obtain ⟨size',here_,rest_⟩ := put_is (by rw [place]; omega) puts
        obtain ⟨le,value⟩ := offset_is off
        rw [place] at here_ rest_
        refine .inl ⟨u,(same h).symm,before++[(k,r)],by simp [split_],size'.trans size,?_,?_⟩
        · intro i x lt at'
          rw [List.length_append,List.length_singleton] at lt
          by_cases last : i = before.length
          · subst last
            cases Option.some.inj (rel.symm.trans at')
            exact ⟨o,t,v,object,aims,le,value,here_⟩
          · obtain ⟨o,t,v,a,b,c,e,f⟩ := done i x (by omega) at'
            exact ⟨o,t,v,a,b,c,e,(part_same fun k lt => rest_ _ (.inl (by omega))).trans f⟩
        · intro j out_
          rw [List.length_append,List.length_singleton] at out_
          rw [rest_ j (by omega),far j (by omega)]
  · rintro i j w q next ⟨before,split_,here_⟩ h
    have h : Section.write_loop.body context s.atom d context.demangle imports base i w = ok q := h
    unfold Section.write_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms section_is

/-- Where a table goes, if it is in the image. -/
def Placed (context : Context) (s : bald_macho_init_offsets.Section) (d : Nat) : Prop :=
  ∃ (p : bald_macho_core.Placement) (x : bald_macho_core.OutSec), bald_macho_core.MachoPlacements.get context.placements s.atom = ok (some p) ∧
    context.out_secs.val[p.out_sec.val]? = some x ∧ d = x.offset.val+p.offset.val

theorem Placed.one {context : Context} {s d e} (h : Placed context s d) (h' : Placed context s e) : d = e := by
  obtain ⟨p,x,a,b,rfl⟩ := h
  obtain ⟨q,y,a',b',rfl⟩ := h'
  cases same (a.symm.trans a')
  cases b.symm.trans b'
  rfl

/-- What layout says of the places: the tables fit into the file, apart from each other. -/
structure Room (context : Context) (ss : List bald_macho_init_offsets.Section) : Prop where
  fits : ∀ s ∈ ss, ∀ d, Placed context s d → d+4*s.relocations.val.length ≤ Std.Usize.max
  apart : ss.Pairwise fun s t => ∀ d e, Placed context s d → Placed context t e → d+4*s.relocations.val.length ≤ e ∨ e+4*t.relocations.val.length ≤ d

/-- **Bald writes the offset of each function into its place, and nothing else.** -/
theorem write_is {plan : Plan} {out out' : Slice Std.U8} {context : Context} {imports base} (room : Room context plan.sections.val)
    (run : Plan.write plan out context imports base = ok (.Ok (),out')) : out'.val.length = out.val.length ∧
      (∀ s ∈ plan.sections.val, ∀ d, Placed context s d → Stored context imports base s d out'.val) ∧
      ∀ j, (∀ s ∈ plan.sections.val, ∀ d, Placed context s d → j < d ∨ d+4*s.relocations.val.length ≤ j) → out'.val[j]? = out.val[j]? := by
  unfold Plan.write at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold Plan.write_loop at run
  let Upto (before : List bald_macho_init_offsets.Section) (w : List Std.U8) : Prop := w.length = out.val.length ∧
    (∀ s ∈ before, ∀ d, Placed context s d → Stored context imports base s d w) ∧
    ∀ j, (∀ s ∈ before, ∀ d, Placed context s d → j < d ∨ d+4*s.relocations.val.length ≤ j) → w[j]? = out.val[j]?
  refine PartialPicks.sweeps (pack := Prod.mk) (fun rest (w : Slice Std.U8) => ∃ before, plan.sections.val = before++rest ∧ Upto before w.val)
    (fun r => r.1 = .Ok () → Upto plan.sections.val r.2.val) ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) (s := out)
    ⟨[],by simp [viewed],rfl,by simp,by simp⟩ run rfl
  · rintro i j s rest w q next ⟨before,split_,size,done,far⟩ h
    have h : Plan.write_loop.body context context.demangle imports base i w = ok q := h
    unfold Plan.write_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨o,get,h⟩ := bound h
    have all_split : plan.sections.val = (before++[s])++rest := by simp [split_]
    cases o with
    | none =>
      -- A table that isn't in the image.
      have none_ : ∀ d, ¬ Placed context s d := by
        rintro d ⟨p,x,a,_⟩
        have get : bald_macho_core.MachoPlacements.get context.placements s.atom = ok none := get
        cases same (get.symm.trans a)
      refine .inl ⟨w,(same h).symm,before++[s],all_split,size,?_,fun j out_ => far j fun t m => out_ t (List.mem_append_left _ m)⟩
      intro t m d placed
      rcases List.mem_append.mp m with m | m
      · exact done t m d placed
      · rw [List.mem_singleton.mp m] at placed; exact absurd placed (none_ d)
    | some p =>
      obtain ⟨n,h1,h⟩ := bound h
      cases same h1
      obtain ⟨x,at_,h⟩ := bound h
      obtain ⟨_,h1,h⟩ := bound h
      cases same h1
      obtain ⟨_,h1,h⟩ := bound h
      cases same h1
      obtain ⟨dest,sum,h⟩ := bound h
      have at_ : context.out_secs.val[p.out_sec.val]? = some x := by
        have wide : (UScalar.cast .Usize p.out_sec : Std.Usize).val = p.out_sec.val := by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
        simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at at_
        split at at_
        · simp at at_
        · rename_i y there; cases same at_; rw [← wide]; exact there
      have get : bald_macho_core.MachoPlacements.get context.placements s.atom = ok (some p) := get
      have placed : Placed context s (x.offset.val+p.offset.val) := ⟨p,x,get,at_,rfl⟩
      have fits := room.fits s (by rw [split_]; simp) _ placed
      have dest_ : dest.val = x.offset.val+p.offset.val := by
        have a : (UScalar.cast .Usize x.offset : Std.Usize).val = x.offset.val := by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
        have b : (UScalar.cast .Usize p.offset : Std.Usize).val = p.offset.val := by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
        obtain ⟨y,checked,wraps,value⟩ := Straight.plusSize (UScalar.cast .Usize x.offset) (UScalar.cast .Usize p.offset) (by rw [a,b]; omega)
        have : dest = y := by first
          | exact same (sum.symm.trans checked)
          | exact (same sum).symm.trans wraps
        rw [this,value,a,b]
      obtain ⟨⟨_,u⟩,writes,h⟩ := bound h
      replace h := tried h
      rcases h with ⟨_,rfl,h⟩ | ⟨e,rfl,h⟩
      swap
      · leaves h
        exact .inr ⟨_,(same h).symm,nofun⟩
      obtain ⟨size',stored,rest_⟩ := section_is (context := context) (by rw [dest_]; exact fits) writes
      rw [dest_] at stored rest_
      have order := room.apart
      rw [split_,List.pairwise_append] at order
      refine .inl ⟨u,(same h).symm,before++[s],all_split,size'.trans size,?_,?_⟩
      · intro t m d there i r rel
        rcases List.mem_append.mp m with m | m
        · obtain ⟨o,t',v,a,b,c,e,f⟩ := done t m d there i r rel
          have few := (List.getElem?_eq_some_iff.mp rel).1
          have apart := order.2.2 t m s List.mem_cons_self d _ there placed
          exact ⟨o,t',v,a,b,c,e,(part_same fun k lt => rest_ _ (by omega)).trans f⟩
        · obtain rfl := List.mem_singleton.mp m
          rw [there.one placed]
          exact stored i r rel
      · intro j out_
        rw [rest_ j (out_ s (by simp) _ placed)]
        exact far j fun t m => out_ t (List.mem_append_left _ m)
  · rintro i j w q next ⟨before,split_,here_⟩ h
    have h : Plan.write_loop.body context context.demangle imports base i w = ok q := h
    unfold Plan.write_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms write_is
end MachoStartWrite
