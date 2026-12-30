import UnwindPass
import PartialLoop
import ScanFrames

/-! The conditional edges that unwind records give: a function keeps the sections that its FDE names. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId SymbolId)
open bald_gc_unwind (ArmedFdeGroup Fde)
open PartialLoop
namespace ArmedRecords
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The records in a stream of words: a function, a count, and so many symbols. A record that is cut off ends the stream. -/
def parse : List Std.U32 → List (Std.U32 × List Std.U32)
  | f :: n :: rest => if n.val ≤ rest.length then (f,rest.take n.val) :: parse (rest.drop n.val) else []
  | _ => []
termination_by ws => ws.length
decreasing_by simp; omega

/-- A cast between types of one layout keeps the words. -/
def Casts : Prop := ∀ ws ids, bald_gc_pre.symbol_ids (σ := σ) ws = ok ids → ids.val = ws.val

theorem read_exact (casts : Casts (σ := σ)) (ws : Slice Std.U32) :
    Gives (bald_gc_pre.FdeRecords.Insts.CoreIterTraitsIteratorIteratorPairSymbolIdSharedASliceSymbolId.next (σ := σ) ⟨ws⟩) fun x =>
      match x.1 with
      | none => parse ws.val = []
      | some r => parse ws.val = (r.1,r.2.val) :: parse x.2.words.val ∧ x.2.words.val.length + r.2.val.length + 2 = ws.val.length ∧
          ∃ n : Std.U32, n.val = r.2.val.length ∧ ws.val = r.1 :: n :: (r.2.val ++ x.2.words.val) := by
  unfold bald_gc_pre.FdeRecords.Insts.CoreIterTraitsIteratorIteratorPairSymbolIdSharedASliceSymbolId.next
  dsimp only
  split
  · rename_i two
    have two : 2 ≤ ws.val.length := by simpa using two
    obtain ⟨f,n,rest,shape⟩ : ∃ f n rest, ws.val = f :: n :: rest := by
      match h : ws.val with
      | [] => simp [h] at two
      | [a] => simp [h] at two
      | f :: n :: rest => exact ⟨f,n,rest,rfl⟩
    have size : (Slice.len ws).val = ws.val.length := by simp
    obtain ⟨i,sub1,wsub1,i_⟩ := Straight.minusSize (Slice.len ws) 0#usize (by simp)
    obtain ⟨j,sub2,wsub2,-⟩ := Straight.minusSize i 2#usize (by rw [i_,size]; simpa using two)
    have i_ : i.val = ws.val.length := by rw [i_,size]; simp
    refine .step fun a first => .step fun b second => ?_
    have a_ : a = f := by have := ScanFrames.indexed first; simpa [shape] using this.symm
    have b_ : b = n := by have := ScanFrames.indexed second; simpa [shape] using this.symm
    subst a_ b_
    simp only [sub1,wsub1,sub2,wsub2,lift,bind_ok]
    refine .step fun tail cut => ?_
    have tail_ : tail.val = rest := by
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
      split at cut
      · rw [← ok_injective cut]
        simp [List.slice,i_,shape]
      · simp at cut
    have wide : (UScalar.cast .Usize b : Std.Usize).val = b.val := by simp
    refine .step fun parts divided => ?_
    unfold core.slice.Slice.split_at_checked at divided
    split at divided
    · rename_i fits
      have fits : b.val ≤ rest.length := by
        have : (UScalar.cast .Usize b : Std.Usize).val ≤ tail.val.length := fits
        rwa [wide,tail_] at this
      obtain ⟨⟨deps,left⟩,both,_,_,deps_,left_⟩ := Straight.result (core.slice.Slice.split_at.spec tail _ (by assumption))
      rw [both] at divided
      obtain rfl : some (deps,left) = parts := by simpa using divided
      dsimp only at deps_ left_ ⊢
      refine .step fun g made => .step fun ids cast => .ret ?_
      obtain rfl : g = a := (ok_injective made).symm
      dsimp only
      rw [casts _ _ cast,deps_,left_,tail_,wide,shape,parse,ite_eq_left fits]
      refine ⟨rfl,by simp; omega,b,?_,?_⟩
      · simp [fits]
      · rw [List.take_append_drop]
    · rename_i over
      have over : ¬b.val ≤ rest.length := by
        intro h
        apply over
        change (UScalar.cast .Usize b : Std.Usize).val ≤ tail.val.length
        rwa [wide,tail_]
      obtain rfl := ok_injective divided
      refine .ret ?_
      dsimp only
      rw [shape,parse,ite_eq_right over]
  · rename_i short
    have short : ws.val.length < 2 := by simpa using short
    refine .step fun _ _ => .ret ?_
    show parse ws.val = []
    match h : ws.val with
    | [] => simp [parse]
    | [a] => simp [parse]
    | a :: b :: c => simp [h] at short

/-- The edges of these records: the section of a function, and those of the symbols that its record names. -/
def rows (look : Std.U32 → Option InputSectionId) (ws : List Std.U32) : List (InputSectionId × List InputSectionId) :=
  (parse ws).filterMap fun r => (look r.1).map (·,r.2.filterMap look)

private theorem names_exact {F : Type} (call : core.ops.function.Fn F SymbolId (Option InputSectionId)) (section_of : F)
    (look : Std.U32 → Option InputSectionId) (reads : ∀ s o, call.call section_of s = ok o → o = look s) (names : Slice SymbolId)
    (it : core.slice.iter.Iter SymbolId) (fresh : it.slice = names ∧ it.i = 0) (v : alloc.vec.Vec InputSectionId) :
    Gives (bald_gc_unwind.arm_records_loop1_loop0 call it section_of v) fun v' => v'.val = v.val ++ names.val.filterMap look := by
  unfold bald_gc_unwind.arm_records_loop1_loop0
  refine .loops (fun x => x.1.slice = names ∧ x.2.val = v.val ++ (names.val.take x.1.i).filterMap look) (fun x here => ?_)
    ⟨fresh.1,by simp [fresh.2]⟩
  obtain ⟨it,v1⟩ := x
  obtain ⟨same,so_far⟩ := here
  dsimp only at same so_far
  unfold bald_gc_unwind.arm_records_loop1_loop0.body
  refine .step fun r next => ?_
  obtain ⟨o,it1⟩ := r
  obtain ⟨keeps,ends,goes⟩ := next_element _ next
  dsimp only at keeps ends goes
  cases o with
  | none =>
    refine .ret ?_
    have := (ends rfl).1
    rw [same] at this
    simpa [List.take_of_length_le this] using so_far
  | some sym_ =>
    obtain ⟨there,on⟩ := goes sym_ rfl
    rw [same] at there
    obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp there
    have grown : (names.val.take it1.i).filterMap look = (names.val.take it.i).filterMap look ++ (look sym_).toList := by
      rw [on,List.take_add_one,there,List.filterMap_append]
      cases h : look sym_ <;> simp only [Option.toList_some,Option.toList_none,List.filterMap_cons,List.filterMap_nil,h]
    refine .step fun o found => ?_
    rw [reads _ _ found]
    cases h : look sym_ with
    | none => exact .ret ⟨keeps.trans same,by rw [grown,h]; simpa using so_far⟩
    | some s =>
      refine .step fun v2 push => .ret ⟨keeps.trans same,?_⟩
      rw [pushed _ push,grown,h,so_far]
      simp

/-- `arm_records` gives a group whose records are those of the stream, in order, and lie inside its list. -/
theorem records_armed (casts : Casts (σ := σ)) {F : Type} (call : core.ops.function.Fn F SymbolId (Option InputSectionId)) (section_of : F)
    (look : Std.U32 → Option InputSectionId) (reads : ∀ s o, call.call section_of s = ok o → o = look s)
    (symbols : Slice bald_elf_abi.Sym) (ws : Slice Std.U32) (few : ws.val.length < 2^32) :
    Gives (bald_gc_unwind.arm_records (σ := σ) call symbols ⟨ws⟩ section_of) fun g =>
      g.fdes.val.map (fun fde => (fde.func,UnwindPass.of g fde)) = rows look ws.val ∧ UnwindPass.Fits g ∧
        g.fdes.val.length ≤ ws.val.length := by
  unfold bald_gc_unwind.arm_records
  refine .step fun _ _ => .step fun _ _ => .step fun out loop_ => .ret ?_
  revert loop_
  suffices Gives (bald_gc_unwind.arm_records_loop1 (σ := σ) call symbols section_of _ _ _ ws) (fun out =>
      out.1.val.map (fun fde => (fde.func,UnwindPass.of ⟨out.1,out.2⟩ fde)) = rows look ws.val ∧ UnwindPass.Fits ⟨out.1,out.2⟩ ∧
        out.1.val.length ≤ ws.val.length) from this out
  unfold bald_gc_unwind.arm_records_loop1
  refine .loops (fun x => x.1.val.map (fun fde => (fde.func,UnwindPass.of ⟨x.1,x.2.1⟩ fde)) ++ rows look x.2.2.2.val = rows look ws.val ∧
    UnwindPass.Fits ⟨x.1,x.2.1⟩ ∧ x.1.val.length + x.2.1.val.length + x.2.2.2.val.length ≤ ws.val.length) (fun x here => ?_)
    ⟨by simp,by intro f mem; simp at mem,by simp⟩
  obtain ⟨fdes,lsdas,s,left⟩ := x
  obtain ⟨so_far,fits,room⟩ := here
  dsimp only at so_far fits room
  unfold bald_gc_unwind.arm_records_loop1.body
  dsimp only
  refine .step fun r next => ?_
  have one := read_exact casts left _ next
  obtain ⟨o,fr⟩ := r
  cases o with
  | none =>
    dsimp only at one
    have last : fdes.val.length ≤ ws.val.length := by omega
    refine .ret ⟨?_,fits,last⟩
    simpa [rows,one] using so_far
  | some p =>
    obtain ⟨function,names⟩ := p
    obtain ⟨one,shorter,-⟩ := one
    dsimp only at one shorter
    refine .step fun x _ => .step fun y skip => ?_
    -- The hint for the processor changes nothing.
    have y_ : y.2 = fr := by
      obtain ⟨o1,ahead⟩ := x
      cases o1 with
      | none => rw [← ok_injective skip]
      | some p1 =>
        obtain ⟨_,_,skip⟩ := ScanFrames.split skip
        obtain ⟨_,_,skip⟩ := ScanFrames.split skip
        obtain ⟨_,_,skip⟩ := ScanFrames.split skip
        rw [← ok_injective skip]
    obtain ⟨ahead1,fr1⟩ := y
    dsimp only at y_
    subst y_
    have cut : rows look left.val = ((look function).map (·,names.val.filterMap look)).toList ++ rows look fr1.words.val := by
      rw [rows,one,List.filterMap_cons]
      cases look function <;> rfl
    refine .step fun o found => ?_
    rw [reads _ _ found]
    cases known : look function with
    | none =>
      have last : fdes.val.length + lsdas.val.length + fr1.words.val.length ≤ ws.val.length := by omega
      refine .ret ⟨?_,fits,last⟩
      rw [cut,known] at so_far
      simpa using so_far
    | some func =>
      dsimp only
      refine .step fun it fresh => .step fun v2 found => ?_
      have more := names_exact call section_of look reads names it (by rw [← ok_injective fresh]; exact ⟨rfl,rfl⟩) lsdas _ found
      have few_names := (names.val.length_filterMap_le look)
      have size (v : alloc.vec.Vec InputSectionId) : (alloc.vec.Vec.len v).val = v.val.length := by simp
      have length : v2.val.length = lsdas.val.length + (names.val.filterMap look).length := by rw [more,List.length_append]
      obtain ⟨n,sub,wsub,n_⟩ := Straight.minusSize (alloc.vec.Vec.len v2) (alloc.vec.Vec.len lsdas) (by rw [size,size]; omega)
      have n_ : n.val = (names.val.filterMap look).length := by rw [n_,size,size]; omega
      have narrow (n : Std.Usize) (h : n.val < 2^32) : (UScalar.cast .U32 n : Std.U32).val = n.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
      simp only [sub,wsub,lift,bind_ok]
      refine .step fun v3 push => .ret ?_
      have push := pushed _ push
      have old (fde : Fde) (mem : fde ∈ fdes.val) : UnwindPass.of ⟨v3,v2⟩ fde = UnwindPass.of ⟨fdes,lsdas⟩ fde := by
        have inside : fde.lsda_start.val + fde.lsda_len.val ≤ lsdas.val.length := fits fde mem
        unfold UnwindPass.of
        dsimp only
        rw [more,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]
      have start : (UScalar.cast .U32 (alloc.vec.Vec.len lsdas) : Std.U32).val = lsdas.val.length := by rw [narrow _ (by rw [size]; omega),size]
      have count : (UScalar.cast .U32 n : Std.U32).val = (names.val.filterMap look).length := by rw [narrow _ (by omega),n_]
      refine ⟨?_,?_,?_⟩
      · dsimp only
        rw [← so_far,cut,known,push]
        have new : UnwindPass.of ⟨v3,v2⟩ ⟨func,UScalar.cast .U32 (alloc.vec.Vec.len lsdas),UScalar.cast .U32 n⟩ = names.val.filterMap look := by
          unfold UnwindPass.of
          dsimp only
          rw [start,count,more]
          simp
        simp only [List.map_append,List.map_singleton,new,Option.map_some,Option.toList_some,List.append_assoc]
        congr 1
        exact List.map_congr_left fun fde mem => by rw [old fde mem]
      · intro fde mem
        dsimp only at mem ⊢
        rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · have : fde.lsda_start.val + fde.lsda_len.val ≤ lsdas.val.length := fits fde mem
          omega
        · cases List.mem_singleton.mp mem
          rw [start,count,length]
      · dsimp only
        rw [push,length,List.length_append,List.length_singleton]
        omega

/-- So a section keeps another one in the group exactly if a record of the stream says so. -/
theorem keeps_exact {g : ArmedFdeGroup} {look : Std.U32 → Option InputSectionId} {ws : List Std.U32}
    (is : g.fdes.val.map (fun fde => (fde.func,UnwindPass.of g fde)) = rows look ws) (a b : InputSectionId) :
    UnwindPass.Keeps g a b ↔ ∃ r ∈ parse ws, look r.1 = some a ∧ ∃ n ∈ r.2, look n = some b := by
  have : UnwindPass.Keeps g a b ↔ ∃ x ∈ rows look ws, x.1 = a ∧ b ∈ x.2 := by
    rw [← is]
    simp [UnwindPass.Keeps]
  rw [this]
  constructor
  · rintro ⟨x,mem,rfl,of_⟩
    obtain ⟨r,listed,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨s,known,rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨n,there,is⟩ := List.mem_filterMap.mp of_
    exact ⟨r,listed,known,n,there,is⟩
  · rintro ⟨r,mem,known,n,there,is⟩
    exact ⟨_,List.mem_filterMap.mpr ⟨r,mem,by rw [known]; rfl⟩,rfl,List.mem_filterMap.mpr ⟨n,there,is⟩⟩

#print axioms read_exact
#print axioms records_armed
#print axioms keeps_exact
end ArmedRecords
