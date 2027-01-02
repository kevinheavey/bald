import LayoutDynInputs
import LoopRounds
import AllPaths
import Straight
/-! Which sites of absolute addresses are left for the loader, after those that name something that the output doesn't have. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem target_read (ps : Slice bald_layout_placement.Placement) (i : Std.Usize) {y : bald_layout_placement.PlacementTarget}
    (read : bald_layout_placement.Placements.target ps i = ok y) : ∃ p, Slice.index_usize ps i = ok p ∧ p.out_sec = y := by
  unfold bald_layout_placement.Placements.target at read
  cases h : Slice.index_usize ps i <;> simp [h] at read
  exact ⟨_,rfl,read⟩

/-- The symbol that the relocation at this site names. -/
def named (o : ObjectFile (σ := σ)) (s : SectionRelocationId) : Result (Option Std.Usize) := do
  let place ← SectionRelocationId.impl.section s
  let i ← bald_input_types.SectionId.index place
  let table ← ObjectFile.relas_for o i
  match table with
  | .Err _ => ok none
  | .Ok rows =>
    let row ← SectionRelocationId.impl.relocation s
    let j ← bald_input_types.RelocationId.index row
    let r ← bald_reloc_records.Relocations.at rows j
    let n ← bald_elf_abi.Rela.sym r
    ok (some (UScalar.cast .Usize n))

/-- What a test says of the symbol at this site. -/
def passes {T : Type} (inst : core.ops.function.FnMut T Std.Usize Bool) (k : T) (o : ObjectFile (σ := σ)) (s : SectionRelocationId) : Bool :=
  match (named o s).match with
  | .ok (some n) => (match (inst.call_mut k n).match with | .ok (b,_) => b | _ => true)
  | _ => true

theorem looped_ {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {P : β → Prop}
    (h : Every (body x) fun c => match c with | .cont y => Every (loop body y) P | .done y => P y) : Every (loop body x) P := by
  rw [loop.eq_1]
  refine Every.step fun c run => ?_
  have := h c run
  cases c <;> simp only at this ⊢
  · exact this
  · exact Every.value this

theorem written_ {T : Type} (v : alloc.vec.Vec T) (w : Std.Usize) (h : w.val < v.val.length) :
    ∃ e, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v w = ok (e,v.set w) := by
  obtain ⟨⟨e,_⟩,run,_,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v w h)
  exact ⟨e,by rw [alloc.vec.Vec.index_mut_slice_index,run]⟩

/-- The rounds, with the fields of the file that the loop takes apart. -/
abbrev rounds {T : Type} (inst : core.ops.function.FnMut T Std.Usize Bool) (o : ObjectFile (σ := σ)) (it : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec SectionRelocationId) (k : T)
    (place : Std.Usize) (rows : Option bald_reloc_records.Relocations) (w : Std.Usize) :=
  bald_reloc_recovery.excluded.retain_by_symbol_loop inst o it o.cache_record o.e_machine o.elf32 o.big_endian o.e_flags o.origin o.name_flags o.section_features o.common_storage
    o.has_deplibs o.attributes_section o.first_global o.local_frames o.relas o.alloc_rela_count o.copied_bytes o.section_sizes o.merge_bytes o.versioned_globals o.symbol_features o.has_merge_symbol
    o.may_have_link_order o.unknown_alloc_type o.nonalloc_relocations o.decompressed v k place rows w

/-- The end of a round, once the relocations of the section are known. `plus` is the addition of the translation, which is another one without overflow checks. -/
def last_ {T : Type} (inst : core.ops.function.FnMut T Std.Usize Bool) (v : alloc.vec.Vec SectionRelocationId) (k : T) (w : Std.Usize) (site : SectionRelocationId)
    (next : core.ops.range.Range Std.Usize) (place : Std.Usize) (r : bald_reloc_records.Relocations) (plus : Std.Usize → Result Std.Usize) : Result (ControlFlow (core.ops.range.Range Std.Usize × alloc.vec.Vec SectionRelocationId ×
      T × Std.Usize × Option bald_reloc_records.Relocations × Std.Usize) (core.result.Result Unit anyhow.Error × alloc.vec.Vec SectionRelocationId)) := do
  let ri ← SectionRelocationId.impl.relocation site
  let i7 ← bald_input_types.RelocationId.index ri
  let r1 ← bald_reloc_records.Relocations.at r i7
  let i8 ← bald_elf_abi.Rela.sym r1
  let symbol ← lift (UScalar.cast .Usize i8)
  let (b8, keep1) ← inst.call_mut k symbol
  if b8 then
    let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SectionRelocationId) v w
    let written1 ← plus w
    let sites1 := index_mut_back site
    ok (cont (next, sites1, keep1, place, some r, written1))
  else ok (cont (next, v, keep1, place, some r, w))

/-- These are the sites whose symbol passes the test, in their order, and every site names a symbol. -/
structure Right {T : Type} (inst : core.ops.function.FnMut T Std.Usize Bool) (k : T) (o : ObjectFile (σ := σ)) (sites left : List SectionRelocationId) : Prop where
  is : left = sites.filter (passes inst k o)
  names : ∀ s ∈ sites, ∃ n b, named o s = ok (some n) ∧ inst.call_mut k n = ok (b,k)

/-- **`retain_by_symbol` keeps the sites whose symbol passes the test**, in their order, and every site names a symbol. The test must not remember anything. -/
theorem kept {T : Type} (inst : core.ops.function.FnMut T Std.Usize Bool) (o : ObjectFile (σ := σ)) (sites : alloc.vec.Vec SectionRelocationId) (k : T)
    (own : ∀ n, Every (inst.call_mut k n) fun r => r.2 = k) :
    Every (bald_reloc_recovery.excluded.retain_by_symbol inst o sites k) fun r => r.1 = .Ok () →
      Right inst k o sites.val r.2.val := by
  have round : ∀ (left : Nat) (a : Std.Usize) (v : alloc.vec.Vec SectionRelocationId) (place : Std.Usize) (rows : Option bald_reloc_records.Relocations) (w : Std.Usize),
      a.val + left = sites.val.length → v.val.length = sites.val.length → w.val ≤ a.val → v.val.drop a.val = sites.val.drop a.val →
      v.val.take w.val = (sites.val.take a.val).filter (passes inst k o) → (∀ r, rows = some r → ObjectFile.relas_for o place = ok (.Ok r)) →
      (∀ s ∈ sites.val.take a.val, ∃ n b, named o s = ok (some n) ∧ inst.call_mut k n = ok (b,k)) →
      Every (rounds inst o ⟨a,alloc.vec.Vec.len sites⟩ v k place rows w) fun r => r.1 = .Ok () →
        Right inst k o sites.val r.2.val := by
    intro left
    induction left with
    | zero =>
      intro a v place rows w here long before rest done_ cache good
      have all : a.val = sites.val.length := by omega
      unfold rounds bald_reloc_recovery.excluded.retain_by_symbol_loop
      refine looped_ ?_
      simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body]
      refine Every.known (LoopRounds.noNumber a _ (by simp; omega)) ?_
      obtain ⟨z,cut,vz⟩ := Straight.result (alloc.vec.Vec.truncate_spec v w)
      refine Every.known cut (Every.value fun _ => ?_)
      rw [all,List.take_length] at done_ good
      refine ⟨?_,good⟩
      exact Eq.trans vz done_
    | succ left ih =>
      intro a v place rows w here long before rest done_ cache good
      have at_ : a.val < sites.val.length := by omega
      obtain ⟨a',next_,step⟩ := LoopRounds.number a (alloc.vec.Vec.len sites) (by simpa using at_)
      have split_ : sites.val.take a'.val = sites.val.take a.val ++ [sites.val[a.val]] := by rw [next_,List.take_succ_eq_append_getElem at_]
      have still : v.val[a.val]'(by omega) = sites.val[a.val] := by
        have := congrArg (·[0]?) rest
        simpa [List.getElem?_drop,List.getElem?_eq_getElem,at_,long] using this
      have moved : v.val.drop a'.val = sites.val.drop a'.val := by
        rw [next_,← List.drop_drop,← List.drop_drop,rest]
      obtain ⟨w1,plus1,plus2,wv⟩ := Straight.plusSize w 1#usize (by have := sites.property; scalar_tac)
      have rest_ : ∀ (plus : Std.Usize → Result Std.Usize), plus w = ok w1 → ∀ (place place' : Std.Usize) (r : bald_reloc_records.Relocations) (si : bald_input_types.SectionId), SectionRelocationId.impl.section sites.val[a.val] = ok si →
          bald_input_types.SectionId.index si = ok place → place' = place → ObjectFile.relas_for o place = ok (.Ok r) →
          Every (last_ inst v k w sites.val[a.val] ⟨a',alloc.vec.Vec.len sites⟩ place' r plus)
            (fun c => match c with
              | cont (it,v,k_,place,rows,w) => Every (rounds inst o it v k_ place rows w) fun r => r.1 = .Ok () →
                  Right inst k o sites.val r.2.val
              | done r => r.1 = .Ok () → Right inst k o sites.val r.2.val) := by
        intro plus sum place place' r si e1 e2 e0 e3
        subst e0
        unfold last_
        refine Every.step fun ri e4 => Every.step fun i7 e5 => Every.step fun r1 e6 => Every.step fun i8 e7 => Every.known rfl ?_
        have name_ : named o sites.val[a.val] = ok (some (UScalar.cast .Usize i8)) := by simp [named,e1,e2,e3,e4,e5,e6,e7]
        refine Every.step fun (b',k') e9 => ?_
        have is_ : k = k' := (own _ _ e9).symm
        subst is_
        have pass_ : passes inst k o sites.val[a.val] = b' := by simp [passes,name_,e9]
        have good' : ∀ s ∈ sites.val.take a'.val, ∃ n b, named o s = ok (some n) ∧ inst.call_mut k n = ok (b,k) := by
          rw [split_]
          intro s m
          rcases List.mem_append.1 m with m | m
          · exact good s m
          · rw [List.mem_singleton.1 m]; exact ⟨_,_,name_,e9⟩
        have cache' : ∀ x, some r = some x → ObjectFile.relas_for o place' = ok (.Ok x) := by rintro _ ⟨⟩; exact e3
        cases b' with
        | true =>
          simp only [ite_true]
          obtain ⟨e,put⟩ := written_ v w (by omega)
          refine Every.known put ?_
          refine Every.known sum (Every.value ?_)
          have wv : w1.val = w.val + 1 := by simpa using wv
          refine ih a' _ place' _ w1 (by omega) (by simpa using long) (by omega) ?_ ?_ cache' good'
          · rw [← moved]; simp only [alloc.vec.Vec.set_val_eq]; exact List.drop_set_of_lt (by omega)
          · rw [split_,List.filter_append,wv]
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.take_succ_eq_append_getElem (by simp; omega),List.take_set_of_le (by omega)]
            simp [pass_,done_]
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          refine Every.value ?_
          refine ih a' v place' _ w (by omega) long (by omega) moved ?_ cache' good'
          rw [split_,List.filter_append,done_]; simp [pass_]
      unfold rounds bald_reloc_recovery.excluded.retain_by_symbol_loop
      refine looped_ ?_
      simp only [bald_reloc_recovery.excluded.retain_by_symbol_loop.body]
      refine Every.known step ?_
      have read_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SectionRelocationId) v a = ok sites.val[a.val] := by
        rw [alloc.vec.Vec.index_slice_index]
        obtain ⟨x,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v a (by show a.val < v.val.length; omega))
        rw [run,is]; simp [still]
      refine Every.known read_ (Every.step fun si e1 => Every.step fun i6 e2 => ?_)
      refine Every.either (fun other => ?_) (fun one => ?_)
      · refine Every.known e2 (Every.step fun q e3 => ?_)
        cases q with
        | Err e => exact Every.known rfl (Every.step fun x run => Every.value fun no => by
          simp only at no
          subst no
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at run)
        | Ok r =>
          refine Every.known rfl (Every.known rfl (Every.known rfl ?_))
          first
          | (refine (rest_ (fun w => w + 1#usize) plus1 i6 i6 r si e1 e2 rfl e3).imp fun c h => ?_; rcases c with ⟨_,_,_,_,_,_⟩ | _ <;> exact h)
          | (refine (rest_ (fun w => lift (Std.Usize.wrapping_add w 1#usize)) (by simp only [lift,plus2]) i6 i6 r si e1 e2 rfl e3).imp fun c h => ?_; rcases c with ⟨_,_,_,_,_,_⟩ | _ <;> exact h)
      · have one : place = i6 := UScalar.eq_of_val_eq (by simpa using one)
        cases rows with
        | none => exact Every.known rfl (Every.step fun x no => by simp [core.option.Option.unwrap] at no)
        | some r =>
          refine Every.known rfl (Every.known rfl ?_)
          first
          | (refine (rest_ (fun w => w + 1#usize) plus1 i6 place r si e1 e2 one (by rw [← one]; exact cache r rfl)).imp fun c h => ?_; rcases c with ⟨_,_,_,_,_,_⟩ | _ <;> exact h)
          | (refine (rest_ (fun w => lift (Std.Usize.wrapping_add w 1#usize)) (by simp only [lift,plus2]) i6 place r si e1 e2 one (by rw [← one]; exact cache r rfl)).imp fun c h => ?_; rcases c with ⟨_,_,_,_,_,_⟩ | _ <;> exact h)
  intro r run
  unfold bald_reloc_recovery.excluded.retain_by_symbol at run
  exact round sites.val.length 0#usize sites core.num.Usize.MAX none 0#usize (by simp) rfl (by simp) rfl (by simp) (by simp) (by simp) r run

/-- What a step leaves of the sites: in their order, those that name nothing that is gone. -/
structure Leaves (o : ObjectFile (σ := σ)) (Gone : Std.Usize → Prop) (sites left : List SectionRelocationId) : Prop where
  order : left.Sublist sites
  /-- A site that is left out names something that is gone. -/
  out : ∀ s ∈ sites, s ∉ left → ∃ n, named o s = ok (some n) ∧ Gone n
  /-- One that is left names nothing that is gone. -/
  stays : ∀ s ∈ left, ∀ n, named o s = ok (some n) → ¬ Gone n

/-- `retain_by_symbol` with a test that asks for `Gone`. -/
theorem leaves {T : Type} {inst : core.ops.function.FnMut T Std.Usize Bool} {o : ObjectFile (σ := σ)} {sites : alloc.vec.Vec SectionRelocationId} {k : T} {Gone : Std.Usize → Prop}
    (asks : ∀ n, Every (inst.call_mut k n) fun r => r.2 = k ∧ (r.1 = false ↔ Gone n)) :
    Every (bald_reloc_recovery.excluded.retain_by_symbol inst o sites k) fun r => r.1 = .Ok () → Leaves o Gone sites.val r.2.val := by
  refine (kept inst o sites k fun n => (asks n).imp fun _ h => h.1).imp fun r h fine => ?_
  obtain ⟨is,all⟩ := h fine
  have test : ∀ s ∈ sites.val, ∃ n, named o s = ok (some n) ∧ (passes inst k o s = false ↔ Gone n) := by
    intro s m
    obtain ⟨n,b,e1,e2⟩ := all s m
    exact ⟨n,e1,by simpa [passes,e1,e2] using (asks n _ e2).2⟩
  refine ⟨by rw [is]; exact List.filter_sublist,fun s m no => ?_,fun s m n e => ?_⟩
  · obtain ⟨n,e1,e2⟩ := test s m
    refine ⟨n,e1,e2.1 ?_⟩
    rw [is,List.mem_filter] at no
    simpa [m] using no
  · rw [is,List.mem_filter] at m
    obtain ⟨n',e1,e2⟩ := test s m.1
    rw [e,ok.injEq,Option.some.injEq] at e1; subst e1
    rw [← e2,m.2]; simp
#print axioms kept
#print axioms leaves
end DroppedSites
