import ReturnsGroups
import GroupTables
import GroupShards

/-! Listing the section groups, copying their words and sorting them returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_types (SectionId ComdatGroup ComdatGroupId)
open bald_input_parse_tables bald_input_parse_groups
-- Each overflow mode needs one of two tactics, and only one mode needs the bounds.
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

theorem places_returns {hd : Headers} {ids : Slice SectionId}
    (fits : ∀ x ∈ hd.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ hd.data.val.length)
    (groups : ∀ id ∈ ids.val, ∃ x, hd.sections.val[id.val]? = some x ∧ x.sh_type.val = 17)
    {lld : Bool} (roomy : ids.val.length * hd.data.val.length ≤ Std.Usize.max) : Returns (places (σ := σ) hd ids lld) := by
  have groups' : ∀ id ∈ ids.val, ∀ x, hd.sections.val[id.val]? = some x → x.sh_type.val = 17 := by
    intro id mem x get
    obtain ⟨y,get',kind⟩ := groups id mem
    cases get.symm.trans get'
    exact kind
  unfold places
  refine step value fun it into => ?_
  cases same into
  unfold places_loop
  refine looped (fun x => ∃ k, x.1 = ⟨ids,k⟩ ∧ k ≤ ids.val.length ∧
      Listing hd.data.val hd.sections.val lld (ids.val.take k) x.2.1.val x.2.2.val ∧ x.2.2.val ≤ k * hd.data.val.length)
    (fun x => ids.val.length - x.1.i) ?_ ?_ _
    ⟨0,rfl,Nat.zero_le _,⟨by simp [wanted,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [Spaced,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]⟩,by simp⟩
  · rintro ⟨it,ps,words⟩ ⟨k,at_,le,inv,bound⟩
    dsimp only at at_ inv bound ⊢
    subst at_
    unfold places_loop.body
    refine step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨id,rfl,here,_⟩ := take_ok run
    · exact value
    dsimp only at here
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨x,get,kind⟩ := groups id (List.mem_of_getElem? here)
    have fit := fits x (List.mem_of_getElem? get) kind
    have room := hd.data.property
    obtain ⟨there,is⟩ := List.getElem?_eq_some_iff.mp get
    refine step value fun i number_ => ?_
    have number_ := number_ok number_
    refine step (slot_there (by omega)) fun x' at_ => ?_
    have at_ := at_ok at_
    rw [number_,get] at at_
    cases at_
    refine step quarter_returns fun q quot => ?_
    have quot := quotient quot
    refine step value fun n cast => ?_
    cases same cast
    have count : (UScalar.cast .Usize q : Std.Usize).val = x.sh_size.val/4 := by rw [narrowed (by omega),quot]
    have few : ps.val.length ≤ k := by
      rw [← List.length_map (·.section),inv.sections]
      exact (List.length_filter_le _ _).trans (by simp)
    have more : words.val + (UScalar.cast .Usize q : Std.Usize).val ≤ Std.Usize.max := by
      rw [count]
      have : (k+1) * hd.data.val.length ≤ ids.val.length * hd.data.val.length := Nat.mul_le_mul_right _ lt
      rw [Nat.succ_mul] at this
      omega
    have space := ids.property
    refine either (fun _ => either (fun _ => ?_) (fun _ => value)) (fun _ => ?_)
    all_goals
      refine step bytes_returns fun o1 _ => ?_
      refine step ?_ fun r _ => ?_
      · split
        · exact value
        · refine step (Quiet.bald_input_parse_groups_is_aligned _) fun _ _ => ?_
          exact step (either (fun _ => value) (fun _ => value)) fun _ _ => value
      obtain ⟨it2,copy⟩ := r
      refine step (either (fun _ => by first | exact plus (by scalar_tac) | exact value) (fun _ => value)) fun _ _ => ?_
      exact step (push_returns (by omega)) fun _ _ => value
  · rintro ⟨it,ps,words⟩ y ⟨k,at_,le,inv,bound⟩ run
    obtain ⟨e,_⟩ | ⟨ps',words',e,lt,new,more⟩ := place_step fits groups' roomy at_ le inv bound run
    · cases e
    · cases e
      cases at_
      exact ⟨⟨k+1,rfl,lt,new,more⟩,by dsimp only at *; omega⟩

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem words_copy_returns {bytes : Slice Std.U8} {out : Slice Std.U32} {n : Nat} (whole : bytes.val.length = n*4) (fits : n ≤ out.val.length) :
    Returns (copy_words bytes out) := by
  unfold copy_words
  refine step ?_ fun p parts => ?_
  · unfold core.slice.Slice.as_chunks
    exact either (fun no => by simp at no) (fun _ => value)
  obtain ⟨w,rest⟩ := p
  unfold core.slice.Slice.as_chunks at parts
  replace parts := (tested parts).resolve_left fun ⟨no,_⟩ => by simp at no
  obtain ⟨_,parts⟩ := parts
  cases same parts
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have count : bytes.val.length / 4 = n := by omega
  generalize wd : (Slice.from (List.ofFn _) _ : Slice (Std.Array Std.U8 4#usize)) = w at *
  have len : w.val.length = n := by rw [← wd]; simp [count]
  have each_ : ∀ (i : Nat) x, w.val[i]? = some x → x.val = Stub.field bytes.val (i*4) 4 := by
    intro i x here
    rw [← wd] at here
    simp only [Slice.from_val,List.getElem?_ofFn] at here
    split at here
    · cases here; simp [Stub.field]
    · cases here
  refine step ?_ fun c cut => ?_
  · simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
    split
    · exact value
    · rename_i no
      exact (no (by show w.val.length ≤ out.val.length; omega)).elim
  obtain ⟨part,back⟩ := c
  simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at cut
  replace cut := (tested cut).resolve_right fun ⟨_,no⟩ => by simp at no
  obtain ⟨_,cut⟩ := cut
  cases same cut
  refine step value fun i iter => step value fun it enum => ?_
  cases same iter
  cases same enum
  refine step ?_ fun _ _ => value
  unfold copy_words_loop
  refine looped (Copied bytes.val w n) (fun x => n - x.1.count.val) ?_ (word_step len each_) _
    ⟨0,Nat.zero_le _,⟨rfl,rfl⟩,by simp [List.slice,len]; omega,fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  rintro ⟨it,o⟩ ⟨k,le,at_,size,_⟩
  dsimp only at at_ size ⊢
  unfold copy_words_loop.body
  refine step (next_returns at_) fun r run => ?_
  obtain ⟨e,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,_⟩ := next_ok at_ run
  · exact value
  · have := (List.getElem?_eq_some_iff.mp here).1
    refine step value fun _ _ => ?_
    exact step (store_returns (by omega)) fun _ _ => value

omit [Calls σ] [Quiet σ] in
theorem copies_returns {storage} {hd : Headers} {lld ids} {ps : Slice Place} {words : Std.Usize}
    (fits : ∀ x ∈ hd.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ hd.data.val.length)
    (groups : ∀ id ∈ ids, ∃ x, hd.sections.val[id.val]? = some x ∧ x.sh_type.val = 17)
    (placed : Listing hd.data.val hd.sections.val lld ids ps.val words.val) : Returns (copies (σ := σ) storage hd ps words) := by
  have member : ∀ p ∈ ps.val, p.section ∈ ids := by
    intro p mem
    have : p.section ∈ ps.val.map (·.section) := List.mem_map_of_mem mem
    rw [placed.sections] at this
    exact (List.mem_filter.mp this).1
  have small : ∀ p ∈ ps.val, ∀ x, hd.sections.val[p.section.val]? = some x → x.sh_size.val ≤ hd.data.val.length := by
    intro p mem x get
    obtain ⟨y,get',kind⟩ := groups _ (member p mem)
    cases get.symm.trans get'
    exact fits x (List.mem_of_getElem? get) kind
  unfold copies
  refine either (fun _ => value) (fun _ => ?_)
  refine step value fun blank zeros => step value fun it into => ?_
  cases same into
  have size : blank.val.length = words.val := by cases same zeros; simp
  unfold copies_loop
  refine looped (fun x => ∃ k mid, x.1 = ⟨ps,k⟩ ∧ x.2.val.length = words.val ∧
      Spaced (wordsIn hd.sections.val) (ps.val.drop k) mid words.val ∧ ∀ p ∈ ps.val.take k, Right hd.data hd.sections.val x.2.val mid p)
    (fun x => ps.val.length - x.1.i) ?_ ?_ _ ⟨0,0,rfl,size,by simpa using placed.spaced,by simp⟩
  · rintro ⟨it,o⟩ ⟨k,mid,at_,len,rest,_⟩
    dsimp only at at_ len rest ⊢
    subst at_
    unfold copies_loop.body
    refine step iter_returns fun r run => ?_
    obtain ⟨e,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨p,rfl,here,_⟩ := take_ok run
    · exact value
    dsimp only at here
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
    have mem := List.mem_of_getElem? here
    obtain ⟨x,get,_⟩ := groups _ (member p mem)
    obtain ⟨there,_⟩ := List.getElem?_eq_some_iff.mp get
    have fit := small p mem x get
    have room := hd.data.property
    refine step value fun i number_ => ?_
    have number_ := number_ok number_
    refine step (slot_there (by omega)) fun x' at_ => ?_
    have at_ := at_ok at_
    rw [number_,get] at at_
    cases at_
    cases c : p.copy with
    | none => exact value
    | some start =>
      rw [List.drop_eq_getElem_cons lt,eq] at rest
      unfold Spaced at rest
      rw [c] at rest
      obtain ⟨begins,rest⟩ := rest
      have wide : wordsIn hd.sections.val p.section = x.sh_size.val/4 := by simp [wordsIn,get]
      rw [wide] at rest
      have top := rest.le
      obtain ⟨x',get',inside⟩ := placed.stored p mem start c
      cases get.symm.trans get'
      unfold Stored at inside
      refine step quarter_returns fun q quot => ?_
      have quot := quotient quot
      refine step value fun n cast => ?_
      cases same cast
      have count : (UScalar.cast .Usize q : Std.Usize).val = x.sh_size.val/4 := by rw [narrowed (by omega),quot]
      refine step bytes_returns fun o1 found => ?_
      cases o1 with
      | none => exact value
      | some bytes =>
        obtain ⟨_,whole⟩ := bytes_ok found
        rw [count] at whole
        refine step ?_ fun c' cut => ?_
        · simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
          split
          · exact value
          · rename_i no
            exact (no (by show start.val ≤ o.val.length; omega)).elim
        obtain ⟨tail_,back⟩ := c'
        simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at cut
        replace cut := (tested cut).resolve_right fun ⟨_,no⟩ => by simp at no
        obtain ⟨_,cut⟩ := cut
        cases same cut
        exact step (words_copy_returns (n := x.sh_size.val/4) (by
          rw [whole]; simp only [Stub.field,List.length_take,List.length_drop]; omega) (by simp; omega)) fun _ _ => value
  · rintro ⟨it,o⟩ y ⟨k,mid,at_,len,rest,inv⟩ run
    dsimp only at at_ len rest inv
    obtain ⟨e,_⟩ | ⟨o',mid',e,lt,len',rest,inv⟩ := copy_step small placed.stored at_ (len.symm ▸ rest) inv run
    · cases e
    · cases e
      cases at_
      exact ⟨⟨k+1,mid',rfl,len'.trans len,len ▸ rest,inv⟩,by dsimp only; omega⟩

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem slot_returns {S : Type} {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut S)}
    (room : it.iter.i < it.iter.slice.val.length → it.count.val < Std.Usize.max) : Returns
    (core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut S) it) := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next]
  by_cases lt : it.iter.i < it.iter.slice.val.length
  · simp only [show it.iter.i < it.iter.slice.len.val from lt,_root_.dite_true]
    exact step value fun _ e => by cases same e; exact step (one_more (room lt)) fun _ _ => value
  · simp only [show ¬it.iter.i < it.iter.slice.len.val from lt,_root_.dite_false]
    exact step value fun _ e => by cases same e; exact value

omit [Calls σ] [Quiet σ] in
/-- Filling a part of the arena returns if the closure does for each index. -/
theorem fill_returns {T E F : Type} {copy_ : core.marker.Copy T} {inst : core.ops.function.FnMut F Std.Usize (core.result.Result T E)}
    {storage : bald_input_storage.LinkStorage (σ := σ)} {n : Std.Usize} {f : F}
    (keeps : ∀ i r g, inst.call_mut f i = ok (r,g) → g = f) (makes : ∀ i : Std.Usize, i.val < n.val → Returns (inst.call_mut f i)) :
    Returns (bald_input_storage.LinkStorage.try_fill copy_ inst storage n f) := by
  unfold bald_input_storage.LinkStorage.try_fill
  refine either (fun _ => by through) (fun _ => ?_)
  refine step ?_ fun slots room => ?_
  · unfold bald_input_storage.LinkStorage.with_arena
      bald_input_storage.LinkStorage.try_fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut4LinkArenaMut2SliceMaybeUninit
      bald_input_storage.LinkStorage.try_fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut4LinkArenaMut2SliceMaybeUninit.call_once
      bald_input_storage.LinkArena.slice_uninit
    through
  have size : slots.val.length = n.val := by
    simp [bald_input_storage.LinkStorage.with_arena,
      bald_input_storage.LinkStorage.try_fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut4LinkArenaMut2SliceMaybeUninit.call_once,
      bald_input_storage.LinkArena.slice_uninit] at room
    rw [← room]
    simp
  refine step value fun pair begun => ?_
  cases same begun
  refine step value fun pair begun => ?_
  cases same begun
  unfold bald_input_storage.LinkStorage.try_fill_loop
  refine looped (fun a => ∃ xs, Filled inst f n.val a.1 a.2.1 a.2.2 xs) (fun a => n.val - a.1.iter.i) ?_ (fill_step keeps) _
    ⟨[],⟨rfl,fun i x get => by simp at get,size,rfl,rfl,Nat.zero_le _,fun e _ => by simp⟩⟩
  rintro ⟨it,back,g⟩ ⟨xs,inv⟩
  have place : it.iter.i = xs.length := inv.at_
  have slots_ : it.iter.slice.val.length = n.val := inv.slots
  have count : it.count.val = xs.length := inv.count
  have top := it.iter.slice.property
  unfold bald_input_storage.LinkStorage.try_fill_loop.body
  refine step (slot_returns fun lt => by omega) fun r run => ?_
  obtain ⟨o,it',restore⟩ := r
  obtain ⟨rfl,over,still,none_⟩ | ⟨x,rfl,lt,_⟩ := slot_step run
  · refine step ?_ fun _ _ => value
    have inside : xs.length ≤ n.val := inv.inside
    have full : (back (restore it' none)).iter.slice.val = xs.map some := by
      rw [none_,inv.writes _ (by rw [still]; exact slots_),still]
      simp; omega
    unfold core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref
    split
    · exact value
    · rename_i no
      exact (no (by
        show (back (restore it' none)).iter.slice.val.all _ = true
        rw [full]
        simp)).elim
  · cases inv.same
    refine step (makes _ (by omega)) fun r _ => ?_
    obtain ⟨r,g'⟩ := r
    refine step branch fun cf _ => ?_
    cases cf with
    | Continue _ => exact step value fun _ _ => value
    | Break _ => exact step (by called) fun _ _ => value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem array_store_returns {T : Type} {n : Std.Usize} {a : Std.Array T n} {i : Std.Usize} {x} (h : i.val < n.val) :
    Returns (Array.update a i x) := by
  unfold Array.update
  rw [show a[i]? = some (a.val[i.val]'(by simpa using h)) by simp [h]]
  exact value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem range_next_returns {it} :
    Returns (core.iter.range.IteratorRange.next core.iter.range.StepUsize it) := by
  by_cases lt : it.start.val < it.end.val
  · exact specified (core.iter.range.IteratorRange.next_Usize_some_spec it lt)
  · exact specified (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))

omit [Calls σ] [Quiet σ] in
theorem sort_returns {storage} {groups : Slice ComdatGroup} (small : ∀ g ∈ groups.val, g.shard.val < 16) (few : groups.val.length < 2^32) :
    Returns (by_shard (σ := σ) storage groups) := by
  have length : (shards groups).length = groups.val.length := by simp [shards]
  have small_ : ∀ s ∈ shards groups, s < 16 := by simpa [shards] using small
  have shard {g : ComdatGroup} (mem : g ∈ groups.val) {i} (h : ComdatGroup.shard_index g = ok i) : i.val < 16 := by
    rw [shard_ok h]; exact small g mem
  unfold by_shard
  refine step value fun it into => ?_
  refine step ?_ fun counts first => ?_
  · unfold by_shard_loop0
    refine looped (Counts groups) (fun x => groups.val.length - x.1.i) ?_ (count_step few) _
      ⟨by cases same into; rfl,by cases same into; exact Nat.zero_le _,fun s lt => ⟨0#u32,by interval_cases s <;> simp [Array.repeat],by cases same into; simp [mine]⟩⟩
    rintro ⟨it,c⟩ ⟨whole,le,inv⟩
    dsimp only at whole le inv ⊢
    unfold by_shard_loop0.body
    refine step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨g,rfl,here,_⟩ := take_ok run
    · exact value
    rw [whole] at here
    have lt := (List.getElem?_eq_some_iff.mp here).1
    refine step value fun i at_ => ?_
    have i_ := shard (List.mem_of_getElem? here) at_
    refine step (ParseReturns.cell (by simpa using i_)) fun a got_ => ?_
    obtain ⟨n,get,count⟩ := inv i.val i_
    cases (index_ok got_).symm.trans get
    have room := mine_few (shards groups) i.val it.i
    refine step (by first | exact plus (by scalar_tac) | exact value) fun _ _ => ?_
    exact step (array_store_returns (by simpa using i_)) fun _ _ => value
  have many := counted few (same into).symm (fun s lt => by interval_cases s <;> simp [Array.repeat]) first
  have few_ : base (shards groups) 16 < 2^32 := by rw [base_all small_,length]; exact few
  have sixteen : (bald_input_types.NAME_SHARDS).val = 16 := by simp [bald_input_types.NAME_SHARDS]
  refine step ?_ fun starts second => ?_
  · unfold by_shard_loop1
    refine looped (Starts groups) (fun x => 16 - x.1.start.val) ?_ (start_step few_ many) _
      ⟨sixteen,by simp,fun s le => ⟨0#u32,by simp [show s = 0 by simpa using le,Array.repeat],by simp [show s = 0 by simpa using le,base]⟩⟩
    rintro ⟨it,c⟩ ⟨stop,le,inv⟩
    dsimp only at stop le inv ⊢
    unfold by_shard_loop1.body
    refine step range_next_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨rfl,lt,_⟩ := ParseRun.range_ok run
    · exact value
    refine step (ParseReturns.cell (by simp; omega)) fun a got_ => ?_
    refine step (ParseReturns.cell (by simp; omega)) fun b more => ?_
    obtain ⟨n,get,is⟩ := inv it.start.val (Nat.le_refl _)
    obtain ⟨m,get',is'⟩ := many it.start.val (by omega)
    cases (index_ok got_).symm.trans get
    cases (index_ok more).symm.trans get'
    have below := base_mono (shards groups) (show it.start.val + 1 ≤ 16 by omega)
    rw [base_next,length] at below
    refine step (by first | exact plus (by scalar_tac) | exact value) fun _ _ => ?_
    refine step (by first | exact plus (by scalar_tac) | exact value) fun j above => ?_
    have next_ : j.val = it.start.val + 1 := by sum above under 16#usize
    exact step (array_store_returns (by simp; omega)) fun _ _ => value
  have begins := started few_ many (by simp [Array.repeat]) second
  refine step value fun blank fresh => step value fun i1 iter => step value fun it2 enum => ?_
  have at_ : Before groups 0 it2 := by
    cases same iter
    cases same enum
    exact ⟨rfl,rfl⟩
  have size : blank.val.length = groups.val.length := by cases same fresh; simp
  refine step ?_ fun _ _ => step value fun _ _ => value
  unfold by_shard_loop2
  refine looped (Places groups) (fun x => groups.val.length - x.1.count.val) ?_ (order_step small few) _
    ⟨0,Nat.zero_le _,at_,by dsimp only; rw [size,length],fun s lt => by
      obtain ⟨n,get,is⟩ := begins s (by omega)
      exact ⟨n,get,by simp [is,mine]⟩,fun s _ j p get => by simp [mine] at get⟩
  rintro ⟨it,ids,c⟩ ⟨k,le,here,inv⟩
  dsimp only at here inv ⊢
  unfold by_shard_loop2.body
  refine step (next_returns here) fun r run => ?_
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,g,rfl,pos,this,_⟩ := next_ok here run
  · exact value
  have lt := (List.getElem?_eq_some_iff.mp this).1
  refine step value fun s at_ => ?_
  have s_ := shard (List.mem_of_getElem? this) at_
  have now : (shards groups)[k]? = some s.val := by simp [shards,this,shard_ok at_]
  refine step ?_ fun id _ => ?_
  · unfold ComdatGroupId.from_usize_unchecked
    first
    | exact step value fun _ _ => value
    | refine step value fun m max => ?_
      have : i ≤ m := by
        show i.val ≤ m.val
        rw [← same max,widened,show (core.num.U32.MAX).val = 4294967295 by decide]
        omega
      simp only [massert,this,↓reduceIte]
      exact step value fun _ _ => step value fun _ _ => value
  refine step (ParseReturns.cell (by simp; omega)) fun n got_ => ?_
  obtain ⟨m,get,place⟩ := inv.next s.val s_
  cases (index_ok got_).symm.trans get
  have mine_ := mine_below now
  have a := base_next (shards groups) s.val
  have b := base_mono (shards groups) (show s.val+1 ≤ 16 by omega)
  rw [base_all small_] at b
  refine step value fun w wide => ?_
  have wide_ : w.val = n.val := by rw [← same wide]; exact widened n
  have total := inv.size
  refine step (store_returns (by omega)) fun _ _ => ?_
  refine step (by first | exact plus (by scalar_tac) | exact value) fun _ _ => ?_
  exact step (array_store_returns (by simp; omega)) fun _ _ => value

end bald_input_parse
