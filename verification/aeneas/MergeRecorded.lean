import MergeGrouped
import MergeWide
import LoopRounds

/-! The scan of a group of sections. Each fragment that `split` finds gets a record
with its section, its number there and its start. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_scan bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The closure in `record_section`. -/
abbrev noting : core.ops.function.FnMut Recorder (Std.U64 × Std.U64 × Std.U32) Unit :=
  record_section.closure.Insts.CoreOpsFunctionFnMutTupleU64U64U32Tuple

theorem noting_calls (s : Recorder) (h h2 : Std.U64) (len : Std.U32) :
    noting.call_mut s (h,h2,len) = (do let s ← Recorder.note s h h2 len; ok ((),s)) := by
  change (do let x ← (do let r ← Recorder.note s h h2 len; ok (r,fun c1 : Recorder => c1)); ok ((),x.1)) = _
  simp only [bind_assoc,bind_ok,bind_tc_ok]
  rfl

/-- The record of fragment `k` of section `i`, whose scan is `st`. -/
def RecordOf (i : Nat) (st : List FragStage) (k : Nat) (f : FragStage) (r : Rec) : Prop :=
  r.input.val = i ∧ r.fragment.val = k ∧ stage r = f ∧ r.in_off.val = startOf st k % 2^32

/-- After the records `old` of earlier sections, the recorder has those of the fragments `st` of section `i`. -/
structure Noted (old : List Rec) (i : Std.U32) (s : Recorder) (st : List FragStage) : Prop where
  keeps : old <+: s.records.val
  size : s.records.val.length = old.length + st.length
  each : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ r, s.records.val[old.length + k]? = some r ∧ RecordOf i.val st k f r
  input : s.input = i
  fragment : s.fragment.val = st.length
  in_off : s.in_off.val = startOf st st.length % 2^32

theorem Noted.start (s : Recorder) (i : Std.U32) : Ends (Recorder.start s i) fun s' => s'.records = s.records ∧ Noted s.records.val i s' [] := by
  unfold Recorder.start
  exact ⟨_,rfl,rfl,⟨List.prefix_refl _,rfl,fun k f at_ => by simp at at_,rfl,rfl,rfl⟩⟩

theorem shard_bits : SHARD_BITS.val < 32 := by
  have go : ∀ n, n = 32 ∨ n = 64 → ((BitVec.ofNat n 32).ctz.setWidth 32).toNat < 32 := by
    rintro _ (rfl | rfl) <;> decide +kernel
  unfold SHARD_BITS SHARDS
  simp only [core.num.Usize.trailing_zeros]
  rw [show Std.Usize.bv 32#usize = BitVec.ofNat _ 32 by simp]
  exact go _ System.Platform.numBits_eq

theorem noted_logs (old : List Rec) (i : Std.U32) : Logs noting (Noted old i) (min (2^32 - 1) (Std.Usize.max - old.length)) := by
  intro s st h h2 len noted room
  have few : st.length < 2^32 - 1 ∧ old.length + st.length < Std.Usize.max := by omega
  have one : (1#u32 : Std.U32).val = 1 := rfl
  rw [noting_calls]
  suffices h_ : Ends (Recorder.note s h h2 len) fun s' => Noted old i s' (st ++ [⟨h,h2,len⟩]) from h_.step fun s' n => Ends.ret n
  unfold Recorder.note
  obtain ⟨long,limit⟩ : Returns MAX_LEN := by
    unfold MAX_LEN
    exact ⟨_,Straight.shrBy _ SHARD_BITS shard_bits⟩
  obtain ⟨n,run,wraps,sum⟩ := Straight.plus32 s.fragment 1#u32 (by rw [noted.fragment]; scalar_tac)
  simp only [limit,lift,bind_ok]
  refine (push_returns (by rw [noted.size]; omega)).step fun records put => ?_
  have put := pushed records put
  simp only [run,wraps,bind_ok]
  have length : records.val.length = old.length + (st.length + 1) := by
    rw [put,List.length_append,noted.size]; simp only [List.length_cons,List.length_nil]; omega
  refine Ends.ret ⟨?_,by rw [List.length_append]; exact length,fun k f at_ => ?_,noted.input,?_,?_⟩
  · dsimp only
    rw [put]
    exact noted.keeps.trans (List.prefix_append _ _)
  · dsimp only
    rw [put]
    by_cases lt : k < st.length
    · rw [List.getElem?_append_left lt] at at_
      obtain ⟨r,here,input_,number,staged,begins⟩ := noted.each k f at_
      exact ⟨r,by rw [List.getElem?_append_left (by rw [noted.size]; omega)]; exact here,input_,number,staged,by
        rw [begins,start_append _ _ _ (Nat.le_of_lt lt)]⟩
    · obtain rfl : k = st.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        rw [List.length_append] at this
        simp only [List.length_cons,List.length_nil] at this
        omega
      rw [List.getElem?_append_right (le_refl _),Nat.sub_self] at at_
      cases at_
      refine ⟨_,by rw [List.getElem?_append_right (by rw [noted.size]),noted.size,Nat.sub_self]; rfl,by dsimp only; rw [noted.input],noted.fragment,rfl,?_⟩
      dsimp only
      rw [noted.in_off,start_append _ _ _ (le_refl _)]
  · dsimp only
    rw [sum,noted.fragment,List.length_append]
    rfl
  · dsimp only
    rw [List.length_append]
    simp only [List.length_cons,List.length_nil]
    have last : (st ++ [(⟨h,h2,len⟩ : FragStage)])[st.length]? = some ⟨h,h2,len⟩ := by rw [List.getElem?_append_right (le_refl _),Nat.sub_self]; rfl
    rw [Nat.zero_add,start_step last,start_append _ _ _ (le_refl _)]
    have value : (core.num.U32.wrapping_add s.in_off len).val = (s.in_off.val + len.val) % 2^32 := by simp [U32.size,U32.numBits]
    rw [value,noted.in_off,Nat.mod_add_mod]

/-- What Bald knows of a section that it merges, whose bytes are `data`. -/
structure Mergeable (files : Slice (bald_input_types.ObjectFile (σ := σ))) (id : bald_input_types.InputSectionId) (data : Slice Std.U8) (strings : Bool)
    (unit : Std.Usize) : Prop where
  found : ∃ obj shdr, files.val[id.file.val]? = some obj ∧ obj.sections.val[id.section.val]? = some shdr ∧
    bald_input_types.ObjectFile.section_bytes obj (UScalar.cast .Usize id.section) = ok (.Ok data) ∧
    strings = ((shdr.sh_flags.bv &&& 32#64) != 0#64) ∧ unit = UScalar.cast .Usize shdr.sh_entsize
  some_ : 0 < unit.val
  filled : 0 < data.val.length
  small : data.val.length < 2^32
  whole : data.val.length % unit.val = 0
  ends : strings = true → zeroAt data.val unit.val (data.val.length - unit.val)
  wide : data.val.length + 16 ≤ Std.Usize.max

/-- The scan of the next section adds its records. -/
theorem section_recorded (hashable : Hashable (σ := σ)) {files : Slice (bald_input_types.ObjectFile (σ := σ))} {id : bald_input_types.InputSectionId}
    {data : Slice Std.U8} {strings : Bool} {unit : Std.Usize} (m : Mergeable files id data strings unit) (s : Recorder) (old : List Rec) (i : Std.U32)
    (begins : Noted old i s []) (room : old.length + data.val.length ≤ Std.Usize.max) :
    Ends (record_section files id s) fun r => r.1 = .Ok () ∧ ∃ st, Cut data.val strings unit.val true st data.val.length ∧ Noted old i r.2 st := by
  obtain ⟨obj,shdr,one,two,bytes,rfl,rfl⟩ := m.found
  have small := m.small
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by rw [small_size]; rfl
  have fits : ¬ Slice.len data > UScalar.cast .Usize core.num.U32.MAX := by
    rw [gt_iff_lt,UScalar.lt_equiv,top]; simp; omega
  have flag : bald_elf_types.SHF_STRINGS = ok 32#u64 := by unfold bald_elf_types.SHF_STRINGS; exact Straight.shl _ _ (by decide)
  have get1 : Slice.index_usize files (UScalar.cast .Usize id.file) = ok obj := by
    have := small_size id.file
    simp [Slice.index_usize,this,one]
  have get2 : Slice.index_usize obj.sections (UScalar.cast .Usize id.section) = ok shdr := by
    have := small_size id.section
    simp [Slice.index_usize,this,two]
  have kind : ((shdr.sh_flags &&& 32#u64) != 0#u64) = ((shdr.sh_flags.bv &&& 32#64) != 0#64) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
    rfl
  unfold record_section bald_layout_bin_merge_scan.emit_fragments
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,bald_input_types.SectionId.index,
    bind_ok,get1,get2,bytes,core.result.Result.Insts.CoreOpsTry.branch,lift,fits,ite_false,flag,kind,bind_assoc]
  refine Ends.step (mid := fun r => r.1 = .Ok () ∧ ∃ st, Cut data.val _ _ true st data.val.length ∧ Noted old i r.2 st) ?_ fun r h => Ends.ret h
  refine Ends.step (split_sound (noted_logs old i) hashable data _ true _ m.some_ m.filled m.small m.whole m.ends s begins (by
    simp only [List.length_nil]; omega) m.wide) fun r ⟨yes,st,noted,cut⟩ => ?_
  obtain ⟨b,s'⟩ := r
  dsimp only at yes noted ⊢
  subst yes
  exact Ends.ret ⟨rfl,st,cut,by simpa using noted⟩

/-- A group of sections from number `first` on, with a count for each. -/
def Gathered (scans : Nat → List FragStage) (first : Nat) (records : List Rec) (counts : List Std.U32) : Prop :=
  ∀ (j : Nat) (c : Std.U32), counts[j]? = some c → c.val = (scans (first + j)).length ∧ ∀ (k : Nat) (f : FragStage), (scans (first + j))[k]? = some f →
    ∃ r ∈ records, r.input.val = first + j ∧ r.fragment.val = k ∧ stage r = f ∧ r.in_off.val = startOf (scans (first + j)) k

/-- `scan_group` starts without records, and takes the number of fragments after each section. -/
theorem Gathered.next {scans : Nat → List FragStage} {first : Nat} {old : List Rec} {counts : List Std.U32} (h : Gathered scans first old counts)
    {i : Std.U32} (number : i.val = first + counts.length) {s : Recorder} (noted : Noted old i s (scans i.val))
    (small : startOf (scans i.val) (scans i.val).length < 2^32) : Gathered scans first s.records.val (counts ++ [s.fragment]) := by
  intro j c at_
  by_cases lt : j < counts.length
  · rw [List.getElem?_append_left lt] at at_
    obtain ⟨size,each⟩ := h j c at_
    exact ⟨size,fun k f here => by
      obtain ⟨r,mr,rest⟩ := each k f here
      exact ⟨r,noted.keeps.subset mr,rest⟩⟩
  · obtain rfl : j = counts.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rw [List.length_append] at this
      simp only [List.length_cons,List.length_nil] at this
      omega
    rw [List.getElem?_append_right (le_refl _),Nat.sub_self] at at_
    cases at_
    rw [← number]
    refine ⟨noted.fragment,fun k f here => ?_⟩
    obtain ⟨r,mine,input_,fragment_,staged,begins⟩ := noted.each k f here
    refine ⟨r,List.mem_of_getElem? mine,input_,fragment_,staged,?_⟩
    rw [begins]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (start_mono _ (Nat.le_of_lt (List.getElem?_eq_some_iff.mp here).1)) small)

theorem Cut.few {data : List Std.U8} {strings hash2 : Bool} {u upto : Nat} {st : List FragStage} (cut : Cut data strings u hash2 st upto) : st.length ≤ upto := by
  have go : ∀ k ≤ st.length, k ≤ startOf st k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro le
      have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem (by omega)
      have := (cut.pieces k _ at_).1.some_
      rw [start_step at_]
      have := ih (by omega)
      omega
  rw [← cut.total]
  exact go _ (Nat.le_refl _)

/-- The records of the sections from number `first` on, one list for each. -/
def Listed (scans : Nat → List FragStage) (first : Nat) (lists : List (List Rec)) : Prop :=
  ∀ (j : Nat) (l : List Rec), lists[j]? = some l → l.length = (scans (first + j)).length ∧ ∀ (k : Nat) (f : FragStage), (scans (first + j))[k]? = some f →
    ∃ r, l[k]? = some r ∧ RecordOf (first + j) (scans (first + j)) k f r

theorem Listed.next {scans : Nat → List FragStage} {first : Nat} {lists : List (List Rec)} (h : Listed scans first lists) {i : Std.U32}
    (number : i.val = first + lists.length) {s : Recorder} (noted : Noted lists.flatten i s (scans i.val)) :
    ∃ l, s.records.val = (lists ++ [l]).flatten ∧ Listed scans first (lists ++ [l]) := by
  obtain ⟨l,eq⟩ := noted.keeps
  have size := noted.size
  rw [← eq,List.length_append] at size
  refine ⟨l,by rw [← eq]; simp,fun j l' at_ => ?_⟩
  by_cases lt : j < lists.length
  · rw [List.getElem?_append_left lt] at at_
    exact h j l' at_
  · obtain rfl : j = lists.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rw [List.length_append] at this
      simp only [List.length_cons,List.length_nil] at this
      omega
    rw [List.getElem?_append_right (le_refl _),Nat.sub_self] at at_
    cases at_
    rw [← number]
    refine ⟨by omega,fun k f here => ?_⟩
    obtain ⟨r,mine,rest⟩ := noted.each k f here
    rw [← eq,List.getElem?_append_right (by omega)] at mine
    exact ⟨r,by simpa using mine,rest⟩

/-- `sorted` sorts the records by shard. -/
theorem sorted_sound {records placed : alloc.vec.Vec Rec} {counts : alloc.vec.Vec Std.U32} (small : records.val.length < 2^32) :
    Ends (Group.sorted (alloc.vec.Vec.deref records) counts placed) fun g => g.counts = counts ∧ Sorted records.val g := by
  unfold Group.sorted bald_layout_bin_merge_grouped.room
  have len : (Slice.len (alloc.vec.Vec.deref records)).val = records.val.length := by simp [alloc.vec.Vec.deref]
  simp only [bind_ok,lift]
  refine Ends.step (place_records_sound (alloc.vec.Vec.deref records) _ ((congrArg List.length (alloc.vec.Vec.from_val _ _)).trans (by
    rw [List.length_replicate,len]; simp [alloc.vec.Vec.deref])) (by simpa [alloc.vec.Vec.deref] using small)) fun r ⟨size,offsets,placed_⟩ => ?_
  refine Ends.ret ⟨rfl,?_⟩
  have same : (alloc.vec.Vec.deref records).val = records.val := by simp [alloc.vec.Vec.deref]
  rw [same] at size offsets placed_
  exact ⟨small,size,offsets,placed_⟩

/-- The sort keeps every record. -/
theorem Gathered.sorted {scans : Nat → List FragStage} {first : Nat} {records : List Rec} {counts : List Std.U32} (h : Gathered scans first records counts)
    {g : Group} (sorted : Sorted records g) : Gathered scans first g.records.val counts :=
  fun j c at_ => ⟨(h j c at_).1,fun k f here => by
    obtain ⟨x,mx,rest⟩ := (h j c at_).2 k f here
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp mx
    exact ⟨x,List.mem_of_getElem? (sorted.placed p x hp),rest⟩⟩

/-- `scan_group` records the sections of its range one after the other, and forgets what was in its scratch vector. `scans i` is the scan of section `i`, which has `size i` bytes. -/
theorem scan_group_sound (hashable : Hashable (σ := σ)) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (all : Slice bald_input_types.InputSectionId)
    (start stop : Std.Usize) (order : start.val ≤ stop.val) (short : stop.val < 2^32) (scans : Nat → List FragStage) (size : Nat → Nat)
    (known : ∀ i, start.val ≤ i → i < stop.val → ∃ id data strings unit, all.val[i]? = some id ∧ Mergeable files id data strings unit ∧
      data.val.length = size i ∧ ∀ st, Cut data.val strings unit.val true st data.val.length → st = scans i)
    (room : ((List.range (stop.val - start.val)).map fun j => size (start.val + j)).sum < 2^32) (placed : alloc.vec.Vec Rec) :
    Ends (scan_group files all ⟨start,stop⟩ placed) fun r => ∃ g, r = .Ok g ∧ ∀ group, g = some group → group.counts.val.length = stop.val - start.val ∧
      Gathered scans start.val group.records.val group.counts.val ∧
      ∃ lists, lists.length = stop.val - start.val ∧ Listed scans start.val lists ∧ Sorted lists.flatten group := by
  unfold scan_group take_scratch scan_group_loop
  obtain ⟨n,run,wraps,_⟩ := Straight.minusSize stop start order
  simp only [alloc.vec.Vec.clear,run,wraps,lift,bind_ok]
  let before_ (k : Nat) : Nat := ((List.range k).map fun j => size (start.val + j)).sum
  have next_ (k : Nat) : before_ (k+1) = before_ k + size (start.val + k) := by simp [before_,List.range_succ]
  have most {k : Nat} (le : k ≤ stop.val - start.val) : before_ k < 2^32 := by
    refine Nat.lt_of_le_of_lt ?_ room
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le le
    rw [eq,List.range_add,List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec Rec × Std.U32 × Std.U32 × Std.U32 × Bool × alloc.vec.Vec Std.U32 => x.1.end = stop ∧ start.val ≤ x.1.start.val ∧
      x.1.start.val ≤ stop.val ∧ x.2.2.2.2.2.2.val.length = x.1.start.val - start.val ∧ x.2.1.val.length ≤ before_ (x.1.start.val - start.val) ∧
      Gathered scans start.val x.2.1.val x.2.2.2.2.2.2.val ∧
      ∃ lists, lists.length = x.1.start.val - start.val ∧ x.2.1.val = lists.flatten ∧ Listed scans start.val lists) (fun x => stop.val - x.1.start.val) ?_
    ⟨rfl,Nat.le_refl _,order,by simp [alloc.vec.Vec.with_capacity],by simp,fun j c at_ => by simp [alloc.vec.Vec.with_capacity] at at_,
      [],by simp,by simp,fun j l at_ => by simp at at_⟩
  rintro ⟨⟨at_,stop⟩,records,a,b,c,long_,counts⟩ ⟨rfl,from_,upto,length,few,gathered,lists,many,all_,listed⟩
  dsimp only at from_ upto length few gathered many all_ order short known room most
  dsimp only [uncurry]
  unfold scan_group_loop.body
  by_cases more : at_.val < stop.val
  · obtain ⟨next,number,step⟩ := LoopRounds.number at_ stop more
    obtain ⟨id,data,strings,unit,is,merge,long,same⟩ := known at_.val from_ more
    have cast : (UScalar.cast .U32 at_ : Std.U32).val = at_.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show at_.val < 2^32 by omega)
    have got_ : Slice.index_usize all at_ = ok id := by simp [Slice.index_usize,is]
    simp only [step,got_,bind_ok,uncurry,lift]
    refine Ends.step (Noted.start _ (UScalar.cast .U32 at_)) fun s1 ⟨_,begins⟩ => ?_
    dsimp only at begins
    have grown := next_ (at_.val - start.val)
    rw [show start.val + (at_.val - start.val) = at_.val by omega] at grown
    have limit := most (k := at_.val - start.val + 1) (by omega)
    have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    refine Ends.step (section_recorded hashable merge s1 _ _ begins (by omega)) fun r ⟨ok_,st,cut,noted⟩ => ?_
    obtain ⟨r1,s2⟩ := r
    dsimp only at ok_ noted ⊢
    subst ok_
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain rfl := same st cut
    have count := noted.size
    have few' := cut.few
    refine (push_returns (v := counts) (x := s2.fragment) (Nat.lt_of_lt_of_le (m := stop.val) (by omega) (by scalar_tac))).step fun counts' put => ?_
    have put := pushed counts' put
    obtain ⟨l,added,listed'⟩ := listed.next (i := UScalar.cast .U32 at_) (by omega) (s := s2) (by rw [← all_,cast]; exact noted)
    refine Ends.ret ⟨⟨rfl,by dsimp only; omega,by dsimp only; omega,?_,?_,?_,lists ++ [l],?_,added,listed'⟩,by dsimp only; omega⟩
    · dsimp only; rw [put,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
    · dsimp only; rw [number,show at_.val + 1 - start.val = at_.val - start.val + 1 by omega]; omega
    · dsimp only
      rw [put]
      rw [← cast] at noted
      refine gathered.next (by omega) noted ?_
      rw [cast,cut.total]
      exact merge.small
    · dsimp only; rw [List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  · simp only [LoopRounds.noNumber at_ stop more,bind_ok,uncurry]
    cases long_ with
    | true =>
      refine Ends.step (mid := fun o => o = none) ⟨none,by simp [core.bool.Bool.then],rfl⟩ fun o eq => ?_
      subst eq
      simp only [put_scratch,bind_ok]
      refine Ends.ret ?_
      exact ⟨none,rfl,fun _ no => by cases no⟩
    | false =>
      have few' := most (k := at_.val - start.val) (by omega)
      simp only [Bool.not_false,core.bool.Bool.then]
      refine Ends.step (mid := fun o => ∃ g, o = some g ∧ g.counts = counts ∧ Sorted records.val g)
        (Ends.step (sorted_sound (by omega) (placed := placed)) fun g h => Ends.ret ⟨g,rfl,h⟩) fun o found => ?_
      obtain ⟨g,eq,same,kept⟩ := found
      subst eq
      simp only [put_scratch,bind_ok]
      refine Ends.ret ?_
      refine ⟨some g,rfl,fun _ eq => ?_⟩
      cases eq
      exact ⟨by rw [same]; omega,by rw [same]; exact gathered.sorted kept,lists,by omega,listed,all_ ▸ kept⟩

/-- Groups of sections, one after another. -/
def Consecutive (scans : Nat → List FragStage) : Nat → List (List Rec × List Std.U32) → Prop
  | _, [] => True
  | first, (records,counts) :: groups => Gathered scans first records counts ∧ Consecutive scans (first + counts.length) groups

/-- Together the groups have what `grouped_rests` asks for. -/
theorem recorded_of_groups {scans : Nat → List FragStage} {groups : List (List Rec × List Std.U32)} (h : Consecutive scans 0 groups) :
    Recorded (groups.map (·.1)) (groups.flatMap (·.2)) scans := by
  suffices go : ∀ (groups : List (List Rec × List Std.U32)) (first : Nat), Consecutive scans first groups → ∀ (i : Nat) (c : Std.U32), (groups.flatMap (·.2))[i]? = some c →
      c.val = (scans (first + i)).length ∧ ∀ (k : Nat) (f : FragStage), (scans (first + i))[k]? = some f → ∃ r ∈ (groups.map (·.1)).flatten,
        r.input.val = first + i ∧ r.fragment.val = k ∧ stage r = f ∧ r.in_off.val = startOf (scans (first + i)) k by
    refine ⟨fun i c at_ => ?_⟩
    simpa only [Nat.zero_add] using go groups 0 h i c at_
  intro groups
  induction groups with
  | nil => intro _ _ i c at_; simp at at_
  | cons g groups ih =>
    obtain ⟨records,counts⟩ := g
    rintro first ⟨here,later⟩ i c at_
    simp only [List.flatMap_cons,List.map_cons,List.flatten_cons] at at_ ⊢
    by_cases lt : i < counts.length
    · rw [List.getElem?_append_left lt] at at_
      obtain ⟨size,each⟩ := here i c at_
      exact ⟨size,fun k f x => by obtain ⟨r,mr,rest⟩ := each k f x; exact ⟨r,List.mem_append_left _ mr,rest⟩⟩
    · rw [List.getElem?_append_right (by omega)] at at_
      have := ih _ later _ c at_
      rw [show first + counts.length + (i - counts.length) = first + i by omega] at this
      exact ⟨this.1,fun k f x => by obtain ⟨r,mr,rest⟩ := this.2 k f x; exact ⟨r,List.mem_append_right _ mr,rest⟩⟩

#print axioms section_recorded
#print axioms scan_group_sound
#print axioms recorded_of_groups
end bald_layout_bin_merge_dedup
