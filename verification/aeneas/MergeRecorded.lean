import MergeGrouped
import MergeWide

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

/-- This is the closure in `scan_group`. -/
def noting : core.ops.function.FnMut Recorder (Std.U64 × Std.U64 × Std.U32) Unit :=
  ⟨⟨fun s (h,h2,len) => do let _ ← Recorder.note s h h2 len; ok ()⟩,fun s (h,h2,len) => do let s ← Recorder.note s h h2 len; ok ((),s)⟩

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
  dsimp only [noting]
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

/-- The scan of the next section adds its records. -/
theorem section_recorded (hashable : Hashable (σ := σ)) (s : Recorder) (i : Std.U32) (data : Slice Std.U8) (strings : Bool) (unit : Std.Usize)
    (some_ : 0 < unit.val) (filled : 0 < data.val.length) (small : data.val.length < 2^32) (whole : data.val.length % unit.val = 0)
    (ends : strings = true → zeroAt data.val unit.val (data.val.length - unit.val)) (wide : data.val.length + 16 ≤ Std.Usize.max)
    (room : s.records.val.length + data.val.length ≤ Std.Usize.max) :
    Ends (do let s ← Recorder.start s i; split noting data strings unit true s) fun r => r.1 = true ∧
      ∃ st, Cut data.val strings unit.val true st data.val.length ∧ Noted s.records.val i r.2 st := by
  refine Ends.step (Noted.start s i) fun s1 ⟨_,begins⟩ => ?_
  refine (split_sound (noted_logs s.records.val i) hashable data strings true unit some_ filled small whole ends s1 begins (by
    simp only [List.length_nil]; omega) wide).imp fun r ⟨yes,st,noted,cut⟩ => ⟨yes,st,cut,by simpa using noted⟩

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

/-- The sort by shard keeps every record. -/
theorem Gathered.sorted {scans : Nat → List FragStage} {first : Nat} {records : Slice Rec} {counts : List Std.U32} (h : Gathered scans first records.val counts)
    (placed : Slice Rec) (len : placed.val.length = records.val.length) (small : records.val.length < 2^32) :
    Ends (place_records records placed) fun r => Gathered scans first r.2.val counts :=
  (place_records_sound records placed len small).imp fun r ⟨_,_,each⟩ j c at_ => ⟨(h j c at_).1,fun k f here => by
    obtain ⟨x,mx,rest⟩ := (h j c at_).2 k f here
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp mx
    exact ⟨x,List.mem_of_getElem? (each p x hp),rest⟩⟩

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
#print axioms recorded_of_groups
end bald_layout_bin_merge_dedup
