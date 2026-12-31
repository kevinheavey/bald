import MergeKept
import MergeParallel
import MergeRecorded
import MergeLimits
import MergeClasses
import MergeStartsEnds
import MergeBounds
import MergeNamedEnds
import MergeHandedRows
import MergeShelfEnds
import MergeHeader
import MergeFollowsExact
import MergeReal
import MergeCutExists

/-! Small links and sections that meet the hypotheses of the theorems about `bald-layout-bin-merge-*`. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup.Small
open bald_layout_bin_merge_core bald_layout_bin_merge_grouped bald_layout_bin_merge_scan bald_layout_bin_merge_names.kept

/-- The hash of a string is its sum, in the bits that choose the shard. -/
def total (s : Slice Std.U8) : Result Std.U64 := ok (UScalar.ofNatCore ((s.val.map (·.val)).sum % 2^32 * 2^32) (by
  have := Nat.mod_lt (s.val.map (·.val)).sum (show 0 < 2^32 by decide)
  show _ < 2^64
  omega))
@[reducible] def hashes : Foreign Unit := ⟨Slice Std.U8,Unit,fun s => ok (UScalar.cast .U32 (Slice.len s)),fun s => ok s,total,total⟩
attribute [local instance] hashes
theorem hashable : Hashable (σ := Unit) := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem few {n : Nat} (h : n < 2^20) : n ≤ Std.Usize.max := by scalar_tac

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := Slice.from l h
theorem slice_val {α : Type} (l : List α) (h) : (slice l h).val = l := by simp [slice]

/-- A list of two and one of three have only these places. -/
theorem of_two {α : Type} {P : Nat → α → Prop} {a b : α} (zero : P 0 a) (one : P 1 b) : ∀ (i : Nat) (x : α), [a,b][i]? = some x → P i x
  | 0, _, h => by cases h; exact zero
  | 1, _, h => by cases h; exact one
  | _+2, _, h => by simp at h
theorem of_three {α : Type} {P : Nat → α → Prop} {a b c : α} (zero : P 0 a) (one : P 1 b) (two : P 2 c) : ∀ (i : Nat) (x : α), [a,b,c][i]? = some x → P i x
  | 0, _, h => by cases h; exact zero
  | 1, _, h => by cases h; exact one
  | 2, _, h => by cases h; exact two
  | _+3, _, h => by simp at h

/-! Casts to `usize`, and a range of a whole slice -/

theorem small32 (x : Std.U32) (y : Std.Usize) (same : x.val = y.val) : (UScalar.cast .Usize x : Std.Usize) = y :=
  UScalar.eq_of_val_eq ((small_size x).trans same)

theorem small64 (x : Std.U64) (y : Std.Usize) (same : x.val = y.val) (few : x.val < 2^32) : (UScalar.cast .Usize x : Std.Usize) = y := by
  refine UScalar.eq_of_val_eq ?_
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le few (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)))]
  exact same

theorem all_of (d : Slice Std.U8) (two : Std.Usize) (long : d.val.length = two.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d { start := 0#usize, «end» := two } = ok d := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · refine congrArg ok (Slice.ext _ _ ?_)
    simp [List.slice,← long]
  · rename_i no
    exact absurd ⟨Nat.zero_le _,Nat.le_of_eq long.symm⟩ no

/-! ## Three inputs, of which the second and third are the same -/

def zero : MergeInputId := ⟨⟨1#u32,by decide⟩⟩
def one : MergeInputId := ⟨⟨2#u32,by decide⟩⟩

theorem place_zero : place zero = 0 := rfl
theorem place_one : place one = 1 := rfl

/-- The second and third input are in class 1. All are kept. -/
theorem kept : ∃ k, first_kept (slice [zero,one,one]) (slice [0#usize,1#usize,2#usize]) = ok k ∧ Firsts [zero,one,one] [0#usize,1#usize,2#usize] 3 k.val := by
  have := first_kept_sound (slice [zero,one,one]) (slice [0#usize,1#usize,2#usize]) (by rw [slice_val]; decide) (by rw [slice_val,slice_val]; decide) (by rw [slice_val]; decide)
  rwa [slice_val,slice_val] at this

/-- The first kept input of a class represents itself. -/
theorem fixed : ∃ k : alloc.vec.Vec MergeInputId, ∀ id id', k.val[2]? = some id → k.val[place id]? = some id' → place id' = place id := by
  obtain ⟨k,_,first⟩ := kept
  exact ⟨k,fun id id' a b => firsts_fixed first 2 2#usize one id rfl rfl a id' b⟩

/-- Two tables for three inputs -/
theorem numbered : Numbered [zero,one,one] 3 [0#u32,1#u32,1#u32] [zero,one] where
  size := rfl
  few := by decide
  each i r x hr hx := by
    revert r x
    match i with
    | 0 => intro r x hr hx; cases hr; cases hx; exact ⟨zero,rfl,rfl⟩
    | 1 => intro r x hr hx; cases hr; cases hx; exact ⟨one,rfl,rfl⟩
    | 2 => intro r x hr hx; cases hr; cases hx; exact ⟨one,rfl,rfl⟩
    | _+3 => intro r x hr; simp at hr
  apart x y o p hx hy same := by
    refine of_two (P := fun x o => place o = place p → x = y) ?_ ?_ x o hx same <;> refine of_two (P := fun y p => place _ = place p → _ = y) ?_ ?_ y p hy <;> decide
  below o mo := by
    rcases List.mem_cons.mp mo with rfl | mo
    · exact ⟨by decide,rfl⟩
    · cases List.mem_singleton.mp mo; exact ⟨by decide,rfl⟩

theorem shares : (1#u32 : Std.U32).val = (1#u32 : Std.U32).val ↔ place one = place one :=
  numbered_shared numbered (i := 1) (j := 2) rfl rfl rfl rfl

/-- The second and the first item of three -/
theorem picked : ∃ r, pick core.marker.CopyU32 (slice [5#u32,6#u32,7#u32]) (slice [1#usize,0#usize]) = ok r ∧ r.val[0]? = some 6#u32 := by
  obtain ⟨r,run,_,each⟩ := pick_sound core.marker.CopyU32 (slice [5#u32,6#u32,7#u32]) (slice [1#usize,0#usize]) (by rw [slice_val,slice_val]; decide)
  exact ⟨r,run,by have := each 0 1#usize (by rw [slice_val]; rfl); rw [slice_val] at this; exact this⟩

/-! ## Groups of the route for giant links -/

/-- Two groups, the first with two sections -/
theorem group : ∃ (k : Nat) (a b : Std.Usize), [0#usize,2#usize,3#usize][k]? = some a ∧ [0#usize,2#usize,3#usize][k+1]? = some b ∧ a.val ≤ 1 ∧ 1 < b.val :=
  Bounds.covers (l := [0#usize,2#usize,3#usize]) (n := 3) ⟨⟨_,rfl,rfl⟩,by decide,⟨_,rfl,rfl⟩⟩ (by decide)

/-- Sections with two and three fragments. The last of the first and the first of the second have slots of their own. -/
theorem slots : ¬(0#usize : Std.Usize).val + 1 = (2#usize : Std.Usize).val + 0 := fun same =>
  absurd (places_apart (counts := [2#u32,3#u32]) (starts := [0#usize,2#usize,5#usize]) ⟨rfl,of_three rfl rfl rfl⟩ (i := 0) (j := 1) (k := 1) (l := 0) rfl rfl rfl rfl (by decide) (by decide) same).1 (by decide)

/-- The last fragment of the second section has its slot alone. -/
theorem slot : 1 = 1 ∧ 2 = 2 :=
  places_apart (counts := [2#u32,3#u32]) (starts := [0#usize,2#usize,5#usize]) ⟨rfl,of_three rfl rfl rfl⟩ (i := 1) (j := 1) (k := 2) (l := 2) rfl rfl rfl rfl (by decide) (by decide) rfl

/-! ## Strings -/

/-- `a`, the empty string and `b`, in two parts -/
def text : List Std.U8 := [97#u8,0#u8,0#u8,98#u8,0#u8]

theorem ends : 0 < ((text.drop 2).take 3).length ∧ zeroAt ((text.drop 2).take 3) 1 (((text.drop 2).take 3).length - 1) :=
  part_ends (s := 0) (e := 5) (show Adjoin text 0 [(0,2),(2,5)] 5 from ⟨rfl,by decide,by decide,rfl,rfl,by decide,by decide,rfl,rfl⟩) (2,5) (.tail _ (.head _))

/-- Their three strings, in the two shards of an ordinary link -/
def stages : List FragStage := [⟨0x6100000000#u64,0x6100000000#u64,2#u32⟩,⟨0#u64,0#u64,1#u32⟩,⟨0x6200000000#u64,0x6200000000#u64,2#u32⟩]

theorem bucketed : ∃ sec, bucket_by_shard (σ := Unit) 3#usize () (slice stages (few (by decide))) (Array.make 2#usize [2#u32,1#u32]) = ok sec ∧ GoodScan sec stages (shardOf 2) := by
  have := bucket_sound (σ := Unit) (shards := 2#usize) 3#usize () (slice stages (few (by decide))) (Array.make 2#usize [2#u32,1#u32]) (by decide) (by decide) (by rw [slice_val]; decide) (by rw [slice_val]; decide) rfl
    (fun s lt => by rw [slice_val]; match s, lt with | 0, _ => exact ⟨2#u32,rfl,by decide⟩ | 1, _ => exact ⟨1#u32,rfl,by decide⟩)
  rwa [slice_val] at this

theorem piece {s len : Nat} (inside : s + len + 1 ≤ 5) (last : text[s + len]? = some 0#u8) (none_ : ∀ i < 5, s ≤ i → i < s + len → text[i]? ≠ some 0#u8) : Piece text true 1 s (len + 1) := by
  refine ⟨Nat.succ_pos _,inside,Nat.mod_one _,Nat.mod_one _,fun j lt => ?_,fun i lo hi _ at_ => ?_⟩
  · obtain rfl : j = 0 := by omega
    exact last
  · exact none_ i (by omega) lo (by omega) (at_ 0 Nat.one_pos)

theorem text_cut : Cut (σ := Unit) text true 1 true stages text.length := by
  refine ⟨rfl,of_three ?_ ?_ ?_⟩
  · exact ⟨piece (s := 0) (len := 1) (by decide) (by decide) (by decide),slice [97#u8,0#u8],by rw [slice_val]; rfl,by rfl,by rfl⟩
  · exact ⟨piece (s := 2) (len := 0) (by decide) (by decide) (by decide),slice [0#u8],by rw [slice_val]; rfl,by rfl,by rfl⟩
  · exact ⟨piece (s := 3) (len := 1) (by decide) (by decide) (by decide),slice [98#u8,0#u8],by rw [slice_val]; rfl,by rfl,by rfl⟩

/-- The text has a scan without one given. -/
theorem scanned : ∃ st, Cut (σ := Unit) text true 1 true st text.length :=
  cut_exists hashable true Nat.one_pos rfl (by decide) fun _ j lt => by obtain rfl : j = 0 := Nat.lt_one_iff.mp lt; rfl

/-! ## One section with that text, in two shards -/

def vec {α : Type} (l : List α) (h : l.length < 2^20 := by decide) : alloc.vec.Vec α := .from l (few h)
theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := by simp [vec]

def data : Slice Std.U8 := slice text (few (by decide))
theorem data_val : data.val = text := slice_val _ _

def scans (sec : ScanSec 3#usize) : DedupScans 3#usize := ⟨vec [sec] (by simp),vec [zero],none,true⟩
def names : bald_layout_bin_merge_names.MergeNames := {
  sec_align := vec [4#u64], merge_data := vec [data], names := vec [slice []], name_meta := vec [⟨50#u64,1#u32,0#u32⟩], name_align := vec [4#u64], representative_frags_by_name := vec [3#usize],
  name_alloc := vec [true], representative_bytes := 5#u64, sec_ni := vec [0#u32] }

/-- The only owner of a table is the only section. -/
theorem owner {tables : List FragTableId} {owners : List MergeInputId} (n : Numbered [zero] 1 tables owners) : ∀ o ∈ owners, o = zero := fun o mo => by
  obtain ⟨lt,at_⟩ := n.below o mo
  rw [show place o = 0 by omega] at at_
  cases at_; rfl

theorem bytes_zero : bytesIn names.merge_data.deref (place zero) = data := by
  unfold bytesIn
  rw [read_vec]
  show (([data] : List _)[0]?).getD _ = data
  rfl

theorem fit {sec : ScanSec 3#usize} (good : GoodScan sec stages (shardOf 2)) (tables owners) (n : Numbered [zero] 1 tables owners) : NamesFit (scans sec) names (shardOf 2) owners := by
  have at_ : (scans sec).sections.val[place zero]? = some sec := by simp [scans,vec_val,place_zero]
  have one (f : MergeInputId → Nat) : (owners.map f).sum ≤ f zero := by
    have few := n.few
    match owners, few, owner n with
    | [], _, _ => exact Nat.zero_le _
    | [o], _, is => rw [is o (.head _)]; simp
  refine ⟨fun o mo => ?_,?_,?_,?_⟩
  · rw [owner n o mo]
    exact ⟨sec,stages,4#u64,0#u32,4#u64,at_,good,by decide,by rw [bytes_zero,data_val]; decide,rfl,⟨2,rfl⟩,rfl,by decide,rfl,by decide⟩
  · exact few (by decide)
  · refine (one _).trans ?_
    simp only [slotsOf,at_]
    exact Nat.le_of_eq good.records
  · refine (one _).trans ?_
    rw [bytes_zero,data_val]; decide

theorem reps (sec) : (scans sec).representatives.val = [zero] := vec_val _ (by decide)
theorem first_is {i : Nat} {r : MergeInputId} (h : [zero][i]? = some r) : i = 0 ∧ r = zero := by
  match i, h with
  | 0, h => cases h; exact ⟨rfl,rfl⟩
  | _+1, h => simp at h

/-- The hashes of different strings differ. -/
theorem apart {s s' : Slice Std.U8} (ma : s.val ∈ [[97#u8,0#u8],[0#u8],[98#u8,0#u8]]) (mb : s'.val ∈ [[97#u8,0#u8],[0#u8],[98#u8,0#u8]]) (h : total s = total s') : s.val = s'.val := by
  have same : ((s.val.map (·.val)).sum % 2^32 * 2^32) = ((s'.val.map (·.val)).sum % 2^32 * 2^32) := congrArg UScalar.val (Result.ok_injective h)
  revert same
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb
  rcases ma with ma | ma | ma <;> rcases mb with mb | mb | mb <;> rw [ma,mb] <;> decide

theorem free : NoCollision (σ := Unit) (· ∈ [[97#u8,0#u8],[0#u8],[98#u8,0#u8]]) := by
  rintro k a b ma mb ⟨s,_,_,rfl,_,h,_⟩ ⟨s',_,_,rfl,_,h',_⟩ _
  rw [← h'] at h
  exact apart ma mb h

theorem section_cut {sec : ScanSec 3#usize} (good : GoodScan sec stages (shardOf 2)) {tables owners} (n : Numbered [zero] 1 tables owners) :
    Cuts_ (scans sec) (shardOf 2) owners 2 fun id st => id = zero ∧ st = stages := fun o mo => by
  rw [owner n o mo]
  exact ⟨sec,stages,by simp [scans,vec_val,place_zero],good,by decide,rfl,rfl⟩

/-- **`dedup_named` returns for this section**, for some order in which the threads write, and each row of its table lies in its shard. -/
theorem deduped : ∃ sec pick r, dedup_named (σ := Unit) 2#usize (.mk (fun _ => .whole) pick fun _ => .alone) () (scans sec) names = ok r ∧ ∀ d, r = .Ok d → (∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) →
    ∀ (t : Nat) (table : Slice bald_layout_merge_types.MergeFrag), d.frag_tables.val[t]? = some table → d.deferred.val[t]? = some false → table.val ≠ [] ∧ ∀ row ∈ table.val, row.shard.val < 2 := by
  obtain ⟨sec,_,good⟩ := bucketed
  have fixed_ : ∀ (i : Nat) (r r' : MergeInputId), (scans sec).representatives.val[i]? = some r → (scans sec).representatives.val[place r]? = some r' → place r' = place r := fun i r r' h h' => by
    rw [reps] at h h'
    rw [(first_is h).2,(first_is h').2]
  have back : ∀ (i : Nat) (r : MergeInputId), (scans sec).representatives.val[i]? = some r → place r ≤ i := fun i r h => by
    rw [reps] at h
    rw [(first_is h).2]; exact Nat.zero_le _
  have fit_ (tables owners) (n : Numbered (scans sec).representatives.val (scans sec).representatives.val.length tables owners) : NamesFit (scans sec) names (shardOf 2) owners := by
    rw [reps] at n
    exact fit good tables owners n
  obtain ⟨pick,r,run⟩ := named_returns (σ := Unit) (SHARDS := 2#usize) hashable (fun _ => .whole) (fun _ => .alone) () (scans sec) names (shardOf 2) rfl (by decide) (by decide) (fun f => shard_small 2 f (by decide))
    (by rw [reps]; decide) fixed_ back fit_ (fun _ no => by cases no) (by decide) rfl rfl rfl
  refine ⟨sec,pick,r,run,fun d is tops => ?_⟩
  obtain ⟨starts,slots,made⟩ := named_sound _ () (scans sec) names (shardOf 2) rfl (by rw [reps]; decide) fixed_ back fit_ r run d is
  have n := made.numbered
  rw [reps] at n
  have cut := section_cut good n
  have whole : ∀ (id : MergeInputId) (st : List FragStage), id = zero ∧ st = stages → Fragments_ (σ := Unit) (scans sec) names id st := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨true,true,1,by rw [bytes_zero,data_val]; exact text_cut,fun _ => rfl⟩
  -- What both ways to compare strings leave
  have _leaves := leaves_of_deduped rfl made slots (fit_ _ _ made.numbered) cut whole (fun _ => free)
  intro t table ht now
  obtain ⟨_,_,_,_,_,some_,rows⟩ := rows_inside rfl made slots (fit_ _ _ made.numbered) cut whole (fun id mo => by rw [owner n id mo,bytes_zero,data_val]; decide) tops t table ht now
  exact ⟨some_,fun row mr => (rows row mr).1⟩

/-- The same strings from the parallel scan -/
def quiet : core.ops.function.Fn Unit Std.U64 Unit := ⟨⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩,fun _ _ => ok ()⟩
def part (p : bald_layout_bin_merge_parts.Part 2#usize) : Result (bald_layout_bin_merge_parts.Part 2#usize) := scan_part (σ := Unit) quiet data p true ()
def parts : core.ops.function.Fn Unit (bald_layout_bin_merge_parts.Part 2#usize) (bald_layout_bin_merge_parts.Part 2#usize) :=
  ⟨⟨⟨fun _ p => part p⟩,fun _ p => do let q ← part p; ok (q,())⟩,fun _ p => part p⟩

theorem in_parallel : Ends (do let done_ ← bald_layout_bin_merge_parts.scan parts .alone data (); bald_layout_bin_merge_parts.bucket 3#usize .alone () (alloc.vec.Vec.deref done_)) fun sec =>
    ∃ st, Cut (σ := Unit) data.val true 1 true st data.val.length ∧ GoodScan sec st (shardOf 2) := by
  have long : data.val.length = 5 := by rw [data_val]; rfl
  exact parallel_sound (shards := 2#usize) 3#usize () (by decide) (by decide) rfl parts () .alone data true
    (scan_part_scans (by decide) quiet () data true (by rw [long]; decide) hashable (fun _ => ⟨(),rfl⟩) parts () fun _ => rfl) (by rw [long]; decide) (by rw [long]; exact few (by decide))
    fun _ => by rw [data_val]; rfl

/-- The table for lookups in this section, whose strings have the results 0, 2 and 0 in their shards -/
theorem looked_up : ∃ (sec : ScanSec 3#usize) (t : bald_merge_starts.FragStarts), ordered_starts (σ := Unit) () sec (slice [0#u32,2#u32,0#u32]) (Array.repeat 2#usize 0#u32) false = ok t ∧ Ends (bald_merge_starts.FragStarts.map_offset t 3#u64) fun _ => True := by
  obtain ⟨sec,_,good⟩ := bucketed
  obtain ⟨t,run,ready,rows⟩ := ordered_starts_ends (shards := 2#usize) () sec stages (shardOf 2) good (by decide) (slice [0#u32,2#u32,0#u32]) (by rw [slice_val]; rfl) (Array.repeat 2#usize 0#u32) false rfl
    (by decide) (by decide) fun k f off word base _ _ _ h => by
      have : base ∈ List.replicate 2 0#u32 := List.mem_of_getElem? h
      rw [(List.mem_replicate.mp this).2]
      have := Nat.mod_lt word.val (show 0 < 2^31 by decide)
      show _ + 0 < _
      omega
  exact ⟨sec,t,run,(map_offset_ends ready rows 3#u64).imp fun _ _ => trivial⟩

/-- Four two-byte strings occur in the opposite order in the output.
The third one, at input byte 4, is now at byte 2. -/
theorem short_probe_hit :
    ∃ (t : bald_merge_starts.FragStarts) (st : List FragStage),
      t.try_start 4#u64 = ok (some 2#u64) ∧ Lands st (fun k _ o => o.val = 6 - 2*k) 4 2 := by
  let st : List FragStage := [⟨1#u64,1#u64,2#u32⟩,⟨2#u64,2#u64,2#u32⟩,⟨3#u64,3#u64,2#u32⟩,⟨4#u64,4#u64,2#u32⟩]
  let t : bald_merge_starts.FragStarts :=
    ⟨slice [⟨0#u32,6#u32⟩,⟨2#u32,4#u32⟩,⟨4#u32,2#u32⟩,⟨6#u32,0#u32⟩,⟨8#u32,2#u32⟩],
      bald_merge_radix.Slots.Wide (slice [0#u32])⟩
  have rows : StartRows t.starts.val st (fun k _ o => o.val = 6 - 2*k) := by
    refine ⟨rfl,?_,_,rfl,rfl,?_⟩
    · intro k f here
      match k with
      | 0 | 1 | 2 | 3 => exact ⟨_,rfl,rfl,rfl⟩
      | _ + 4 => simp [st] at here
    · intro k f last here
      obtain rfl : k = 3 := by simp [st] at last; omega
      cases here
      exact ⟨0#u32,rfl,rfl⟩
  have positive : ∀ f ∈ st, 0 < f.len.val := by simp [st]
  have run : t.try_start 4#u64 = ok (some 2#u64) := by
    have shift : (core.num.U64.wrapping_sub 4#u64 1#u64 >>> 6#u32 : Result Std.U64) = ok 0#u64 := by rfl
    have right : Std.U64.wrapping_shr (core.num.U64.wrapping_sub 4#u64 1#u64) 6#u32 = 0#u64 := rfl
    have first : (UScalar.cast .Usize 0#u64 : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)
    have wide : (UScalar.cast .Usize 0#u32 : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)
    have minus : Std.Usize.checked_sub (Slice.len (slice [0#u32])) 1#usize = some 0#usize := by
      rw [show Slice.len (slice [0#u32]) = 1#usize from UScalar.eq_of_val_eq (by simp [slice])]
      have h := Usize.checked_sub_bv_spec 1#usize 1#usize
      split at h
      · rename_i z eq
        rw [eq]
        exact congrArg some (UScalar.eq_of_val_eq (by simp [h]))
      · scalar_tac
    have plus : Std.Usize.checked_add 0#usize 1#usize = some 1#usize := by
      have h := Usize.checked_add_bv_spec 0#usize 1#usize
      split at h
      · rename_i z eq
        rw [eq]
        exact congrArg some (UScalar.eq_of_val_eq (by simp [h]))
      · scalar_tac
    obtain ⟨one,add,wrap,what⟩ := Straight.plusSize 1#usize 0#usize (by scalar_tac)
    obtain rfl : one = 1#usize := UScalar.eq_of_val_eq (by simpa using what)
    have yes : core.convert.num.FromUsizeBool.from true = 1#usize := rfl
    have no : core.convert.num.FromUsizeBool.from false = 0#usize := rfl
    simp [slice] at minus
    set_option linter.unusedSimpArgs false in
    simp [bald_merge_starts.FragStarts.try_start,bald_merge_radix.PreparedOffsetMap.start,bald_merge_radix.FRAG_BUCKET_SHIFT,
      t,slice,shift,right,first,wide,lift,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,
      minus,plus,yes,no,add,wrap,show 1 % Std.Usize.size = 1 by rw [Nat.mod_eq_of_lt (by scalar_tac)],
      Slice.index_usize,core.cmp.impls.OrdUsize.min,core.slice.Slice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get,core.slice.Slice.first_chunk,Array.index_usize]
    exact ⟨rfl,rfl⟩
  exact ⟨t,st,run,try_start_sound rows positive 4#u64 _ run 2#u64 rfl⟩


/-! ## Limits -/

theorem limit {fragments bytes most : Nat} (a : fragments < 2^10) (b : bytes < 2^10) (c : most < 2^10) : Bounded fragments bytes most := by
  refine ⟨by have := few (n := 8 * fragments + 1) (by omega); omega,?_,by omega⟩
  have := Nat.mul_le_mul (Nat.le_of_lt a) (Nat.le_of_lt c)
  omega

def rec_ : Rec := ⟨0x6100000000#u64,0x6100000000#u64,2#u32,0#u32,0#u32,0#u32⟩
def rec1 : Rec := ⟨0#u64,0#u64,1#u32,2#u32,0#u32,1#u32⟩
def rec2 : Rec := ⟨0x6200000000#u64,0x6200000000#u64,2#u32,3#u32,0#u32,2#u32⟩
def inputs : Inputs := ⟨slice [0#u32],slice [4#u64],slice [data]⟩

theorem counted : ([rec_,rec1,rec2].map (cost inputs)).sum < 2^63 :=
  (grouped_counted inputs [rec_,rec1,rec2] (by decide) (by decide) (by rw [show inputs.align.val = [4#u64] from slice_val _ _]; decide)).2

theorem batch_counted : (([rec_,rec1,rec2].map fun r => (inputs,r)).map fun r => cost r.1 r.2).sum < 2^63 :=
  (batches_counted (limit (fragments := 3) (bytes := 5) (most := 4) (by decide) (by decide) (by decide)) ([rec_,rec1,rec2].map fun r => (inputs,r)) (by decide) (by decide) fun r mr al ma => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mr
    rw [show inputs.align.val = [4#u64] from slice_val _ _] at ma
    rw [List.mem_singleton.mp ma]; decide).2

/-- The section of these strings, once in each of two shards -/
theorem shares_counted (r : FragScan) : ([([r,r],4),([r],4)].map fun s : List FragScan × Nat => (s.1.map fun _ => 2).sum).sum = 6 ∧
    ([([r,r],4),([r],4)].map fun s => left_over (fun _ => 2) s.2 s.1 0).sum < 2^63 :=
  ⟨rfl,ends_counted (limit (fragments := 3) (bytes := 6) (most := 4) (by decide) (by decide) (by decide)) [([r,r],4),([r],4)] (by simp) (by simp) (by simp)⟩

theorem records : ∃ (sec : ScanSec 3#usize) (r : FragScan), Cuts data sec.long (fun _ => 2) (slice [r]).val := by
  obtain ⟨sec,_,good⟩ := bucketed
  obtain ⟨_,r,start,_,_,made,at_⟩ := good.record 0 _ rfl
  refine ⟨sec,r,scan_cuts good (by decide) data (by rw [data_val]; decide) _ _ fun x mx => ?_⟩
  rw [slice_val] at mx
  cases List.mem_singleton.mp mx
  exact ⟨0,_,start,rfl,made,at_,by decide⟩

def sink : bald_layout_bin_merge_core.Sink Unit := ⟨fun _ _ _ _ => ok ()⟩
theorem open_ : Accepts sink fun _ _ => True := ⟨fun _ _ _ => trivial,fun _ _ _ _ _ _ => ⟨(),rfl,trivial⟩⟩

/-- One string for an empty table of hashes, and for an empty list of strings -/
theorem string_ends : ∃ (own : Slice FragScan) (long : Slice LongFrag) (t : long_table.Table), own.val.length = 1 ∧
    (∃ output, Returns (dedup_hashed (σ := Unit) (decide ((4#u64 : Std.U64).val ≠ 1)) true sink (own,long) data t output 4#u64 0#u64 ())) ∧
    ∃ output, Returns (dedup_exact (decide ((4#u64 : Std.U64).val ≠ 1)) firstFit sink (own,long) data [] output 4#u64 0#u64 ()) := by
  obtain ⟨sec,r,cuts⟩ := records
  have all := limit (fragments := 1) (bytes := 2) (most := 4) (by decide) (by decide) (by decide)
  obtain ⟨t,_,able,_⟩ := new_open all 4#usize (.inr (by decide))
  have size : (slice [r]).val.length = 1 := by rw [slice_val]; rfl
  have sum : ((slice [r]).val.map fun _ : FragScan => 2).sum = 2 := by rw [slice_val]; rfl
  refine ⟨slice [r],sec.long,t,size,?_,?_⟩
  · obtain ⟨out,_,x,run,_⟩ := hashed_ends_counted (σ := Unit) (before := 0) (spent := 0) sink open_ hashable all true (slice [r]) sec.long data t 4#u64 0#u64 () (fun _ => 2) cuts ⟨2,rfl⟩ (by decide) 0
      (by rw [size]) (by rw [sum]) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (by rw [size]; exact able) trivial
    exact ⟨out,x,run⟩
  · obtain ⟨out,_,x,run,_⟩ := exact_ends_counted (before := 0) (spent := 0) firstFit sink open_ all (slice [r]) sec.long data (first_finds data) [] 4#u64 0#u64 () (fun _ => 2) cuts ⟨2,rfl⟩ (by decide) 0
      (by rw [size]) (by rw [sum]) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ trivial trivial
    exact ⟨out,x,run⟩

/-- The list of strings that `merge_exact` sees is honest for any results. -/
theorem listed (own : Slice FragScan) (results : Slice ExactResult) : Honest (exactMerge (bald_layout_bin_merge_shard.merge_exact.found own results) sink (fun _ => data) results) (results.val.map fun w => w.1.val) (2^32) Sound
    (fun x => PlacedExact ((fun _ => data) x.section.val) x.long x.align.val) (fun m v kept => ∀ b o, Lists (m.table v) b o → ∃ e ∈ kept, e.key = b ∧ e.out = o ∧ e.len = b.length) :=
  exact_honest (bald_layout_bin_merge_shard.merge_exact.found own results) sink (fun _ => data) results Lists fun _ => found_honest own results data

/-- One group with the three records of the section -/
theorem gathered : Recorded [[rec_,rec1,rec2]] [3#u32] fun _ => stages := by
  refine recorded_of_groups (scans := fun _ => stages) (groups := [([rec_,rec1,rec2],[3#u32])]) ⟨fun j c h => ?_,trivial⟩
  match j, h with
  | 0, h =>
    cases h
    exact ⟨rfl,of_three ⟨rec_,by simp,rfl,rfl,rfl,rfl⟩ ⟨rec1,by simp,rfl,rfl,rfl,rfl⟩ ⟨rec2,by simp,rfl,rfl,rfl,rfl⟩⟩
  | _+1, h => simp at h

#print axioms fixed
#print axioms deduped
end bald_layout_bin_merge_dedup.Small
