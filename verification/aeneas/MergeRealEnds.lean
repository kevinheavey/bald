import MergeFollowsExact

/-! All shards return with the merges that `dedup_named` runs, for one array of result words. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

theorem new_begins {h h2 : Std.U64} {start len : Std.U32} {r : FragScan} (made : FragScan.new h h2 start len = ok r) : r.in_off = start := by
  unfold FragScan.new at made
  obtain ⟨_,_,made⟩ := bound made
  try obtain ⟨_,_,made⟩ := bound made
  try obtain ⟨_,_,made⟩ := bound made
  try obtain ⟨_,_,made⟩ := bound made
  try obtain ⟨_,_,made⟩ := bound made
  rw [← ok_same made]

/-- The records of a shard start one behind the other. -/
theorem run_sorted {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) {s : Nat} {a : Std.U32} (first : sec.offsets.val[s]? = some a) : ∀ m ≤ st.length,
    (((sec.frags.val.drop a.val).take (before g st s m)).map (·.in_off.val)).Pairwise (· < ·) ∧
    ∀ x ∈ ((sec.frags.val.drop a.val).take (before g st s m)).map (·.in_off.val), x < startOf st m
  | 0, _ => by simp [before]
  | m+1, le => by
    have at_ : st[m]? = some st[m] := List.getElem?_eq_getElem le
    generalize st[m] = f at at_
    obtain ⟨sorted,below⟩ := run_sorted good filled first m (by omega)
    have some_ := filled f (List.mem_of_getElem? at_)
    rw [before_step at_,start_step at_]
    by_cases mine : g f = s
    · subst mine
      obtain ⟨off,r,start,here,record,made,begins⟩ := good.record m f at_
      rw [first] at here; cases here
      have is : r.in_off.val = startOf st m := by rw [new_begins made]; exact begins
      rw [ite_eq_left rfl,List.take_add_one,List.getElem?_drop,record]
      simp only [Option.toList,List.map_append,List.map_cons,List.map_nil]
      refine ⟨List.pairwise_append.mpr ⟨sorted,by simp,fun x mx y my => ?_⟩,fun x mx => ?_⟩
      · rw [List.mem_singleton.mp my,is]; exact below x mx
      · rcases List.mem_append.mp mx with old | new
        · have := below x old; omega
        · rw [List.mem_singleton.mp new,is]; omega
    · rw [ite_eq_right mine,Nat.add_zero]
      exact ⟨sorted,fun x mx => by have := below x mx; omega⟩

/-- No two fragments of a share start at the same place. -/
theorem share_distinct {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {data : Nat → Slice Std.U8} {fragments bytes most : Nat} (w : Within i g data fragments bytes most)
    {sh sec : Std.Usize} (one : sh.val + 1 < n.val) {own long off} (part : shard_part i.scans sec sh = ok (own,long,off)) (known : ∃ id ∈ i.tables.val, sec.val = place id) :
    (own.val.map (·.in_off)).Nodup := by
  obtain ⟨id,mem,is⟩ := known
  obtain ⟨s,st,align,s1,good,filled,_⟩ := w.each id mem
  obtain ⟨s',a,b,p1,p2,p3,up,inside,own_,_⟩ := shard_part_sound _ _ _ _ part
  dsimp only at own_
  rw [is,s1] at p1; cases p1
  obtain ⟨a',b',ha,hb,sum,_⟩ := good.runs sh.val one
  rw [p2] at ha; cases ha
  rw [p3] at hb; cases hb
  have size : b.val - a.val = before g st sh.val st.length := by omega
  have sorted := (run_sorted good filled p2 st.length (le_refl _)).1
  rw [← size,← own_] at sorted
  exact List.pairwise_map.mpr ((List.pairwise_map.mp sorted).imp fun {x y} lt same => by rw [same] at lt; exact Nat.lt_irrefl _ lt)

deriving instance Inhabited for long_table.Table

/-- All shards return with the merge by hashes that `dedup_named` runs, for one array of result words.
The tables need room for all fragments, which `new_open` gives for every capacity that `dedup_named` asks for. -/
theorem hashed_shards_end (hashable : Hashable (σ := σ)) {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {data : Slice (Slice Std.U8)} {hashed2 : Bool}
    {names fragments bytes most shards : Nat} (w : Within i g (bytesIn data) fragments bytes most) (wide : n.val = shards + 1)
    (named : ∀ id ∈ i.tables.val, ∃ ni, i.names.val[place id]? = some ni ∧ ni.val < names) (known : ∀ id ∈ i.tables.val, place id < data.val.length)
    (starts : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) i.starts.val) (ends aligns : Slice Std.U64)
    (ends_ : ends.val = List.replicate names 0#u64) (aligns_ : aligns.val.length = names) (m : Nat → HashedMerge)
    (tables : ∀ sh < shards, (m sh).tables.val.length = names ∧ (∀ t ∈ (m sh).tables.val, Open t fragments) ∧ ∀ v, (m sh).writes = some v → v.val.length = names) :
    ∃ words : Slice Std.U32, words.val.length = (i.tables.val.map (slotsOf i.scans.val)).sum ∧ ∀ sh : Std.Usize, sh.val < shards →
      Returns (merge_shard HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge sh i ends aligns { m sh.val with data := data, results := cells words, hashed2 := hashed2 }) := by
  classical
  let simple (sh : Nat) : Tables long_table.Table Unit := ⟨fun v => (m sh).tables.val.getD v default,fun _ => ()⟩
  obtain ⟨words,size,all⟩ := every_shard_ends 0#u32 (make := fun words => hashedMerge (⟨fun s _ _ _ => ok s⟩ : Sink Unit) hashed2 (bytesIn data) (cells words)) (able := Open) (open_ := fun _ _ => True)
    (fun t n o => ⟨o.sound,o.least,o.few,o.room,by have := o.limit; omega⟩) (fun _ _ _ => trivial) (names := names)
    (fun count share cost a b => hashed_fills _ quiet_accepts hashable hashed2 (bytesIn data) a b) w wide named starts ends aligns ends_ aligns_ simple
    (fun sh lt v small => ⟨by
      obtain ⟨len,open_,_⟩ := tables sh lt
      have at_ : v < (m sh).tables.val.length := by omega
      simp only [simple,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem at_,Option.getD_some]
      exact open_ _ (List.getElem_mem at_),trivial⟩)
  refine ⟨words,size,fun sh lt => ?_⟩
  obtain ⟨r,ran⟩ := all sh lt
  obtain ⟨len,_,writes⟩ := tables sh.val lt
  obtain ⟨x,run,_⟩ := merge_shard_follows (two := HashedMerge.Insts.Bald_layout_bin_merge_shardSectionMerge) i sh names (SameHashed data (cells words) hashed2 names)
    (fun m1 m2 slot own long off sec start align top r part mem small rel ran => hashed_follows (by obtain ⟨id,mem,eq⟩ := mem; rw [eq]; exact known id mem) small rel ran)
    ends aligns (by rw [ends_]; simp) (m2 := { m sh.val with data := data, results := cells words, hashed2 := hashed2 })
    ⟨rfl,rfl,rfl,len,writes,fun v t at_ => by simp only [simple,List.getD_eq_getElem?_getD]; rw [show (m sh.val).tables.val[v]? = some t from at_]; rfl⟩ ran
  exact ⟨_,run⟩

/-- The same for the merge that compares bytes. Its tables return for any capacity. -/
theorem exact_shards_end {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {data : Slice (Slice Std.U8)}
    {names fragments bytes most shards : Nat} (w : Within i g (bytesIn data) fragments bytes most) (wide : n.val = shards + 1)
    (named : ∀ id ∈ i.tables.val, ∃ ni, i.names.val[place id]? = some ni ∧ ni.val < names) (known : ∀ id ∈ i.tables.val, place id < data.val.length)
    (starts : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) i.starts.val) (ends aligns : Slice Std.U64)
    (ends_ : ends.val = List.replicate names 0#u64) (aligns_ : aligns.val.length = names) (m : Nat → ExactMerge)
    (tables : ∀ sh < shards, (m sh).tables.val.length = names ∧ ∀ v, (m sh).writes = some v → v.val.length = names) :
    ∃ words : Slice Std.U64, words.val.length = (i.tables.val.map (slotsOf i.scans.val)).sum ∧ ∀ sh : Std.Usize, sh.val < shards →
      Returns (merge_shard ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge sh i ends aligns { m sh.val with data := data, results := cells words }) := by
  classical
  let simple (sh : Nat) : Tables FirstFitTable Unit := ⟨fun v => (m sh).tables.val.getD v default,fun _ => ()⟩
  obtain ⟨words,size,all⟩ := every_shard_ends 0#u64 (make := fun words => exactMerge firstFit (⟨fun s _ _ _ => ok s⟩ : Sink Unit) (bytesIn data) (cells words)) (able := fun _ _ => True) (open_ := fun _ _ => True)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (names := names)
    (fun count share cost a b => exact_fills _ _ quiet_accepts (bytesIn data) (fun sec => first_finds _) a b) w wide named starts ends aligns ends_ aligns_ simple
    (fun sh lt v small => ⟨trivial,trivial⟩)
  refine ⟨words,size,fun sh lt => ?_⟩
  obtain ⟨r,ran⟩ := all sh lt
  obtain ⟨len,writes⟩ := tables sh.val lt
  obtain ⟨x,run,_⟩ := merge_shard_follows (two := ExactMerge.Insts.Bald_layout_bin_merge_shardSectionMerge) i sh names (SameExact data (cells words) names)
    (fun m1 m2 slot own long off sec start align top r part mem small rel ran => exact_follows (share_distinct w (by omega) part mem) (by obtain ⟨id,mem,eq⟩ := mem; rw [eq]; exact known id mem) small rel ran)
    ends aligns (by rw [ends_]; simp) (m2 := { m sh.val with data := data, results := cells words })
    ⟨rfl,rfl,len,writes,fun v t at_ => by simp only [simple,List.getD_eq_getElem?_getD]; rw [show (m sh.val).tables.val[v]? = some t from at_]; rfl⟩ ran
  exact ⟨_,run⟩

#print axioms new_begins
#print axioms run_sorted
#print axioms share_distinct
#print axioms hashed_shards_end
#print axioms exact_shards_end
end bald_layout_bin_merge_dedup
