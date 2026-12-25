import MergeResultStarts
import MergeLimits

/-! Each shard starts with room for all its fragments. A shard's records are fragments of
their section, so they take no more bytes than the section has, and the limits that Bald
checks for all sections together hold for each shard. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- The length of a record's fragment. -/
noncomputable def spanOf (long : Slice LongFrag) (r : FragScan) : Nat := by
  classical exact if h : ∃ l, FragScan.len r long = ok l then h.choose.val else 0

theorem span_of {long : Slice LongFrag} {r : FragScan} {l : Std.U32} (ran : FragScan.len r long = ok l) : spanOf long r = l.val := by
  have h : ∃ l, FragScan.len r long = ok l := ⟨l,ran⟩
  have same := ran.symm.trans h.choose_spec
  simp only [spanOf,dite_eq_left h]
  exact congrArg UScalar.val (by simpa using same.symm)

/-- The fragments of shard `s`, weighed by `w`. -/
def partOf (g w : FragStage → Nat) (st : List FragStage) (s : Nat) : Nat := (st.map fun f => if g f = s then w f else 0).sum

/-- What the share of each table may cost a shard. -/
noncomputable def costs (share : Nat → Share) (j : Nat) : Nat := left_over (spanOf (share j).long) (share j).align.val (share j).own.val 0

/-- The records of a shard among the first m fragments. -/
theorem run_records {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) {s : Nat} {a : Std.U32} (first : sec.offsets.val[s]? = some a) : ∀ m ≤ st.length,
    (∀ r ∈ (sec.frags.val.drop a.val).take (before g st s m), ∃ k f start, st[k]? = some f ∧ FragScan.new f.h f.h2 start f.len = ok r ∧
      start.val = startOf st k ∧ f.len.val ≤ spanOf sec.long r) ∧
    (((sec.frags.val.drop a.val).take (before g st s m)).map (spanOf sec.long)).sum ≤ startOf st m ∧
    ∀ p, (((sec.frags.val.drop a.val).take (before g st s m)).map (spanOf sec.long)).sum + before g st s m * p ≤ partOf g (fun f => f.len.val + p) (st.take m) s
  | 0, _ => by simp [before]
  | m+1, le => by
    have at_ : st[m]? = some st[m] := List.getElem?_eq_getElem le
    generalize st[m] = f at at_
    obtain ⟨records,bytes,parts⟩ := run_records good filled first m (by omega)
    have grown (p : Nat) : partOf g (fun f => f.len.val + p) (st.take (m+1)) s = partOf g (fun f => f.len.val + p) (st.take m) s + if g f = s then f.len.val + p else 0 := by
      rw [List.take_add_one,at_]; simp [partOf]
    rw [before_step at_,start_step at_]
    by_cases mine : g f = s
    · subst mine
      obtain ⟨off,r,start,here,record,made,begins⟩ := good.record m f at_
      rw [first] at here; cases here
      have span : spanOf sec.long r = f.len.val := span_of (length_ends good filled at_ made begins)
      rw [ite_eq_left rfl,List.take_add_one,List.getElem?_drop,record]
      refine ⟨fun x mx => ?_,?_,fun p => ?_⟩
      · rcases List.mem_append.mp mx with old | new
        · exact records x old
        · have : x = r := by simpa using new
          subst this
          exact ⟨m,f,start,at_,made,begins,span.ge⟩
      · simp only [Option.toList,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,span]
        omega
      · rw [grown,ite_eq_left rfl]
        have := parts p
        simp only [Option.toList,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,span,Nat.succ_mul]
        omega
    · rw [ite_eq_right mine,Nat.add_zero]
      exact ⟨records,by omega,fun p => by rw [grown,ite_eq_right mine]; exact parts p⟩

theorem sum_most {f h : Nat → Nat} : ∀ {l : List Nat}, (∀ j ∈ l, f j ≤ h j) → (l.map f).sum ≤ (l.map h).sum
  | [], _ => le_refl _
  | a :: l, le => by
    have := sum_most (l := l) fun j mj => le j (List.mem_cons_of_mem _ mj)
    have := le a (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons]
    omega

/-- A sum over the tables, by their positions. -/
theorem sum_places {α : Type} (l : List α) (f : α → Nat) (h : Nat → Nat) (same : ∀ (j : Nat) (x : α), l[j]? = some x → h j = f x) :
    ((List.range l.length).map h).sum = (l.map f).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun j one two => ?_
  have lt : j < l.length := by simpa using one
  simp only [List.getElem_map,List.getElem_range]
  exact same j _ (List.getElem?_eq_getElem lt)

/-- What Bald knows of the tables that it merges: their scans, alignments and, over all of them, the limits. -/
structure Within {n : Std.Usize} (i : ShardInputs n) (g : FragStage → Nat) (data : Nat → Slice Std.U8) (fragments bytes most : Nat) : Prop where
  bounded : Bounded fragments bytes most
  each : ∀ id ∈ i.tables.val, ∃ sec st align, i.scans.val[place id]? = some sec ∧ GoodScan sec st g ∧ (∀ f ∈ st, 0 < f.len.val) ∧
    startOf st st.length ≤ (data (place id)).val.length ∧ i.aligns.val[place id]? = some align ∧ (∃ k, align.val = 2^k) ∧ align.val ≤ most
  records : (i.tables.val.map (slotsOf i.scans.val)).sum ≤ fragments
  spans : (i.tables.val.map fun id => (data (place id)).val.length).sum ≤ bytes

/-- The shares of one shard fit the loops, and together the limits. -/
theorem shares_fit {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {data : Nat → Slice Std.U8} {fragments bytes most : Nat}
    (w : Within i g data fragments bytes most) {sh : Std.Usize} (one : sh.val + 1 < n.val) {share : Nat → Share}
    (takes : ∀ j < i.tables.val.length, Takes i sh j (share j)) : ∃ cost : Nat → Nat,
      (∀ j < i.tables.val.length, Whole data (share j) (cost j)) ∧ later (fun j => (share j).own.val.length) i.tables.val.length 0 ≤ fragments ∧
      later cost i.tables.val.length 0 < 2^63 ∧ cost = costs share := by
  have part (j : Nat) (lt : j < i.tables.val.length) : ∃ id, i.tables.val[j]? = some id ∧ (share j).own.val.length ≤ slotsOf i.scans.val id ∧
      ((share j).own.val.map (spanOf (share j).long)).sum ≤ (data (place id)).val.length ∧ (share j).align.val ≤ most ∧
      (∃ k, (share j).align.val = 2^k) ∧ Cuts (data (share j).section.val) (share j).long (spanOf (share j).long) (share j).own.val := by
    obtain ⟨id,first,offset,ni,h1,h2,h3,h4,h5,h6,h7,h8⟩ := takes j lt
    obtain ⟨sec,st,align,s1,good,filled,whole,s2,pow,le⟩ := w.each id (List.mem_of_getElem? h1)
    obtain ⟨s',a,b,p1,p2,p3,up,inside,own,long,_⟩ := shard_part_sound _ _ _ _ h3
    dsimp only at own long
    rw [h2,s1] at p1; cases p1
    rw [h2,s2] at h8; cases h8
    obtain ⟨a',b',ha,hb,sum,_⟩ := good.runs sh.val one
    rw [p2] at ha; cases ha
    rw [p3] at hb; cases hb
    have size : b.val - a.val = before g st sh.val st.length := by omega
    obtain ⟨records,spans,_⟩ := run_records good filled p2 st.length (le_refl _)
    rw [size] at own
    rw [← own,← long] at records spans
    refine ⟨id,h1,?_,spans.trans whole,le,pow,?_⟩
    · simp only [slotsOf,s1,Option.map_some,Option.getD_some,own,List.length_take,List.length_drop]
      omega
    · rw [h2,long]
      rw [long] at records
      exact scan_cuts good filled _ whole _ _ records
  let cost (j : Nat) : Nat := left_over (spanOf (share j).long) (share j).align.val (share j).own.val 0
  let len (j : Nat) : Nat := (share j).own.val.length
  let slots (j : Nat) : Nat := (i.tables.val[j]?.map (slotsOf i.scans.val)).getD 0
  let spans (j : Nat) : Nat := (i.tables.val[j]?.map fun id => (data (place id)).val.length).getD 0
  have slots_ : ((List.range i.tables.val.length).map slots).sum ≤ fragments := by
    rw [sum_places _ (slotsOf i.scans.val) slots fun j x at_ => by simp [slots,at_]]
    exact w.records
  have spans_ : ((List.range i.tables.val.length).map spans).sum ≤ bytes := by
    rw [sum_places _ (fun id => (data (place id)).val.length) spans fun j x at_ => by simp [spans,at_]]
    exact w.spans
  have lens : ((List.range i.tables.val.length).map len).sum ≤ ((List.range i.tables.val.length).map slots).sum := sum_most fun j mj => by
    obtain ⟨id,at_,le,_⟩ := part j (List.mem_range.mp mj)
    simpa [slots,at_] using le
  have costs : ((List.range i.tables.val.length).map cost).sum ≤ ((List.range i.tables.val.length).map fun j => spans j + len j * most).sum :=
    sum_most fun j mj => by
      obtain ⟨id,at_,_,le,small,_⟩ := part j (List.mem_range.mp mj)
      have := left_over_most (size := spanOf (share j).long) small (share j).own.val
      simp only [cost,spans,len,at_,Option.map_some,Option.getD_some]
      omega
  have split (l : List Nat) : (l.map fun j => spans j + len j * most).sum = (l.map spans).sum + (l.map len).sum * most := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]; omega
  rw [split] at costs
  have gaps := w.bounded.gaps
  have most_ := w.bounded.bytes
  have few := w.bounded.few
  have := Nat.mul_le_mul_right most (lens.trans slots_)
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have all (f : Nat → Nat) (c : Nat) : later f c 0 = ((List.range c).map f).sum := by simp [later]
  refine ⟨cost,fun j lt => ?_,by rw [all]; exact lens.trans slots_,by rw [all]; omega,rfl⟩
  obtain ⟨id,at_,le,_,_,pow,cuts⟩ := part j lt
  have mine : slotsOf i.scans.val id ≤ (i.tables.val.map (slotsOf i.scans.val)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? at_))
  have := w.records
  exact ⟨pow,by omega,_,cuts,le_refl _⟩

/-- Tables that are open for all fragments, with ends of zero, are ready for the first table. -/
theorem unspent_first {T S : Type} {able : T → Nat → Prop} {open_ : S → Nat → Prop} (down : ∀ t n, able t (n+1) → able t n)
    (down' : ∀ s n, open_ s (n+1) → open_ s n) {names count fragments : Nat} {size cost : Nat → Nat} (few : later size count 0 ≤ fragments)
    (cheap : later cost count 0 < 2^63) {m : Tables T S} {ends : List Std.U64} (new_ : ends = List.replicate names 0#u64)
    (tables : ∀ v < names, able (m.table v) fragments ∧ open_ (m.sink v) fragments) : Unspent able open_ names count size cost 0 (m,ends) := by
  subst new_
  refine ⟨by simp,fun v lt => ?_⟩
  obtain ⟨one,two⟩ := tables v lt
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le few
  rw [eq,Nat.add_comm] at one two
  exact ⟨fewer down _ _ one,fewer down' _ _ two,0#u64,by simp [lt],by simpa using cheap⟩

/-- The tables of the scans, names, alignments and `result_starts`. -/
theorem tabled_of_within {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {data : Nat → Slice Std.U8} {fragments bytes most names shards : Nat}
    (w : Within i g data fragments bytes most) (wide : n.val = shards + 1)
    (named : ∀ id ∈ i.tables.val, ∃ ni, i.names.val[place id]? = some ni ∧ ni.val < names)
    (starts : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) i.starts.val) :
    Tabled i shards (i.tables.val.map (slotsOf i.scans.val)).sum := by
  refine tabled_of_starts (fun id mem => ?_) starts rfl
  obtain ⟨sec,st,align,a,good,_,_,b,_⟩ := w.each id mem
  obtain ⟨ni,c,_⟩ := named id mem
  exact ⟨sec,ni,align,a,c,b,ordered_of_scan good wide⟩

/-- All shards return: `make` merges one table, and each new table takes all fragments. -/
theorem every_shard_ends {T S α : Type} (blank : α) {make : Slice α → SectionMerge (Tables T S)} {able : T → Nat → Prop} {open_ : S → Nat → Prop}
    (down : ∀ t n, able t (n+1) → able t n) (down' : ∀ s n, open_ s (n+1) → open_ s n) {data : Nat → Slice Std.U8} {names : Nat}
    (fills : ∀ (count : Nat) (share : Nat → Share) (cost : Nat → Nat), (∀ k < count, (share k).output < names) → (∀ k < count, Whole data (share k) (cost k)) →
      Fills make count share (Unspent able open_ names count (fun k => (share k).own.val.length) cost))
    {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {fragments bytes most shards : Nat}
    (w : Within i g data fragments bytes most) (wide : n.val = shards + 1)
    (named : ∀ id ∈ i.tables.val, ∃ ni, i.names.val[place id]? = some ni ∧ ni.val < names)
    (starts : SlotStarts (i.tables.val.map (slotsOf i.scans.val)) i.starts.val) (ends aligns : Slice Std.U64)
    (ends_ : ends.val = List.replicate names 0#u64) (aligns_ : aligns.val.length = names) (m : Nat → Tables T S)
    (tables : ∀ sh < shards, ∀ v < names, able ((m sh).table v) fragments ∧ open_ ((m sh).sink v) fragments) :
    ∃ results : Slice α, results.val.length = (i.tables.val.map (slotsOf i.scans.val)).sum ∧ ∀ sh : Std.Usize, sh.val < shards →
      Returns (merge_shard (make results) sh i ends aligns (m sh.val)) := by
  have small : shards ≤ Std.Usize.max := by have := n.hBounds; scalar_tac
  have total : (i.tables.val.map (slotsOf i.scans.val)).sum ≤ Std.Usize.max := by have := w.records; have := w.bounded.few; omega
  obtain ⟨share,takes,apart,inside⟩ := tabled_shares (tabled_of_within w wide named starts) small
  have outputs (sh : Nat) (lt : sh < shards) (j : Nat) (lt' : j < i.tables.val.length) : (share sh j).output < names := by
    obtain ⟨id,_,_,ni,h1,h2,_,_,_,h6,h7,_⟩ := takes (Usize.ofNatCore sh (by scalar_tac)) (by simpa using lt) j lt'
    obtain ⟨ni',a,b⟩ := named id (List.mem_of_getElem? h1)
    simp only [Usize.ofNatCore_val_eq] at h2 h6 h7
    rw [h2,a] at h6; cases h6
    rw [h7]; exact b
  have fit (sh : Nat) (lt : sh < shards) : ∃ cost : Nat → Nat, (∀ j < i.tables.val.length, Whole data (share sh j) (cost j)) ∧
      later (fun j => (share sh j).own.val.length) i.tables.val.length 0 ≤ fragments ∧ later cost i.tables.val.length 0 < 2^63 := by
    obtain ⟨us,rfl⟩ : ∃ us : Std.Usize, us.val = sh := ⟨Usize.ofNatCore sh (by scalar_tac),by simp⟩
    obtain ⟨cost,a,b,c,_⟩ := shares_fit w (by omega) (takes us lt)
    exact ⟨cost,a,b,c⟩
  choose! cost whole few cheap using fit
  obtain ⟨results,size,ran⟩ := shards_end blank (make := make) (share := share) (total := (i.tables.val.map (slotsOf i.scans.val)).sum)
    (good := fun sh => Unspent able open_ names i.tables.val.length (fun k => (share sh k).own.val.length) (cost sh))
    (fun sh lt => fills _ _ _ (outputs sh lt) (whole sh lt)) takes
    (fun sh lt sh' lt' j a j' b ne _ _ => apart sh lt sh' lt' j a j' b ne) inside total (fun _ => ends) (fun _ => aligns)
    (fun _ => by rw [aligns_,ends_]; simp) (fun sh lt j lt' => by rw [ends_]; simpa using outputs sh lt j lt') m
    (fun sh lt => unspent_first down down' (few sh lt) (cheap sh lt) ends_ (tables sh lt))
  refine ⟨results,size,fun sh lt => ?_⟩
  obtain ⟨r,run,_⟩ := ran sh lt
  exact ⟨r,run⟩

#print axioms run_records
#print axioms shares_fit
#print axioms unspent_first
#print axioms every_shard_ends
end bald_layout_bin_merge_dedup
