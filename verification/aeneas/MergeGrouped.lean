import MergeShelf
import MergeRows

/-! The tables of the grouped route: each fragment has the row that the route for
single sections would give it, up to the choice of hashes that are compared. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The groups hold a record for each fragment of each input, whose scan is `scans i`. The closure in
`scan_group` makes them while `split` cuts the section, in input order. -/
structure Recorded (records : List (List Rec)) (counts : List Std.U32) (scans : Nat → List FragStage) : Prop where
  each : ∀ (i : Nat) (c : Std.U32), counts[i]? = some c → c.val = (scans i).length ∧
    ∀ (k : Nat) (f : FragStage), (scans i)[k]? = some f → ∃ r ∈ records.flatten, r.input.val = i ∧ r.fragment.val = k ∧ stage r = f ∧
      r.in_off.val = startOf (scans i) k

/-- These are the hashes and the length of the bytes. The table compares all three. -/
def PairOf (k : Hashes × Nat) (b : Bytes) : Prop := ∃ s : Slice Std.U8, s.val = b ∧ merge_hash s = ok k.1.1 ∧ merge_hash2 s = ok k.1.2 ∧ b.length = k.2

/-- Entries with their length in the key. -/
def sized (kept : List (Owned Hashes)) : List (Owned (Hashes × Nat)) := kept.map fun e => ⟨(e.key,e.len),e.len,e.out⟩

theorem Book.sized {kept : List (Owned Hashes)} : ∀ {top : Nat}, Book kept top → Book (sized kept) top := by
  induction kept with
  | nil => intro _ _; trivial
  | cons e kept ih => intro top h; exact ⟨h.1,ih h.2⟩

/-- The sections that are scanned and placed together. An ordinary link has one batch. A linker script's block has
one for each 128 MiB. -/
structure Batch where
  inputs : Inputs
  starts : List Std.Usize
  final : List bald_layout_merge_types.MergeFrag
  records : List (List Rec)
  counts : List Std.U32
  scans : Nat → List FragStage
  recorded : Recorded records counts scans

/-- What a shard has after some batches. -/
structure Stocked (batches : List Batch) (sh : Nat) (kept : Nat → List (Owned Hashes)) (tables : List Table) (sizes aligns : List Std.U64) : Prop where
  held : Held kept tables sizes aligns
  rows : ∀ b ∈ batches, ∀ (n : Nat) (sz : Std.U64), sizes[n]? = some sz → sz.val ≤ 2^32 → ∀ r ∈ b.records.flatten, shardOfRec r = sh → ∀ al, At b.inputs r n al →
    ∃ out, Has (kept n) r al out ∧ RowFor b.inputs b.starts b.final sh r out
  aligned : ∀ b ∈ batches, ∀ (n : Nat) (a : Std.U64), aligns[n]? = some a → ∀ r ∈ b.records.flatten, shardOfRec r = sh → ∀ al, At b.inputs r n al → al ≤ a.val

/-- A new shard. -/
theorem stocked_new {sh : Nat} {tables : List Table} {sizes aligns : List Std.U64} (names : tables.length = sizes.length) (fresh_ : ∀ sz ∈ sizes, sz.val = 0)
    (ones : ∀ a ∈ aligns, a.val = 1) (empty : ∀ t ∈ tables, Among (fun _ => False) t.slots) : Stocked [] sh (fun _ => []) tables sizes aligns :=
  ⟨held_new names fresh_ ones empty,by simp,by simp⟩

/-- One more batch (`place_groups_sound`). -/
theorem Stocked.next {batches : List Batch} {sh : Nat} {kept : Nat → List (Owned Hashes)} {tables tables' : List Table} {sizes aligns sizes' aligns' : List Std.U64}
    (old : Stocked batches sh kept tables sizes aligns) (b : Batch) {B : Nat} {current : Current}
    (shelf : Shelf b.inputs b.starts b.final sh B (fun r => r ∈ b.records.flatten ∧ shardOfRec r = sh) 0 kept tables' sizes' aligns' current)
    (grown : Grown sizes sizes') (risen : Grown aligns aligns') : ∃ kept', Stocked (b :: batches) sh kept' tables' sizes' aligns' := by
  obtain ⟨kept',holds⟩ := shelf.kept
  have table (n : Nat) (sz : Std.U64) (at_ : sizes'[n]? = some sz) : ∃ t, tables'[n]? = some t := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_,List.getElem?_eq_getElem (by rw [shelf.names]; exact this)⟩
  refine ⟨kept',⟨shelf.names,fun n sz t hs ht le => ?_,fun a m => ?_⟩,fun c mc n sz hs le r mr mine al where_ => ?_,fun c mc n a ha r mr mine al where_ => ?_⟩
  · obtain ⟨_,book,among,_⟩ := holds n sz t hs ht le
    exact ⟨book,among⟩
  · obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp m
    exact (shelf.aligned n a at_).1
  · obtain ⟨t,ht⟩ := table n sz hs
    obtain ⟨more,_,_,mine_⟩ := holds n sz t hs ht le
    rcases List.mem_cons.mp mc with rfl | mc
    · exact mine_ r al ⟨mr,mine⟩ where_
    · obtain ⟨sz0,h0,less⟩ := grown n sz hs
      obtain ⟨out,has,row⟩ := old.rows c mc n sz0 h0 (less.trans le) r mr mine al where_
      exact ⟨out,has.later more,row⟩
  · rcases List.mem_cons.mp mc with rfl | mc
    · exact (shelf.aligned n a ha).2 r al ⟨mr,mine⟩ where_
    · obtain ⟨a0,h0,less⟩ := risen n a ha
      exact (old.aligned c mc n a0 h0 r mr mine al where_).trans less

/-- The row of a fragment, before its shard's base is added to `out_off`. -/
theorem grouped_rests {batches : List Batch} {sh : Nat} {held_ : Nat → List (Owned Hashes)} {tables : List Table} {sizes aligns : List Std.U64}
    (stocked : Stocked batches sh held_ tables sizes aligns) (fits : ∀ sz ∈ sizes, sz.val ≤ 2^32) :
    ∃ kept : Nat → List (Owned (Hashes × Nat)), (∀ (n : Nat) (sz : Std.U64), sizes[n]? = some sz → Book (kept n) sz.val) ∧ ∀ b ∈ batches,
      ∀ (i : Nat) (c : Std.U32) (data : Slice Std.U8) (strings : Bool) (u n : Nat) (sz a al : Std.U64) (nm : Std.U32), b.counts[i]? = some c →
        Cut data.val strings u true (b.scans i) data.val.length → b.inputs.name.val[i]? = some nm → nm.val = n → b.inputs.align.val[i]? = some al →
        sizes[n]? = some sz → aligns[n]? = some a → ∀ (k : Nat) (f : FragStage), (b.scans i)[k]? = some f → shardOf 32 f = sh →
          (al.val ≤ a.val ∧ ∃ m, a.val = 2^m) ∧ ∃ (s : Std.Usize) (row : bald_layout_merge_types.MergeFrag) (out : Nat), b.starts[i]? = some s ∧
            b.final[s.val + k]? = some row ∧ row.in_off.val = startOf (b.scans i) k ∧ row.len = f.len ∧ row.shard.val = sh ∧ row.out_off.val = out ∧
            Rests PairOf (kept n) al.val (fragment data (b.scans i) k f) out := by
  have table (n : Nat) (sz : Std.U64) (at_ : sizes[n]? = some sz) : ∃ t, tables[n]? = some t := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_,List.getElem?_eq_getElem (by rw [stocked.held.names]; exact this)⟩
  refine ⟨fun n => sized (held_ n),fun n sz at_ => ?_,fun b mb i c data strings u n sz a al nm hc cut hn vn ha hs hal k f at_ mine => ?_⟩
  · obtain ⟨t,ht⟩ := table n sz at_
    exact (stocked.held.kept n sz t at_ ht (fits sz (List.mem_of_getElem? at_))).1.sized
  · obtain ⟨r,mr,input_,number,staged,offset⟩ := (b.recorded.each i c hc).2 k f at_
    have where_ : At b.inputs r n al.val := ⟨⟨nm,by rw [input_]; exact hn,vn⟩,al,by rw [input_]; exact ha,rfl⟩
    have in_ : shardOfRec r = sh := by unfold shardOfRec; rw [staged]; exact mine
    obtain ⟨out,⟨e,me,key,len_,even,at_out⟩,⟨s,row,hs',final_,off_,long_,place,shard⟩⟩ := stocked.rows b mb n sz hs (fits sz (List.mem_of_getElem? hs)) r mr in_ al.val where_
    refine ⟨⟨stocked.aligned b mb n a hal r mr in_ al.val where_,stocked.held.even a (List.mem_of_getElem? hal)⟩,s,row,out,by rw [← input_]; exact hs',by rw [← number]; exact final_,
      by rw [off_]; exact offset,by rw [long_,← staged]; rfl,shard,place,?_⟩
    obtain ⟨piece,bs,sb,first,second⟩ := cut.pieces k f at_
    have length : (fragment data (b.scans i) k f).length = f.len.val := by
      have := piece.inside
      simp [fragment]
      omega
    have long_ : r.len = f.len := by rw [← staged]; rfl
    refine ⟨⟨(e.key,e.len),e.len,e.out⟩,List.mem_map.mpr ⟨e,me,rfl⟩,⟨bs,sb,?_,?_,?_⟩,?_,at_out,at_out ▸ even⟩
    · rw [key]; dsimp only; rw [first,← staged]; rfl
    · simp only [ite_true] at second
      rw [key]; dsimp only; rw [second,← staged]; rfl
    · rw [length,len_,long_]
    · rw [length]; dsimp only; rw [len_,long_]

#print axioms grouped_rests
#print axioms Stocked.next
end bald_layout_bin_merge_dedup
