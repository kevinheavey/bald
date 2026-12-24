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

/-- The row of a fragment, before its shard's base is added to `out_off`. -/
theorem grouped_rests {inputs : Inputs} {starts : List Std.Usize} {final : List bald_layout_merge_types.MergeFrag} {B : Nat} {records : List (List Rec)}
    {counts : List Std.U32} {scans : Nat → List FragStage} (recorded : Recorded records counts scans) {sh : Nat} {tables : List Table}
    {sizes aligns : List Std.U64} {current : Current}
    (shelf : Shelf inputs starts final sh B (fun r => r ∈ records.flatten ∧ shardOfRec r = sh) 0 tables sizes aligns current)
    (fits : ∀ sz ∈ sizes, sz.val ≤ 2^32) :
    ∃ kept : Nat → List (Owned (Hashes × Nat)), (∀ (n : Nat) (sz : Std.U64), sizes[n]? = some sz → Book (kept n) sz.val) ∧
      ∀ (i : Nat) (c : Std.U32) (data : Slice Std.U8) (strings : Bool) (u n : Nat) (sz a al : Std.U64) (nm : Std.U32), counts[i]? = some c →
        Cut data.val strings u true (scans i) data.val.length → inputs.name.val[i]? = some nm → nm.val = n → inputs.align.val[i]? = some al →
        sizes[n]? = some sz → aligns[n]? = some a → ∀ (k : Nat) (f : FragStage), (scans i)[k]? = some f → shardOf 32 f = sh →
          (al.val ≤ a.val ∧ ∃ m, a.val = 2^m) ∧ ∃ (s : Std.Usize) (row : bald_layout_merge_types.MergeFrag) (out : Nat), starts[i]? = some s ∧
            final[s.val + k]? = some row ∧ row.in_off.val = startOf (scans i) k ∧ row.len = f.len ∧ row.shard.val = sh ∧ row.out_off.val = out ∧
            Rests PairOf (kept n) al.val (fragment data (scans i) k f) out := by
  obtain ⟨kept,holds⟩ := shelf.kept
  have table (n : Nat) (sz : Std.U64) (at_ : sizes[n]? = some sz) : ∃ t, tables[n]? = some t := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_,List.getElem?_eq_getElem (by rw [shelf.names]; exact this)⟩
  refine ⟨fun n => sized (kept n),fun n sz at_ => ?_,fun i c data strings u n sz a al nm hc cut hn vn ha hs hal k f at_ mine => ?_⟩
  · obtain ⟨t,ht⟩ := table n sz at_
    exact (holds n sz t at_ ht (fits sz (List.mem_of_getElem? at_))).1.sized
  · obtain ⟨t,ht⟩ := table n sz hs
    obtain ⟨_,_,each⟩ := holds n sz t hs ht (fits sz (List.mem_of_getElem? hs))
    obtain ⟨r,mr,input_,number,staged,offset⟩ := (recorded.each i c hc).2 k f at_
    have where_ : At inputs r n al.val := ⟨⟨nm,by rw [input_]; exact hn,vn⟩,al,by rw [input_]; exact ha,rfl⟩
    have in_ : r ∈ records.flatten ∧ shardOfRec r = sh := ⟨mr,by unfold shardOfRec; rw [staged]; exact mine⟩
    obtain ⟨out,⟨e,me,key,len_,even,at_out⟩,⟨s,row,hs',final_,off_,long_,place,shard⟩⟩ := each r al.val in_ where_
    refine ⟨⟨(shelf.aligned n a hal).2 r al.val in_ where_,(shelf.aligned n a hal).1⟩,s,row,out,by rw [← input_]; exact hs',by rw [← number]; exact final_,
      by rw [off_]; exact offset,by rw [long_,← staged]; rfl,shard,place,?_⟩
    obtain ⟨piece,b,sb,first,second⟩ := cut.pieces k f at_
    have length : (fragment data (scans i) k f).length = f.len.val := by
      have := piece.inside
      simp [fragment]
      omega
    have long_ : r.len = f.len := by rw [← staged]; rfl
    refine ⟨⟨(e.key,e.len),e.len,e.out⟩,List.mem_map.mpr ⟨e,me,rfl⟩,⟨b,sb,?_,?_,?_⟩,?_,at_out,at_out ▸ even⟩
    · rw [key]; dsimp only; rw [first,← staged]; rfl
    · simp only [ite_true] at second
      rw [key]; dsimp only; rw [second,← staged]; rfl
    · rw [length,len_,long_]
    · rw [length]; dsimp only; rw [len_,long_]

#print axioms grouped_rests
end bald_layout_bin_merge_dedup
