import Evaluate
import MergeNamesFit
import MergeNamesEnds
import MergeSmallExamples

/-! Two sections of one name and with the same strings, those of MergeSmallExamples. `merge_names` returns for them, and `dedup_named` can go on with what it returns. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_names.Two
open _root_.bald_layout_bin_merge_dedup (Numbered NamesFit place GoodScan shardOf Returns)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans ScanSec MergeInputId)
open _root_.bald_layout_bin_merge_dedup.Small (vec vec_val slice slice_val zero place_zero data data_val stages bucketed few)

@[reducible] def types : Foreign Unit := ⟨Unit,Unit,Unit⟩
attribute [local instance] types

def text : Slice Std.U8 := slice [46#u8,115#u8]
/-- `read_header` isn't translated. It gives this header for each input. -/
def header : Header := ⟨text,⟨50#u64,1#u32,0#u32⟩,4#u64,5#u64,data⟩
@[reducible] def calls : ForeignCalls Unit := ⟨fun _ _ _ _ => ok (.Ok header)⟩
attribute [local instance] calls

def inp : NameInputs (σ := Unit) := ⟨(),slice [],slice [(),()],⟨true,false,false,false,false,false,true⟩,slice [zero,zero],slice [3#usize,3#usize]⟩

theorem all_same {first : Nat} {hs : List Header} (reads : Reads inp first hs) : ∀ h ∈ hs, h = header := fun h mh => by
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mh
  obtain ⟨_,_,run⟩ := reads j h at_
  have := Result.ok_injective run
  cases this; rfl

theorem tally_le {count : Nat → Header → Nat} {c : Nat} : ∀ (hs : List Header) (first : Nat), (∀ i, ∀ h ∈ hs, count i h ≤ c) → tally count first hs ≤ hs.length * c
  | [], _, _ => Nat.zero_le _
  | h :: hs, first, le => by
    have := tally_le hs (first+1) fun i h mh => le i h (.tail _ mh)
    have := le first h (.head _)
    simp only [tally,List.length_cons,Nat.add_mul]
    omega

theorem owned (i : Nat) : ∀ f, ownOf inp i = some f → f.val = 3 := fun f h => by
  unfold ownOf at h
  split at h
  · rename_i g _ at_
    split at h
    · cases h
      have : f ∈ [3#usize,3#usize] := by rw [← slice_val [3#usize,3#usize] (few (by decide))]; exact List.mem_of_getElem? at_
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at this
      rw [this]
      rfl
    · cases h
  · cases h

theorem room (first count : Nat) (small : count ≤ 2) : Room inp first count := fun hs le reads => by
  have a := tally_le (count := fragsOf inp) (c := 3) hs first fun i h _ => by
    unfold fragsOf
    cases o : ownOf inp i with
    | none => exact Nat.zero_le _
    | some f => exact Nat.le_of_eq (owned i f o)
  have b := tally_le (count := bytesOf inp) (c := 5) hs first fun i h mh => by
    rw [all_same reads h mh]
    unfold bytesOf
    cases ownOf inp i with
    | none => exact Nat.zero_le _
    | some f => exact Nat.le_refl 5
  have := few (n := 6) (by decide)
  constructor <;> omega

/-- `merge_names` returns. -/
theorem returns (par : bald_par.Par) : Returns (merge_names par inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments) :=
  merge_names_returns par _ _ _ _ _ _ (by decide) ⟨fun _ _ => ⟨_,rfl⟩,rfl,rfl⟩ fun k _ => by
    rw [Nat.zero_add]; exact room _ _ (Nat.sub_le _ _)

def scans (sec : ScanSec 3#usize) : DedupScans 3#usize := ⟨vec [sec,sec] (by simp),vec [zero,zero],none,true⟩

def every {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β := .from (v.val.map f) (by rw [List.length_map]; exact v.slice.property)
/-- The same names in the translation of `dedup_named` -/
def out (n : MergeNames) : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames :=
  ⟨n.sec_align,n.merge_data,n.names,every (fun m => ⟨m.flags,m.kind,m.mbind⟩) n.name_meta,n.name_align,n.representative_frags_by_name,n.name_alloc,n.representative_bytes,n.sec_ni⟩
theorem same (n : MergeNames) : SameNames n (out n) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [out,every]⟩

/-- **What it returns fits the scans**, for the one table that both sections share. -/
theorem fits {par : bald_par.Par} {n : MergeNames} (run : merge_names par inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments = ok (.Ok n)) :
    ∃ sec, NamesFit (scans sec) (out n) (shardOf 2) [zero] := by
  obtain ⟨sec,_,good⟩ := bucketed
  obtain ⟨hs,rows,named⟩ := names_read par _ _ _ _ _ _ (by decide) (room 0 _ (Nat.le_refl _)) _ run n rfl
  have reps : (scans sec).representatives.val = [zero,zero] := vec_val _ (by decide)
  have long : hs.length = 2 := named.size
  have mem {h : Header} (mh : h ∈ hs) : h = header := all_same named.reads h mh
  refine ⟨sec,fit_of_named named (same n) (room 0 _ (Nat.le_refl _)) (tables := [0#u32,0#u32]) (owners := [zero]) ?_ (by rw [reps,long]; rfl) (by rw [reps]; rfl) (fun h mh => ?_) fun o mo h at_ => ?_⟩
  · rw [reps]
    refine ⟨rfl,by decide,?_,?_,?_⟩
    · intro i r x hr hx
      match i, hr, hx with
      | 0, hr, hx => cases hr; cases hx; exact ⟨zero,rfl,rfl⟩
      | 1, hr, hx => cases hr; cases hx; exact ⟨zero,rfl,rfl⟩
      | _+2, hr, _ => simp at hr
    · intro x y o p hx hy _
      have := (List.getElem?_eq_some_iff.mp hx).1
      have := (List.getElem?_eq_some_iff.mp hy).1
      simp only [List.length_singleton] at *
      omega
    · intro o mo; cases List.mem_singleton.mp mo; exact ⟨by decide,rfl⟩
  · rw [mem mh]; exact ⟨⟨2,rfl⟩,by show data.val.length ≤ 5; rw [data_val]; decide⟩
  · cases List.mem_singleton.mp mo
    rw [mem (List.mem_of_getElem? at_)]
    refine ⟨sec,stages,3#usize,by simp [scans,vec_val,place_zero],good,by decide,by show _ ≤ data.val.length; rw [data_val]; decide,rfl,?_⟩
    rw [good.records]; rfl

run_def both_names : merge_names .alone inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments

/-- Both sections have name index zero and the scan fits that table. -/
theorem shared_name :
    both_names.sec_ni.val.map (fun x : Std.U32 => x.val) = [0,0] ∧
    ∃ sec, NamesFit (scans sec) (out both_names) (shardOf 2) [zero] :=
  ⟨by decide +kernel, fits both_names_run⟩

#print axioms returns
#print axioms fits
#print axioms shared_name
end bald_layout_bin_merge_names.Two
