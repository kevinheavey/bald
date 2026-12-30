import MergeNamesJoin
import MergeDeduped

/-! From `merge_names` to `dedup_named`: what the first returns is what the second needs (`NamesFit`). -/
open Aeneas Aeneas.Std Result PartialLoop
namespace bald_layout_bin_merge_names
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open _root_.bald_layout_bin_merge_dedup (Numbered NamesFit place slotsOf bytesIn startOf GoodScan read_vec)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans FragStage)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- Both translations have a `MergeNames`. These two are the same. -/
structure SameNames (n : MergeNames) (d : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames) : Prop where
  names : d.names.val = n.names.val
  sec_align : d.sec_align.val = n.sec_align.val
  merge_data : d.merge_data.val = n.merge_data.val
  name_align : d.name_align.val = n.name_align.val
  frags : d.representative_frags_by_name.val = n.representative_frags_by_name.val
  bytes : d.representative_bytes = n.representative_bytes
  sec_ni : d.sec_ni.val = n.sec_ni.val
  name_alloc : d.name_alloc.val = n.name_alloc.val
  meta_ : d.name_meta.val.map (fun m => (m.flags,m.kind,m.mbind)) = n.name_meta.val.map (fun m => (m.flags,m.kind,m.mbind))

theorem sum_distinct {F : Nat → Nat} {l : List Nat} {n : Nat} (nodup : l.Nodup) (below : ∀ x ∈ l, x < n) : (l.map F).sum ≤ ((List.range n).map F).sum := by
  have sub : l.Subperm (List.range n) := nodup.subperm fun x mx => List.mem_range.mpr (below x mx)
  obtain ⟨l',perm,sub⟩ := sub
  rw [← (perm.map F).sum_eq]
  exact (sub.map F).sum_le_sum fun _ _ => Nat.zero_le _

theorem tally_range (count : Nat → Header → Nat) : ∀ (hs : List Header) (first : Nat),
    tally count first hs = ((List.range hs.length).map fun j => ((hs[j]?).map (count (first+j))).getD 0).sum
  | [], first => by simp [tally]
  | h :: hs, first => by
    rw [tally,tally_range count hs (first+1),List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [List.getElem?_cons_zero,Option.map_some,Option.getD_some,Nat.add_zero]
    congr 3
    funext j
    simp [Function.comp,Nat.add_assoc,Nat.add_comm 1 j]

theorem fit_of_named {N : Std.Usize} {inp : NameInputs} {hs : List Header} {rows : List Row} {n : MergeNames} {d} (named : Named inp hs rows n) (same : SameNames n d)
    (room : Room inp 0 inp.merge_inputs.val.length) {scans : DedupScans N} {g : FragStage → Nat} {tables owners} (numbered : Numbered scans.representatives.val scans.representatives.val.length tables owners)
    (one : scans.representatives.val.length = hs.length) (reps : inp.representatives.val.map placeOf = scans.representatives.val.map place)
    (headers : ∀ h ∈ hs, (∃ k, h.align.val = 2^k) ∧ h.data.val.length ≤ h.size.val)
    (scanned : ∀ o ∈ owners, ∀ h, hs[place o]? = some h → ∃ sec st f, scans.sections.val[place o]? = some sec ∧ GoodScan sec st g ∧ (∀ f ∈ st, 0 < f.len.val) ∧
      startOf st st.length ≤ h.data.val.length ∧ inp.fragments.val[place o]? = some f ∧ f.val = sec.frags.val.length) : NamesFit scans d g owners := by
  have header (o) (mo : o ∈ owners) : ∃ h, hs[place o]? = some h := ⟨_,List.getElem?_eq_getElem (by rw [← one]; exact (numbered.below o mo).1)⟩
  have data (j : Nat) (h : Header) (at_ : hs[j]? = some h) : bytesIn d.merge_data.deref j = h.data := by
    unfold bytesIn
    rw [read_vec,same.merge_data,named.merge_data,List.getElem?_map,at_]
    rfl
  obtain ⟨roomF,_⟩ := room hs (by rw [named.size]) named.reads
  have counts : (d.representative_frags_by_name.val.map (·.val)).sum = tally (fragsOf inp) 0 hs := by
    rw [same.frags,named.frags]; exact named.all_frags
  -- An owner represents itself, so its fragments and bytes are counted.
  have own (o) (mo : o ∈ owners) (h : Header) (at_ : hs[place o]? = some h) : slotsOf scans.sections.val o = fragsOf inp (place o) h ∧ (bytesIn d.merge_data.deref (place o)).val.length ≤ bytesOf inp (place o) h := by
    obtain ⟨sec,st,f,h1,_,_,_,h2,h3⟩ := scanned o mo h at_
    have mine := (numbered.below o mo).2
    have rep := congrArg (·[place o]?) reps
    simp only [List.getElem?_map,mine,Option.map_some] at rep
    obtain ⟨r,r_,eq⟩ := Option.map_eq_some_iff.mp rep
    have is : ownOf inp (place o) = some f := by unfold ownOf; rw [r_,h2]; exact ite_eq_left eq
    refine ⟨by simp [slotsOf,h1,fragsOf,is,h3],?_⟩
    rw [data _ h at_]
    simpa [bytesOf,is] using (headers h (List.mem_of_getElem? at_)).2
  have distinct : (owners.map place).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j lt inside eq
    rw [List.length_map] at inside
    simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_eq_getElem (Nat.lt_trans lt inside),Option.map_some,Option.some.injEq] at eq
    exact absurd (numbered.apart i j _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) eq) (by omega)
  -- So the counts of the owners are part of the sum over all inputs.
  have most (count : Nat → Header → Nat) (f : _ → Nat) (le : ∀ o ∈ owners, ∀ h, hs[place o]? = some h → f o ≤ count (place o) h) : (owners.map f).sum ≤ tally count 0 hs := by
    rw [tally_range]
    refine Nat.le_trans ?_ (sum_distinct distinct fun x mx => ?_)
    · rw [List.map_map]
      refine List.sum_le_sum fun o mo => ?_
      obtain ⟨h,at_⟩ := header o mo
      simpa [Function.comp,at_] using le o mo h at_
    · obtain ⟨o,mo,rfl⟩ := List.mem_map.mp mx
      rw [← one]; exact (numbered.below o mo).1
  refine ⟨fun o mo => ?_,by rw [counts]; exact roomF,?_,?_⟩
  · obtain ⟨h,at_⟩ := header o mo
    obtain ⟨sec,st,f,h1,h2,h3,h4,_⟩ := scanned o mo h at_
    obtain ⟨ni,a,m,n1,n2,n3⟩ := named.each _ h at_
    have lt := (List.getElem?_eq_some_iff.mp n2).1
    obtain ⟨most,m1,m2⟩ := map_at (show (n.name_align.val.map (·.val))[(ni : Std.U32).val]? = some a.align by rw [named.name_align,List.getElem?_map,n2]; rfl)
    exact ⟨sec,st,h.align,ni,most,h1,h2,h3,by rw [data _ h at_]; exact h4,by rw [same.sec_align,named.sec_align,List.getElem?_map,at_]; rfl,(headers h (List.mem_of_getElem? at_)).1,
      by rw [same.sec_ni]; exact n1,by rw [same.names,named.names,List.length_map]; exact lt,by rw [same.name_align]; exact m1,by have := n3.1; simp only [traitOfH] at this; omega⟩
  · rw [counts]; exact most (fragsOf inp) _ fun o mo h at_ => Nat.le_of_eq (own o mo h at_).1
  · rw [same.bytes,named.all_bytes]; exact most (bytesOf inp) _ fun o mo h at_ => (own o mo h at_).2

#print axioms sum_distinct
#print axioms tally_range
#print axioms fit_of_named
end bald_layout_bin_merge_names
