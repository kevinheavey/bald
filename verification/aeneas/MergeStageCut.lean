import MergeStage
import BaldStageBytes

/-! From the scan of a section of Bald's file to the reference's part. Bald may only divide
sections that the reference would divide, too. -/
namespace BaldStage
set_option linter.unusedSimpArgs false
open LinkObjects LinkPlan LinkReference LinkResolve
open Relr.Elf Relr.Elf.Objects
open bald_layout_bin_merge_dedup (startOf)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_layout_bin_merge_dedup.Foreign τ]

/-- What `is_mergeable` says of a section that it accepts (`mergeable_exact` in MergeEligible), as far as the stage needs it. -/
structure Accepted (flags unit : Nat) (data : List Nat) : Prop where
  merge : flags &&& 16 ≠ 0
  plain : flags &&& 0x481 = 0
  some_ : 0 < unit
  size : 0 < data.length ∧ data.length % unit = 0
  ends : flags &&& 32 ≠ 0 → ∀ b ∈ data.drop (data.length - unit), b = 0

theorem only_alloc {x : Nat} (plain : x &&& 0x481 = 0) (loaded : x &&& 2 ≠ 0) : x &&& 3 = 2 ∧ x &&& 0x480 = 0 := by
  have part (y : Nat) (within : 0x481 &&& y = y) : x &&& y = 0 := by
    rw [← within,← Nat.and_assoc,plain,Nat.zero_and]
  have two : x &&& 2 = 2 := by
    have := Nat.and_two_pow x 1
    cases h : x.testBit 1 <;> simp [h] at this <;> omega
  refine ⟨?_,part _ (by decide)⟩
  rw [show 3 = 1 ||| 2 from rfl,Nat.and_or_distrib_left,part 1 (by decide),two]
  rfl

/-- The reference may divide the part of an accepted section. -/
theorem eligible_of_accepted {p : Part} {data : List Nat} (accepted : Accepted p.flags p.stride data)
    (bytes : p.block.sites.map Site.addend = data.map fun b : Nat => (b : Int)) (size : data.length = p.size) (loaded : p.flags &&& 2 ≠ 0)
    (full : p.zeroFill = false) (frame : p.block.unwind = false) (bare : ∀ a ∈ p.block.sites, a.kind = .literal ∧ a.key = none) :
    Sharing.eligible p = true := by
  obtain ⟨alloc,rest⟩ := only_alloc accepted.plain loaded
  have some_ := accepted.size
  rw [size] at some_
  have zeros : p.flags &&& 32 = 0 ∨ Sharing.terminated p = true := by
    by_cases strings : p.flags &&& 32 = 0
    · exact .inl strings
    right
    unfold Sharing.terminated
    refine List.all_eq_true.mpr fun a ma => ?_
    have : a.addend ∈ (p.block.sites.map Site.addend).drop (p.size - p.stride) := by
      rw [← List.map_drop]; exact List.mem_map_of_mem ma
    rw [bytes,← List.map_drop,← size] at this
    obtain ⟨b,mb,eq⟩ := List.mem_map.mp this
    rw [accepted.ends strings b mb] at eq
    simp [← eq]
  unfold Sharing.eligible
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,Option.isNone_iff_eq_none]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨accepted.merge,alloc⟩,full⟩,frame⟩,accepted.some_⟩,some_.1⟩,some_.2⟩,bare⟩,rest⟩,zeros⟩

/-- The field `cut` of `Computed` for one section. Its scan gave the fragments `st`, and its table has a row for each. -/
theorem cut_of_scan {idx : Nat} {place symbol : Nat → Nat} {p : Part} {data got : Aeneas.Std.Slice Aeneas.Std.U8} {new : ByteArray}
    {h : bald_output_apply_types.bald_elf_abi.Shdr} {f g : FileInfo} {s : Relr.Elf.Objects.Section} {wrap : List ByteArray}
    (moved : Edited.Moved wrap (bytesOf data) new f g place symbol) (read : readInfoAs 8 1 new = .ok g)
    (from_ : Sourced idx new p) (here : s ∈ f.sections.toList) (last : Edited.lasting s = true) (id : p.block.id = place s.index + LinkIndex.stride * idx)
    (same : SameSection h s) (named : Edited.unwinds (bytesOf data) f s = false) (group : s.kind ≠ 17)
    (alone : ∀ r ∈ f.sections.toList, r.relocations = true → r.info ≠ s.index)
    (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length) (ran : bald_output_apply_types.bald_input_types.stored data h = .ok got)
    (loaded : p.flags &&& 2 ≠ 0) (full : p.zeroFill = false) (frame : p.block.unwind = false)
    (accepted : Accepted h.sh_flags.val h.sh_entsize.val (got.val.map (·.val)))
    {fr : Fragments} {st : List FragStage} {hash2 : Bool}
    (cut : bald_layout_bin_merge_dedup.Cut got.val (h.sh_flags.val &&& 32 != 0) h.sh_entsize.val hash2 st got.val.length)
    (count : fr.entries.length = st.length)
    (rows : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row, fr.entries[k]? = some row ∧ row.in_off.val = startOf st k ∧ row.len.val = f.len.val) :
    CutUp (τ := τ) p fr got st hash2 := by
  have bare := moved_bare moved read from_ here last id alone
  obtain ⟨bytes,size,flags,stride⟩ := moved_bytes moved read from_ here last id same named group alone inside full (fun a ma => (bare a ma).1) ran
  rw [flags,stride] at cut accepted
  refine ⟨eligible_of_accepted accepted ?_ (by simpa using size) loaded full frame bare,bytes,size,cut,count,rows⟩
  rw [bytes,List.map_map]
  rfl

/-- Parts in the thread-local template have the flag for it. -/
theorem tls_flags {d : Demand} {t : Target} (selects : Selects d t) : ∀ p ∈ t.tls, p.flags &&& 0x400 ≠ 0 := by
  intro p mp
  cases selects with
  | ordinary => cases mp
  | runtime _ ran =>
    unfold Frames.Audit.prepare at ran
    obtain ⟨⟨j,files⟩,_,ran⟩ := bind_read ran
    dsimp only at ran
    simp only [List.partition_eq_filter_filter] at ran
    split at ran <;>
    · obtain ⟨_,_,ran⟩ := bind_read ran
      obtain ⟨_,_,ran⟩ := bind_read ran
      cases ran
      have := (List.mem_filter.mp mp).2
      simpa [isTls] using this

/-- The field `tables` of `Computed`. A row that names a table belongs to a section with the flags of an accepted one,
and the table is in the list. -/
theorem tables_of_accepted {d : Demand} {s : Sections} {m : Match} {t : Target} (selects : Selects d t)
    (accepted : ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
      s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) → p.flags &&& 0x481 = 0 ∧ n.val < s.merges.length) :
    ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
      s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) → p ∈ t.job.parts ∧ ∃ fr, HasTable s m p.block.id fr := by
  intro p mp file sec pl n here id row map
  obtain ⟨plain,listed⟩ := accepted p mp file sec pl n here id row map
  refine ⟨?_,_,file,sec,pl,n,here,id,row,map,List.getElem?_eq_getElem listed⟩
  rcases List.mem_append.mp mp with mp | mp
  · exact mp
  · refine absurd ?_ (tls_flags selects p mp)
    rw [show 0x400 = 0x481 &&& 0x400 from rfl,← Nat.and_assoc,plain,Nat.zero_and]

#print axioms tables_of_accepted
#print axioms eligible_of_accepted
#print axioms cut_of_scan
end BaldStage
