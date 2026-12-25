import GcRoots
import ClassStage

/-! Stage 82: the sections that the scan lists as pinned are those that `is_pinned` accepts. -/
namespace BaldStage
open Aeneas Aeneas.Std Result

/-- A header in the other translation. -/
def twinHeader (h : bald_gc_closure.bald_elf_abi.Shdr) : bald_section_class.bald_elf_abi.Shdr :=
  ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩

private theorem retain : bald_section_class.SHF_GNU_RETAIN = bald_gc_closure.bald_section_class.SHF_GNU_RETAIN := by
  unfold bald_section_class.SHF_GNU_RETAIN bald_gc_closure.bald_section_class.SHF_GNU_RETAIN bald_section_class.bald_elf_types.SHF_GNU_RETAIN
    bald_gc_closure.bald_elf_types.SHF_GNU_RETAIN; rfl
private theorem group : bald_section_class.bald_elf_types.SHF_GROUP = bald_gc_closure.bald_elf_types.SHF_GROUP := by
  unfold bald_section_class.bald_elf_types.SHF_GROUP bald_gc_closure.bald_elf_types.SHF_GROUP; rfl
private theorem order : bald_section_class.bald_elf_types.SHF_LINK_ORDER = bald_gc_closure.bald_elf_types.SHF_LINK_ORDER := by
  unfold bald_section_class.bald_elf_types.SHF_LINK_ORDER bald_gc_closure.bald_elf_types.SHF_LINK_ORDER; rfl
private theorem dotted (a b : Slice Std.U8) : bald_section_class.dotted a b = bald_gc_closure.bald_section_class.dotted a b := by
  unfold bald_section_class.dotted bald_gc_closure.bald_section_class.dotted; rfl
private theorem named (n : Slice Std.U8) : bald_section_class.pinned_name n = bald_gc_closure.bald_section_class.pinned_name n := by
  unfold bald_section_class.pinned_name bald_gc_closure.bald_section_class.pinned_name
  simp only [dotted]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => rfl
  | some i => dsimp only; split <;> first | rfl | (split <;> first | rfl | (exfalso; simp_all))
private theorem patchable (n : Slice Std.U8) (h : bald_gc_closure.bald_elf_abi.Shdr) :
    bald_section_class.unlinked_patchable_entries n (twinHeader h) = bald_gc_closure.bald_section_class.unlinked_patchable_entries n h := by
  unfold bald_section_class.unlinked_patchable_entries bald_gc_closure.bald_section_class.unlinked_patchable_entries
  simp only [order,twinHeader]

theorem pinned_twin (n : Slice Std.U8) (h : bald_gc_closure.bald_elf_abi.Shdr) :
    bald_section_class.is_pinned n (twinHeader h) = bald_gc_closure.bald_section_class.is_pinned n h := by
  unfold bald_section_class.is_pinned bald_gc_closure.bald_section_class.is_pinned
  simp only [retain,group,named,patchable]
  rfl

open bald_gc_closure GraphEdges ScanSection FileScan ChunkTables
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
variable {τ : Type} [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ]

/-- The scan reads this section, and its name or its flags pin it. -/
def PinnedAt (obj : GcFile τ) (si : Std.Usize) : Prop :=
  GraphEdges.Readable obj si.val ∧ ∃ k : ScanRows.Facts, bald_gc_section_scan.section_facts obj si = ok (k.pinned,k.frames,k.sframe) ∧ k.pinned = true

/-- One section, if its records leave no edge. -/
private theorem section_pins {obj : GcFile τ} {si : Std.Usize} {f g : Findings} (section_ : Section obj si {f with edges := ∅} g)
    (plain : bald_section_class.features.NameFlags.binary_root obj.name_flags = ok false)
    (quiet : ∀ k : ScanRows.Facts, bald_gc_section_scan.section_facts obj si = ok (k.pinned,k.frames,k.sframe) → k.frames = true → g.edges = ∅) (n : Nat) :
    n ∈ g.pins ↔ n ∈ f.pins ∨ n = si.val ∧ PinnedAt obj si := by
  obtain ⟨c,source,alloc,root,class_,source_,_,root_,adds,other⟩ := section_
  obtain rfl : false = root := ok_injective (plain.symm.trans root_)
  have same : GraphEdges.Readable obj si.val ↔
      (source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0) := by
    refine or_congr_left ⟨?_,fun yes => ⟨c,class_,by rw [source_,yes]⟩⟩
    rintro ⟨c',class',source'⟩
    cases class_.symm.trans class'
    exact ok_injective (source_.symm.trans source')
  by_cases read : GraphEdges.Readable obj si.val
  case neg =>
    rw [other fun yes => read (same.mpr yes)]
    exact ⟨.inl,fun h => h.elim id fun h => absurd h.2.1 read⟩
  obtain ⟨k,facts,adds⟩ := adds (same.mp read)
  have pinned : PinnedAt obj si ↔ k.pinned = true := by
    refine ⟨fun ⟨_,k',facts',yes⟩ => ?_,fun yes => ⟨read,k,facts,yes⟩⟩
    have eq := ok_injective (facts.symm.trans facts')
    simp only [Prod.mk.injEq] at eq
    rw [eq.1]; exact yes
  -- Whatever the section adds, the pins are those from its facts.
  have pins : g.pins = if k.pinned ∨ (false : Bool) ∧ alloc then insert si.val f.pins else f.pins := by
    unfold Adds at adds
    split at adds
    · rw [adds]
    · split at adds
      · rename_i frame
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,pins⟩ := adds
        rw [quiet k facts frame] at edges
        rw [pins]
        refine Set.union_eq_self_of_subset_right ?_
        rintro m ⟨_,r,mr,fires_⟩
        exfalso
        obtain ⟨e,is⟩ := Option.ne_none_iff_exists'.mp fires_
        have : e ∈ (∅ : Set Nat) := by rw [edges]; exact .inr ⟨r,mr,is⟩
        exact this
      · obtain ⟨_,_,_,_,_,is⟩ := adds
        rw [is]
  rw [pins,pinned]
  by_cases yes : k.pinned = true <;> simp [yes,or_comm]

/-- The pins after the scan of a file. -/
theorem scanned_pins {obj : GcFile τ} (plain : bald_section_class.features.NameFlags.binary_root obj.name_flags = ok false) {stop at_ : Nat}
    {x y : List (Set Nat) × Findings} (h : FileScan.Scanned obj stop at_ x y)
    (quiet : ∀ (si : Std.Usize) (k : ScanRows.Facts), at_ ≤ si.val → si.val < stop →
      bald_gc_section_scan.section_facts obj si = ok (k.pinned,k.frames,k.sframe) → k.frames = true →
        (y.1 ++ [y.2.edges])[x.1.length + (si.val - at_) + 1]? = some ∅) (n : Nat) :
    n ∈ y.2.pins ↔ n ∈ x.2.pins ∨ ∃ si : Std.Usize, si.val = n ∧ at_ ≤ si.val ∧ si.val < stop ∧ PinnedAt obj si := by
  induction h with
  | done past => exact ⟨.inl,fun h => h.elim id fun ⟨si,_,low,high,_⟩ => by omega⟩
  | @step si r f g fin lt section_ rest ih =>
    have here := (scanned_rows rest).2.1
    simp only [List.length_append,List.length_singleton] at here ih
    dsimp only at quiet ⊢
    rw [ih fun sj k low high facts frame => by
      rw [show r.length + 1 + (sj.val - (si.val+1)) + 1 = r.length + (sj.val - si.val) + 1 by omega]
      exact quiet sj k (by omega) high facts frame]
    rw [section_pins section_ plain fun k facts frame => by
      have := quiet si k (Nat.le_refl _) lt facts frame
      rw [Nat.sub_self,Nat.add_zero,here] at this
      exact Option.some.inj this]
    constructor
    · rintro ((old | ⟨rfl,pin⟩) | ⟨sj,is,low,high,pin⟩)
      · exact .inl old
      · exact .inr ⟨si,rfl,Nat.le_refl _,lt,pin⟩
      · exact .inr ⟨sj,is,by omega,high,pin⟩
    · rintro (old | ⟨sj,is,low,high,pin⟩)
      · exact .inl (.inl old)
      · rcases Nat.eq_or_lt_of_le low with eq | more
        · obtain rfl : si = sj := UScalar.eq_of_val_eq eq
          exact .inl (.inr ⟨is.symm,pin⟩)
        · exact .inr ⟨sj,is,more,high,pin⟩

variable {obj : GcFile τ} {old : ByteArray} {f : FileInfo}

/-- For an object that the reference accepts, `is_pinned` decides, on the header and the name that the bytes give. -/
theorem Classed.pinned (c : Classed obj old f) {si : Std.Usize} {s : Objects.Section} (at_ : f.sections[si.val]? = some s) (on : Edited.scanned s = true) :
    ∃ h n, Tests n (twinHeader h) s (n.val.map UScalar.val) ∧ Edited.called old f s = some (n.val.map UScalar.val) ∧
      obj.sections.val[si.val]? = some h ∧ (PinnedAt obj si ↔ _root_.bald_section_class.is_pinned n (twinHeader h) = ok true) := by
  obtain ⟨h,n,k,row,flags,kind,named,class_,noted⟩ := c.rows si.val s at_
  refine ⟨h,n,⟨rfl,kind,flags⟩,named,row,?_⟩
  have read := (c.readable si.val s at_).mpr on
  have which := ((c.readable si.val s at_).trans (scanned_is flags kind)).mp read
  obtain ⟨p,pin,facts⟩ := (ClassFacts.noted_exact noted).2 which
  have ran {x} (is : bald_section_class.SectionClass.gc_name k = ok (some x)) : bald_gc_section_scan.section_facts obj si = ok x := by
    unfold bald_gc_section_scan.section_facts
    rw [show Slice.index_usize obj.sec_class si = ok k by unfold Slice.index_usize; rw [show obj.sec_class[si]? = some k from class_]]
    simp only [bind_ok]
    rw [is]
    simp only [bind_ok]
  rw [pinned_twin,pin]
  have facts_ {a b d : Bool} (is : bald_gc_section_scan.section_facts obj si = ok (a,b,d)) : PinnedAt obj si ↔ a = true := by
    refine ⟨fun ⟨_,k',facts',yes⟩ => ?_,fun yes => ⟨read,⟨a,b,d⟩,is,yes⟩⟩
    have eq := ok_injective (is.symm.trans facts')
    simp only [Prod.mk.injEq] at eq
    rw [eq.1]; exact yes
  by_cases low : ¬ClassFacts.flagged h 2 ∧ ClassFacts.rooted h
  · rw [ite_eq_left low] at facts
    rw [facts_ (ran facts)]
    have := ClassFacts.rooted_pinned n h low.2
    rw [pin] at this
    rw [ok_injective this]
    simp
  · rw [ite_eq_right low] at facts
    rw [facts_ (ran facts)]
    exact ⟨fun h => by rw [h],fun h => ok_injective h⟩

#print axioms scanned_pins
#print axioms Classed.pinned
end BaldStage
