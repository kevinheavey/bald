import SectionSteps
import SectionMeans

/-! **A whole section is right** in the sense of the claim about whole links, if each turn of Bald's loop over its relocations is (`Steps`), and the turns share no bytes. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {stop : Std.Usize} {old : List Std.U8}

/-- Records follow each other, except that one behind a pair is skipped. -/
theorem All.records {l' l : L} {i : Std.Usize} {count m : Nat} {es : List Effect} (all : All M D I look S relas stop old l' count i m l es) :
    m ≤ count ∧ (∀ e ∈ es, m ≤ e.record ∧ e.record < count) ∧ ∀ n, m ≤ n → n < count → (∃ e ∈ es, e.record = n) ∨ ∃ e ∈ es, e.pair = true ∧ e.record+1 = n := by
  induction all with
  | done h => exact ⟨Nat.le_refl _,by simp,fun n a b => by omega⟩
  | skip _ _ _ _ _ ih => exact ih
  | @step i j l l1 e es h one rest ih =>
    obtain ⟨le,inside,each⟩ := ih
    refine ⟨by omega,List.forall_mem_cons.mpr ⟨by omega,fun x mem => by have := inside x mem; omega⟩,fun n low high => ?_⟩
    by_cases far : e.record+1+e.pair.toNat ≤ n
    · rcases each n far high with ⟨x,mem,is⟩ | ⟨x,mem,is⟩
      · exact .inl ⟨x,by simp [mem],is⟩
      · exact .inr ⟨x,by simp [mem],is⟩
    · by_cases same : n = e.record
      · exact .inl ⟨e,by simp,by omega⟩
      · refine .inr ⟨e,by simp,?_,?_⟩ <;> cases h : e.pair <;> simp only [h,Bool.toNat_true,Bool.toNat_false] at far <;> first | rfl | omega

/-- No two turns are for the same record. -/
theorem All.unique {l' l : L} {i : Std.Usize} {count m : Nat} {es : List Effect} (all : All M D I look S relas stop old l' count i m l es) : ∀ e ∈ es, ∀ x ∈ es, e.record = x.record → e = x := by
  induction all with
  | done h => simp
  | skip _ _ _ _ _ ih => exact ih
  | @step i j l l1 e es h one rest ih =>
    have late : ∀ x ∈ es, e.record ≠ x.record := fun x mem => by have := (rest.records.2.1 x mem).1; omega
    intro a ma b mb same
    rcases List.mem_cons.mp ma with rfl | ma' <;> rcases List.mem_cons.mp mb with rfl | mb'
    · rfl
    · exact absurd same (late b mb')
    · exact absurd same.symm (late a ma')
    · exact ih a ma' b mb' same

/-- Whether the record after `n` belongs to it. -/
def joins (es : List Effect) (n : Nat) : Bool := es.any fun e => e.pair && e.record == n

theorem All.taken {l' l : L} {i : Std.Usize} {count m : Nat} {es : List Effect} (all : All M D I look S relas stop old l' count i m l es) :
    ∀ e ∈ es, SectionMeans.taken (joins es) e.record = false ∧ joins es e.record = e.pair := by
  induction all with
  | done h => simp
  | skip _ _ _ _ _ ih => exact ih
  | @step i j l l1 e es h one rest ih =>
    have inside := rest.records.2.1
    have late : ∀ x ∈ es, e.record+1+e.pair.toNat ≤ x.record := fun x mem => (inside x mem).1
    have none_ : ∀ n ≤ e.record, joins es n = false := fun n le => by
      unfold joins
      refine List.any_eq_false.mpr fun x mem => ?_
      have := late x mem
      have : ¬x.record = n := by omega
      simp [this]
    have cons_ : ∀ n, joins (e :: es) n = (e.pair && e.record == n || joins es n) := fun n => by simp [joins]
    refine List.forall_mem_cons.mpr ⟨⟨?_,?_⟩,fun x mem => ?_⟩
    · cases c : e.record with
      | zero => rfl
      | succ n =>
        change joins (e :: es) n = false
        rw [cons_,none_ n (by omega)]
        have : ¬e.record = n := by omega
        simp [this]
    · rw [cons_,none_ _ (Nat.le_refl _)]; simp
    · obtain ⟨a,b⟩ := ih x mem
      have far := late x mem
      refine ⟨?_,?_⟩
      · cases c : x.record with
        | zero => rfl
        | succ n =>
          change joins (e :: es) n = false
          rw [c] at a
          change joins es n = false at a
          rw [cons_,a,Bool.or_false]
          cases p : e.pair
          · rfl
          · rw [p] at far
            have : ¬e.record = n := by simp only [Bool.toNat_true] at far; omega
            simp [this]
      · rw [cons_,b]
        have : ¬e.record = x.record := by omega
        simp [this]

/-- What is left for one record: the claim accepts it, with a change in its part of the section, and the rest of that part is as before. The change goes from the field, or some bytes
before it, to the end of the part. Only the marker of a call through a descriptor can have none. -/
def Right (c : Case) (base file : Nat) (d : Contribution) (start : Option Nat) (keeps : Key → Bool) (old l : List Std.U8) (e : Effect) : Prop :=
  ∃ change : Case.Change, e.part.1 ≤ change.1 ∧ change.1 ≤ d.relocs[e.record]!.offset ∧ change.1+change.2 ≤ e.part.1+e.part.2 ∧ (d.relocs[e.record]!.code ≠ 35 → change.1+change.2 = e.part.1+e.part.2) ∧ (∀ q, e.part.1 ≤ q → q < e.part.1+e.part.2 → Outside change q → l[q]? = old[q]?) ∧
    SectionMeans.Good c base file d start keeps d.relocs[e.record]! d.relocs[e.record+1]? e.pair change

/-- **Bald's loop leaves a section that the claim accepts.** The file has the bytes that it leaves, the layout gives a place for them, and each record is right (`Right`), which `holds` of its
effect is for. The loader writes to fields of records in the table only. -/
theorem All.right {l' l : L} {first : Std.Usize} {es : List Effect} {count : Nat} (all : All M D I look S relas stop old l' count first 0 l es) (apart : es.Pairwise fun a b => Apart a.part b.part)
    (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    ∃ u : Slice Std.U8, bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok false, l', u) ∧ u.val.length = old.length ∧ (∀ e ∈ es, e.holds u.val) ∧ (∀ q, (∀ e ∈ es, Outside e.part q) → u.val[q]? = old[q]?) ∧
      ∀ (c : Case) (i base p : Nat) (start : Option Nat) (keeps : Key → Bool), (c.data i).relocs.size = count → (c.data i).size = old.length →
        (∀ q (h : q < old.length), Relr.Elf.bytes (c.data i).data q = old[q].val) → SectionMeans.Placed c (c.data i) base p →
        (∀ q (h : q < u.val.length), Relr.Elf.bytes c.bytes (p+q) = u.val[q].val) →
        (∀ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true →
          ∃ t, c.access base c.program.atoms[i]!.file (c.data i) (c.data i).relocs[n]! (c.data i).relocs[n+1]? none = some t ∧ t.start = start) →
        ((∀ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = false) → start = none) →
        (∀ e ∈ es, Right c base c.program.atoms[i]!.file (c.data i) (SectionMeans.origin c base c.program.atoms[i]!.file (c.data i) start) keeps old u.val e) →
        (∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ base ∨ base+(c.data i).size ≤ w.1 ∨
          ∃ e ∈ es, (c.data i).relocs[e.record]!.code ≠ 35 ∧ base+(c.data i).relocs[e.record]!.offset = w.1 ∧ (c.data i).relocs[e.record]!.offset+w.2 ≤ e.part.1+e.part.2) → c.holds i base = true := by
  obtain ⟨u,run,size,effects,rest⟩ := all.run apart s big copied
  refine ⟨u,run,size,effects,rest,fun c i base p start keeps count wide data placed there starts alone good loader => ?_⟩
  obtain ⟨_,inside,each⟩ := all.records
  have taken := all.taken
  -- The change of each record.
  have some_ : ∀ n, ∃ change : Case.Change, ∀ e ∈ es, e.record = n → e.part.1 ≤ change.1 ∧ change.1 ≤ (c.data i).relocs[e.record]!.offset ∧ change.1+change.2 ≤ e.part.1+e.part.2 ∧
      ((c.data i).relocs[e.record]!.code ≠ 35 → change.1+change.2 = e.part.1+e.part.2) ∧
      (∀ q, e.part.1 ≤ q → q < e.part.1+e.part.2 → Outside change q → u.val[q]? = old[q]?) ∧
      SectionMeans.Good c base c.program.atoms[i]!.file (c.data i) (SectionMeans.origin c base c.program.atoms[i]!.file (c.data i) start) keeps (c.data i).relocs[e.record]! (c.data i).relocs[e.record+1]? e.pair change := by
    intro n
    by_cases h : ∃ e ∈ es, e.record = n
    · obtain ⟨e,mem,is⟩ := h
      obtain ⟨change,all_⟩ := good e mem
      exact ⟨change,fun x mem' is' => by rw [← all.unique e mem x mem' (is.trans is'.symm)]; exact all_⟩
    · exact ⟨(0,0),fun e mem is => absurd ⟨e,mem,is⟩ h⟩
  choose what fits using some_
  refine SectionMeans.holds (keeps := keeps) (joins := joins es) (what := what) placed starts alone ?_ ?_ ?_ ?_
  · intro n lt free
    rcases each n (by omega) (by omega) with ⟨e,mem,is⟩ | ⟨e,mem,pair,is⟩
    · subst is
      rw [(taken e mem).2]
      exact (fits _ e mem rfl).2.2.2.2.2
    · rw [← is] at free
      change joins es e.record = false at free
      rw [(taken e mem).2,pair] at free; cases free
  · intro n is
    by_contra no
    obtain ⟨e,mem,pair⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false no)
    simp only [Bool.and_eq_true,beq_iff_eq] at pair
    rw [← pair.2,(taken e mem).1] at is; cases is
  · intro q lt
    by_cases covered : ∃ e ∈ es, ¬Outside e.part q
    · obtain ⟨e,mem,in_⟩ := covered
      obtain ⟨low,-,high,-,same,-⟩ := fits _ e mem rfl
      by_cases out : Outside (what e.record) q
      · refine .inr ?_
        have := same q (by unfold Outside at in_; omega) (by unfold Outside at in_; omega) out
        rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at this
        rw [there q (by omega),data q (by omega),Option.some.inj this]
      · have mem' : what e.record ∈ SectionMeans.list (joins es) what 0 (c.data i).relocs.size := by
          refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨Nat.zero_le _,?_⟩,by simp [(taken e mem).1]⟩)
          have := (inside e mem).2
          omega
        unfold Outside at out
        exact .inl ⟨what e.record,mem',by omega,by omega⟩
    · refine .inr ?_
      have := rest q fun e mem => by by_contra no; exact covered ⟨e,mem,no⟩
      rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at this
      rw [there q (by omega),data q (by omega),Option.some.inj this]
  · intro w mem
    rcases loader w mem with h | h | ⟨e,own,other,at_,le⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨-,low,-,high,-⟩ := fits _ e own rfl
      have high := high other
      have := (inside e own).2
      exact .inr (.inr ⟨e.record,by omega,at_,e.record,by omega,(taken e own).1,low,by omega⟩)

#print axioms All.right
end Steps
