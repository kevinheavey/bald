import ImageEnds
import ImageNames
import LoadStage

/-! The edges of an ordinary GNU mode image in the terms of stage 85: `_end`, `_edata`, `etext`
and `__bss_start` serve the reference. Three translations have types of their own for the same
Rust structures. -/
open Aeneas Aeneas.Std Result
namespace EdgeStage
open LinkObjects LinkPlan LinkReference
open BaldStage (Plan Addresses Target)
abbrev Out := bald_output_apply_types.bald_layout_merge_types.OutputSection
abbrev Seen (σ : Type) [bald_layout_symbol_range.Foreign σ] := bald_layout_symbol_range.bald_layout_merge_types.OutputSection (σ := σ)

/-- The address behind the last byte. -/
def fin (o : Out) : Nat := o.addr.val + o.size.val
def zero (o : Out) : Prop := o.sh_type = 8#u32
def code (o : Out) : Prop := o.flags &&& 4#u64 ≠ 0#u64
/-- All of it is in the range. A lazy GOT has only its header there. -/
def protected_ (relro : Nat × Nat) (o : Out) : Prop := relro.1 ≤ o.addr.val ∧ o.addr.val < relro.2 ∧ fin o ≤ relro.2

/-- The sections of `after` with memory of their own, which `prepare_globals` calls the image. -/
def Image (after image : List Out) : Prop :=
  image.Sublist after ∧ ∀ o ∈ after, o.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) → 0 < o.size.val → o ∈ image

/-- The order of an ordinary image. -/
structure Usual (image : List Out) : Prop where
  alive : ∀ o ∈ image, o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧ 0 < o.size.val
  /-- No large data, which would follow `.bss`. -/
  small : ∀ o ∈ image, o.flags &&& 0x10000000#u64 = 0#u64
  zeros : ∀ (i j : Nat) o p, i < j → image[i]? = some o → image[j]? = some p → zero o → zero p
  code : ∀ (i j k : Nat) o p q, i < k → k < j → image[i]? = some o → image[j]? = some p → image[k]? = some q →
    EdgeStage.code o → EdgeStage.code p → EdgeStage.code q

/-- RELRO comes first among the writable sections, and some other data follows it, or at least the slots of a lazy GOT. -/
def Stocked (image : List Out) (relro : Nat × Nat) : Prop := ∃ (k : Nat) (o : Out), image[k]? = some o ∧ ¬zero o ∧ relro.2 < fin o

/-- No LOAD ends later than its sections (`tight`). `LoadStage.Laid` has the other direction (`carried`). -/
structure Tight (image : List Out) (a : Addresses) : Prop where
  memory : ∀ h ∈ a.loads, h.segment.memsz ≠ 0 → ∃ o ∈ image, h.segment.vaddr + h.segment.memsz ≤ fin o
  code : ∀ h ∈ a.loads, h.segment.memsz ≠ 0 → h.flags &&& 1 ≠ 0 → ∃ o ∈ image, code o ∧ h.segment.vaddr + h.segment.memsz ≤ fin o

/-- What `Tight` needs of the sections in their order in the file, before and after placement. -/
structure Closing (rules : bald_layout_builtin_step.plain.Rules) (T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits)
    (ss ss' : List LoadStage.Step.Section) : Prop where
  /-- After `.tbss`, or an empty section, come stored data with the same permissions, so it does not end a LOAD. -/
  full : ∀ (k : Nat) s', ss'[k]? = some s' → LoadStage.loaded s' → LoadStage.Lives (LoadStage.staged s') ∨
    SectionLoads.zeroTail (LoadStage.grouped s') = false ∧ ∃ t, ss'[k + 1]? = some t ∧ LoadStage.loaded t ∧ t.sh_type.val ≠ 8 ∧
      BaldStage.access t.flags.val = BaldStage.access s'.flags.val
  /-- What RELRO protects is no code, and other memory follows it. -/
  guarded : ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → (rules.relro && (T s).relro) = true →
    ¬code (LoadStage.staged s') ∧ ∃ (j : Nat) (t : LoadStage.Step.Section), k < j ∧ ss'[j]? = some t ∧ LoadStage.Lives (LoadStage.staged t)

private theorem fold_ge (f : Program → Nat) (keep : Program → Bool) : ∀ (l : List Program) (n : Nat),
    n ≤ l.foldl (fun n p => if keep p then max n (f p) else n) n ∧
      ∀ p ∈ l, keep p = true → f p ≤ l.foldl (fun n p => if keep p then max n (f p) else n) n := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons x l ih =>
    intro n
    simp only [List.foldl_cons]
    obtain ⟨a,b⟩ := ih (if keep x then max n (f x) else n)
    refine ⟨le_trans (by split <;> omega) a,fun p mem k => ?_⟩
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [k] at a ⊢; simp only [ite_true] at a ⊢; omega
    · exact b p mem k

private theorem fold_le (f : Program → Nat) (keep : Program → Bool) (m : Nat) : ∀ (l : List Program) (n : Nat), n ≤ m →
    (∀ p ∈ l, keep p = true → f p ≤ m) → l.foldl (fun n p => if keep p then max n (f p) else n) n ≤ m := by
  intro l
  induction l with
  | nil => intro n h _; exact h
  | cons x l ih =>
    intro n h all
    simp only [List.foldl_cons]
    refine ih _ ?_ fun p mem => all p (List.mem_cons_of_mem _ mem)
    split
    · rename_i k; have := all x List.mem_cons_self k; omega
    · exact h

/-- A maximum over LOADs is `m` if one of them reaches it and none exceeds it. -/
private theorem top {ps : List Program} {keep : Program → Bool} {m : Nat} {h : Program} (mem : h ∈ ps) (live : keep h = true)
    (ge : m ≤ h.segment.vaddr + h.segment.memsz) (le : ∀ p ∈ ps, keep p = true → p.segment.vaddr + p.segment.memsz ≤ m) :
    ps.foldl (fun n p => if keep p then max n (p.segment.vaddr + p.segment.memsz) else n) 0 = m :=
  Nat.le_antisymm (fold_le (fun p => p.segment.vaddr + p.segment.memsz) keep m ps 0 (Nat.zero_le _) le)
    (le_trans ge ((fold_ge (fun p => p.segment.vaddr + p.segment.memsz) keep ps 0).2 h mem live))

private theorem access_code (f : Std.U64) : BaldStage.access f.val &&& 1 ≠ 0 ↔ f &&& 4#u64 ≠ 0#u64 := by
  have bit : (f &&& 4#u64 = 0#u64) ↔ f.val &&& 4 = 0 := by
    constructor
    · intro h; have := congrArg UScalar.val h; simpa using this
    · intro h; apply UScalar.eq_of_val_eq; simpa using h
  have two : f.val &&& 4 = 0 ∨ f.val &&& 4 = 4 := by
    have : (f.val &&& 4) = if f.val.testBit 2 then 4 else 0 := by
      have := Nat.and_two_pow f.val 2
      simpa [Bool.toNat] using this ▸ (by cases f.val.testBit 2 <;> simp)
    rw [this]; split <;> simp
  unfold BaldStage.access
  rw [ne_eq,ne_eq,bit]
  have low (n : Nat) : (4 + n + (if f.val &&& 1 == 1 then 2 else 0)) &&& 1 = (4 + n) &&& 1 := by
    split <;> simp only [Nat.and_one_is_mod] <;> omega
  rcases two with h|h <;> rw [h]
  · have := low 0; simp_all
  · have := low 1; simp_all

variable {image after : List Out} {relro : Nat × Nat} {a : Addresses} {start : Nat} {before : List Out}

/-- **No LOAD ends later than its sections.** -/
theorem tight {rules : bald_layout_builtin_step.plain.Rules} {T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits}
    {ss ss' : List LoadStage.Step.Section} (ends : LoadStage.Ends rules T ss ss' a) (is : Image (ss'.map LoadStage.staged) image)
    (u : Usual image) (o : Closing rules T ss ss') (some_ : image ≠ []) : Tight image a := by
  have among {t : LoadStage.Step.Section} {k : Nat} (f : ss'[k]? = some t) (l : LoadStage.Lives (LoadStage.staged t)) :
      LoadStage.staged t ∈ image := is.2 _ (List.mem_map_of_mem (List.mem_of_getElem? f)) l.1 l.2.1 l.2.2
  -- The last section of a LOAD has memory.
  have last {h : Program} (mem : h ∈ a.loads) (big : h.segment.memsz ≠ 0) :
      (h.flags = 4 ∧ ∀ o ∈ ss', LoadStage.Lives (LoadStage.staged o) → h.segment.vaddr + h.segment.memsz ≤ o.addr.val) ∨
      ∃ (k : Nat) (s s' : LoadStage.Step.Section), ss[k]? = some s ∧ ss'[k]? = some s' ∧ LoadStage.Lives (LoadStage.staged s') ∧
        BaldStage.Carries (LoadStage.staged s') h ∧
        (h.segment.vaddr + h.segment.memsz ≤ fin (LoadStage.staged s') ∨ (rules.relro && (T s).relro) = true ∧
          ∀ (j : Nat) t, k < j → ss'[j]? = some t → LoadStage.Lives (LoadStage.staged t) → h.segment.vaddr + h.segment.memsz ≤ t.addr.val) := by
    rcases ends h mem big with x|⟨k,s,s',f,f',l,later,next,own⟩
    · exact .inl x
    rcases o.full k s' f' l with live|⟨tail,t,g,l',stored,same⟩
    · obtain ⟨c,e⟩ := own live
      refine .inr ⟨k,s,s',f,f',live,c,?_⟩
      split at e
      · exact .inr ⟨by assumption,later⟩
      · exact .inl (Nat.le_of_eq e)
    · exact absurd same (next t g l' stored tail)
  refine ⟨fun h mem big => ?_,fun h mem big exec => ?_⟩
  · rcases last mem big with ⟨-,all_⟩|⟨k,s,s',f,f',live,-,low|⟨g,later⟩⟩
    · obtain ⟨o,mo⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (is.1.subset mo)
      exact ⟨_,mo,le_trans (all_ t mt (u.alive _ mo)) (Nat.le_add_right ..)⟩
    · exact ⟨_,among f' live,low⟩
    · obtain ⟨-,j,t,lt,q,l⟩ := o.guarded k s s' f f' g
      exact ⟨_,among q l,le_trans (later j t lt q l) (Nat.le_add_right ..)⟩
  · rcases last mem big with ⟨four,-⟩|⟨k,s,s',f,f',live,c,low⟩
    · rw [four] at exec; exact absurd rfl exec
    · have co : code (LoadStage.staged s') := (access_code _).mp (by rw [← c.flags]; exact exec)
      rcases low with low|⟨g,-⟩
      · exact ⟨_,among f' live,co,low⟩
      · exact absurd co (o.guarded k s s' f f' g).1

/-- The LOAD of a section of the image reaches its end. -/
private theorem home (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {o : Out}
    (mem : o ∈ image) : ∃ h ∈ a.loads, BaldStage.Carries o h ∧ fin o ≤ h.segment.vaddr + h.segment.memsz ∧ h.segment.memsz ≠ 0 := by
  obtain ⟨one,two,three⟩ := u.alive o mem
  obtain ⟨h,there,c⟩ := laid.carried o (is.1.subset mem) one two three
  have room := (laid.sound h there).room
  have low := c.start
  have reach : fin o ≤ h.segment.vaddr + h.segment.memsz := by
    unfold fin
    by_cases z : o.sh_type.val = 8
    · exact (c.zero z).2.1
    · have := (c.stored z).1; omega
  exact ⟨h,there,c,reach,by unfold fin at reach; omega⟩

private theorem kinds (h : Program) (mem : h ∈ a.loads) : h.segment.kind = 1 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  rfl

/-- Later sections of the image have higher addresses. -/
private theorem apart (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {i j : Nat} {o p : Out}
    (lt : i < j) (x : image[i]? = some o) (y : image[j]? = some p) : fin o ≤ p.addr.val := by
  have pairs := laid.apart.sublist is.1
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp y
  have p₁ := u.alive _ (List.getElem_mem hi)
  have p₂ := u.alive _ (List.getElem_mem hj)
  exact List.pairwise_iff_getElem.mp pairs i j hi hj lt p₂.1 p₁.2.1 p₂.2.1

/-- **The end of memory.** -/
theorem memory (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) (tight : Tight image a)
    {last : Out} (at_ : image.getLast? = some last) : Boundaries.value a.loads .memoryEnd = fin last := by
  have mem := List.mem_of_getLast? at_
  have most (o) (h : o ∈ image) : fin o ≤ fin last := by
    obtain ⟨i,x⟩ := List.mem_iff_getElem?.mp h
    rw [List.getLast?_eq_getElem?] at at_
    have lt := (List.getElem?_eq_some_iff.mp x).1
    rcases Nat.lt_or_ge i (image.length - 1) with l|g
    · have := apart laid is u l x at_
      unfold fin at *; omega
    · obtain rfl : i = image.length - 1 := by omega
      rw [x] at at_; cases at_; exact le_rfl
  obtain ⟨h,there,_,reach,live⟩ := home laid is u mem
  unfold Boundaries.value
  simp only [List.foldl_filter]
  refine top (keep := fun p => p.segment.kind == 1 && p.segment.memsz != 0) there (by simp [kinds h there,live]) reach fun p mp k => ?_
  simp only [Bool.and_eq_true,bne_iff_ne] at k
  obtain ⟨o,mo,le⟩ := tight.memory p mp k.2
  exact le_trans le (most o mo)

/-- The section at `k` ends the first run of code (`ImageEnds.code_exact`). -/
def LastCode (image : List Out) (k : Nat) : Prop :=
  (∃ o, image[k]? = some o ∧ code o) ∧ ∀ o, image[k + 1]? = some o → ¬code o

/-- **The end of the code.** -/
theorem text (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) (tight : Tight image a)
    {k : Nat} (ends : LastCode image k) {last : Out} (at_ : image[k]? = some last) :
    Boundaries.value a.loads .textEnd = fin last := by
  obtain ⟨⟨o,x,c⟩,next⟩ := ends
  cases at_.symm.trans x
  have most (p) (h : p ∈ image) (cp : code p) : fin p ≤ fin last := by
    obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp h
    rcases Nat.lt_trichotomy i k with l|rfl|g
    · have := apart laid is u l y at_
      unfold fin at *; omega
    · rw [y] at at_; cases at_; exact le_rfl
    · exfalso
      have lt := (List.getElem?_eq_some_iff.mp y).1
      have z : image[k + 1]? = some image[k + 1] := List.getElem?_eq_getElem (by omega)
      refine next _ z ?_
      rcases Nat.lt_or_eq_of_le (show k + 1 ≤ i from g) with l|e
      · exact u.code k i (k + 1) _ _ _ (by omega) l at_ y z c cp
      · subst e; rw [z] at y; cases y; exact cp
  obtain ⟨h,there,cr,reach,live⟩ := home laid is u (List.mem_of_getElem? at_)
  have flag : h.flags &&& 1 ≠ 0 := by rw [cr.flags]; exact (access_code _).mpr c
  have form : Boundaries.value a.loads .textEnd = a.loads.foldl (fun n p =>
      if (p.segment.kind == 1 && p.segment.memsz != 0) && !(p.flags &&& 1 == 0) then max n (p.segment.vaddr + p.segment.memsz) else n) 0 := by
    unfold Boundaries.value
    simp only [List.foldl_filter]
    congr 1
    funext n p
    cases p.segment.kind == 1 && p.segment.memsz != 0 <;> cases p.flags &&& 1 == 0 <;> simp
  rw [form]
  refine top (keep := fun p => (p.segment.kind == 1 && p.segment.memsz != 0) && !(p.flags &&& 1 == 0)) there
    (by
      rw [Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨beq_iff_eq.mpr (kinds h there),bne_iff_ne.mpr live⟩,by simpa using flag⟩) reach fun p mp k => ?_
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',beq_eq_false_iff_ne] at k
  obtain ⟨o,mo,co,le⟩ := tight.code p mp k.1.2 k.2
  exact le_trans le (most o mo co)

/-- Each part with ordinary writable data lies in its output section. Stage 83 (`Arranged.fits`) says so. -/
def Sits (j : Job) (l : Layout) (after : List Out) : Prop :=
  ∀ p ∈ j.parts, partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false →
    ∃ o ∈ after, o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧ (zero o ↔ p.zeroFill = true) ∧
      o.addr.val ≤ (atId l p.block.id).address ∧ (atId l p.block.id).address + p.size ≤ fin o

/-- The last initialized section that is not RELRO (`ImageEnds.data_exact`). -/
def LastData (image : List Out) (relro : Nat × Nat) (k : Nat) : Prop :=
  (∃ o, image[k]? = some o ∧ ¬zero o ∧ ¬protected_ relro o) ∧
    ∀ (n : Nat) o, k < n → image[n]? = some o → zero o ∨ protected_ relro o

/-- **The end of the data.** -/
theorem data (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) (stocked : Stocked image relro) {j : Job} {l : Layout}
    (sits : Sits j l after) {k : Nat} (ends : LastData image relro k) {last : Out} (at_ : image[k]? = some last) :
    Named.Divides j l (fin last) := by
  obtain ⟨⟨o,x,nz,np⟩,later⟩ := ends
  cases at_.symm.trans x
  obtain ⟨n,d,y,dz,past⟩ := stocked
  -- The last section ends behind RELRO.
  have behind : relro.2 < fin last := by
    rcases Nat.lt_trichotomy n k with l|rfl|g
    · have := apart laid is u l y at_
      unfold fin at *; omega
    · rw [y] at at_; cases at_; exact past
    · rcases later n d g y with z|z
      · exact absurd z dz
      · unfold protected_ at z; omega
  intro p mp plain
  obtain ⟨o,mo,one,two,kind,low,high⟩ := sits p mp plain
  have size : 0 < o.size.val := by have := plain.2.1; unfold fin at high; omega
  obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp (is.2 o mo one two size)
  split
  · rename_i zf
    rcases Nat.lt_trichotomy i k with l|rfl|g
    · exact absurd (u.zeros i k _ _ l z at_ (kind.mpr zf)) nz
    · rw [z] at at_; cases at_; exact absurd (kind.mpr zf) nz
    · exact le_trans (apart laid is u g at_ z) low
  · rename_i zf
    rcases Nat.lt_trichotomy i k with l|rfl|g
    · have := apart laid is u l z at_
      unfold fin at *; omega
    · rw [z] at at_; cases at_; exact high
    · exfalso
      rcases later i o g z with h|h
      · exact zf (kind.mp h)
      · have := apart laid is u g at_ z
        unfold protected_ at h; unfold fin at *; omega

/-- **The start of the zero-filled data.** Every section before it has contents. -/
theorem bss (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {j : Job} {l : Layout}
    (sits : Sits j l after) {k : Nat} {first : Out} (at_ : image[k]? = some first) (z : zero first)
    (least : ∀ (n : Nat) o, n < k → image[n]? = some o → ¬zero o) : Named.Divides j l first.addr.val := by
  intro p mp plain
  obtain ⟨o,mo,one,two,kind,low,high⟩ := sits p mp plain
  have size : 0 < o.size.val := by have := plain.2.1; unfold fin at high; omega
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp (is.2 o mo one two size)
  split
  · rename_i zf
    rcases Nat.lt_trichotomy i k with l|rfl|g
    · exact absurd (kind.mpr zf) (least i o l y)
    · rw [y] at at_; cases at_; exact low
    · have := apart laid is u g at_ y
      unfold fin at this; omega
  · rename_i zf
    rcases Nat.lt_trichotomy i k with l|rfl|g
    · exact le_trans high (apart laid is u l y at_)
    · rw [y] at at_; cases at_; exact absurd (kind.mp z) zf
    · exact absurd (kind.mp (u.zeros k i _ _ g at_ y z)) zf

/-- A part with ordinary writable data. -/
def Plain (p : Part) : Prop := partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false

/-- How `prepare_globals` takes the end of the data and the start of the zero-filled data, without a script. -/
inductive Split (e : bald_layout_linker_names.ImageEdges) (image : List Out) (relro : Nat × Nat) (j : Job) : Prop
  /-- The zero-filled data starts at `.bss`. Without one, or with an empty one, its start lies between the data and the
  zero-filled sections with other names, and the image can end a bit behind the data. -/
  | data {k o} : Stocked image relro → LastData image relro k → image[k]? = some o → e.file_backed_end.val = fin o →
      ((∃ (k : Nat) (o : Out), image[k]? = some o ∧ zero o ∧
        (∀ (n : Nat) p, n < k → image[n]? = some p → ¬zero p) ∧ e.bss_start = o.addr) ∨
        (∀ p ∈ image, zero p → e.bss_start.val ≤ p.addr.val) ∧ fin o ≤ e.bss_start.val ∧ e.bss_start.val ≤ up (fin o)) →
      (∃ o m, image.getLast? = some o ∧ fin o ≤ m ∧ m ≤ up (fin o) ∧ e.end.val = (m + 7) / 8 * 8) → Split e image relro j
  /-- Only zero-filled data. The end of the data lies somewhere before it. -/
  | zeros {k o} : (∀ p ∈ j.parts, Plain p → p.zeroFill = true) → image[k]? = some o → zero o →
      (∀ (n : Nat) p, n < k → image[n]? = some p → ¬zero p) → e.bss_start = o.addr → e.file_backed_end.val ≤ o.addr.val →
      (∃ o, image.getLast? = some o ∧ e.end.val = (fin o + 7) / 8 * 8) → Split e image relro j
  /-- No data. `EmptyData.empty_exact` gives the place of the empty segment. -/
  | none {o} : (∀ p ∈ j.parts, ¬Plain p) → image.getLast? = some o → e.bss_start = e.file_backed_end →
      fin o ≤ e.file_backed_end.val → e.file_backed_end.val ≤ up (fin o) + 4096 →
      e.end.val = (e.file_backed_end.val + 7) / 8 * 8 → Split e image relro j

/-- **The names of the image serve the reference.** `ImageNames.serves` takes this for `_end`, `_edata`, `etext` and
`__bss_start`. `code_taken` and `data_taken` find the sections and `ImageEnds.end_exact` rounds the end. -/
theorem edges (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) (tight : Tight image a)
    {j : Job} {l : Layout} (sits : Sits j l after) {e : bald_layout_linker_names.ImageEdges}
    (ends : ∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) (split_ : Split e image relro j)
    (header : (EmptyArrays.headerLoad a.loads).isSome → e.base.val = Boundaries.value a.loads .header ∧
      ∃ h, e.header = some h ∧ h.val = Boundaries.value a.loads .header) : ImageNames.Edges e j l a.loads := by
  obtain ⟨k,c,ends,x,eq⟩ := ends
  have code := eq.trans (text laid is u tight ends x).symm
  have below {last : Out} (at_ : image.getLast? = some last) {n : Nat} {o : Out} (x : image[n]? = some o) : fin o ≤ fin last := by
    rw [List.getLast?_eq_getElem?] at at_
    have lt := (List.getElem?_eq_some_iff.mp x).1
    rcases Nat.lt_or_ge n (image.length - 1) with l|g
    · have := apart laid is u l x at_
      unfold fin at *; omega
    · obtain rfl : n = image.length - 1 := by omega
      rw [x] at at_; cases at_; exact le_rfl
  have page {last : Out} (at_ : image.getLast? = some last) (n : Nat) (h : n ≤ fin last) :
      n ≤ up (Boundaries.value a.loads .memoryEnd) + Named.spare j := by
    rw [memory laid is u tight at_]; exact le_trans (le_trans h (up_spec _).1) (Nat.le_add_right ..)
  have final {last : Out} (at_ : image.getLast? = some last) (round : e.end.val = (fin last + 7) / 8 * 8) :
      Boundaries.value a.loads .memoryEnd ≤ e.end.val ∧ e.end.val ≤ up (Boundaries.value a.loads .memoryEnd) + Named.spare j := by
    rw [memory laid is u tight at_,round]
    unfold up
    omega
  cases split_ with
  | @data k' d stocked ends' y eq' bss_ rounded =>
    obtain ⟨last,m,at_,lo,hi,round⟩ := rounded
    have whole := data laid is u stocked sits ends' y
    have most := below at_ y
    refine ⟨code,⟨eq' ▸ whole,page at_ _ (eq' ▸ most)⟩,?_,?_,header⟩
    · rcases bss_ with ⟨n,b,z,nobits,least,eq₂⟩|⟨none_,low,high⟩
      · rw [eq₂]
        exact ⟨bss laid is u sits z nobits least,page at_ _ (le_trans (Nat.le_add_right ..) (below at_ z))⟩
      · refine ⟨fun p mp plain => ?_,?_⟩
        · obtain ⟨o,mo,one,two,kind,floor,top_⟩ := sits p mp plain
          have size : 0 < o.size.val := by have := plain.2.1; unfold fin at top_; omega
          have := whole p mp plain
          split
          · rename_i z
            exact le_trans (none_ o (is.2 o mo one two size) (kind.mpr z)) floor
          · rename_i z
            rw [ite_eq_right z] at this
            exact le_trans this low
        · rw [memory laid is u tight at_]
          refine le_trans (le_trans high ?_) (Nat.le_add_right ..)
          unfold up
          omega
    · rw [memory laid is u tight at_,round]
      unfold up at hi ⊢
      omega
  | @zeros k' b all_ y nobits least eq₂ low rounded =>
    obtain ⟨last,at_,round⟩ := rounded
    have whole := bss laid is u sits y nobits least
    have under : b.addr.val ≤ fin last := le_trans (Nat.le_add_right ..) (below at_ y)
    refine ⟨code,⟨fun p mp plain => ?_,page at_ _ (le_trans low under)⟩,by rw [eq₂]; exact ⟨whole,page at_ _ under⟩,final at_ round,header⟩
    have := whole p mp plain
    rw [ite_eq_left (all_ p mp plain)] at this ⊢
    exact le_trans low this
  | @none last none_ at_ same low high round =>
    have empty_ (n : Nat) : Named.Divides j l n := fun p mp plain => absurd plain (none_ p mp)
    have room : Named.spare j = 4096 := by
      unfold Named.spare
      refine ite_eq_right fun some_ => ?_
      obtain ⟨p,mp,is⟩ := List.any_eq_true.mp some_
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true'] at is
      exact none_ p mp ⟨is.1.1,is.1.2,is.2⟩
    rw [← memory laid is u tight at_] at low high
    refine ⟨code,⟨empty_ _,by rw [room]; exact high⟩,by rw [same,room]; exact ⟨empty_ _,high⟩,?_,header⟩
    rw [room,round]
    unfold up at high ⊢
    omega

/-! ## From the Rust functions -/
variable {σ : Type} [bald_layout_symbol_range.Foreign σ]

/-- One section in two translations. -/
structure Alike (x : Seen σ) (o : Out) : Prop where
  flags : x.flags = o.flags
  kind : x.sh_type = o.sh_type
  addr : x.addr = o.addr
  size : x.size = o.size

private theorem across {xs : List (Seen σ)} (same : List.Forall₂ Alike xs image) :
    (∀ (n : Nat) x, xs[n]? = some x → ∃ o, image[n]? = some o ∧ Alike x o) ∧
      ∀ (n : Nat) o, image[n]? = some o → ∃ x, xs[n]? = some x ∧ Alike x o := by
  have pair {n : Nat} (h : n < xs.length) (h' : n < image.length) : Alike xs[n] image[n] := List.forall₂_iff_get.mp same |>.2 n h h'
  constructor
  · intro n x at_
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have h' : n < image.length := same.length_eq ▸ h
    exact ⟨_,List.getElem?_eq_getElem h',pair h h'⟩
  · intro n o at_
    obtain ⟨h',rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have h : n < xs.length := same.length_eq ▸ h'
    exact ⟨_,List.getElem?_eq_getElem h,pair h h'⟩

/-- What `last_code` finds. An ordinary image has code. -/
theorem code_taken {l : ImageEnds.Image σ} (same : List.Forall₂ Alike l.val image) (some_ : ∃ o ∈ image, code o) :
    ∃ k o, bald_layout_symbol_range.edges.last_code l = ok (some k) ∧ LastCode image k.val ∧ image[k.val]? = some o := by
  obtain ⟨there,back⟩ := across same
  obtain ⟨r,run,none_,some₁⟩ := ImageEnds.code_exact l
  cases r with
  | none =>
    obtain ⟨o,mem,c⟩ := some_
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨x,at',a⟩ := back n o at_
    exact absurd (show ImageEnds.code x by unfold ImageEnds.code; rw [a.flags]; exact c) (none_ rfl x (List.mem_of_getElem? at'))
  | some k =>
    obtain ⟨n,le,inside,-,lt,next⟩ := some₁ k rfl
    obtain ⟨o,at_,a⟩ := there k.val _ (List.getElem?_eq_getElem lt)
    refine ⟨k,o,run,⟨⟨o,at_,?_⟩,fun p at' c => ?_⟩,at_⟩
    · have := inside k.val _ le le_rfl (List.getElem?_eq_getElem lt)
      unfold ImageEnds.code at this; rw [a.flags] at this; exact this
    · obtain ⟨x,at₂,b⟩ := back _ p at'
      exact next x at₂ (by unfold ImageEnds.code; rw [b.flags]; exact c)

/-- What `last_initialized` finds, if `counts` accepts every section, as it does without a script. -/
theorem data_taken {T : Type} (inst : core.ops.function.Fn T (Seen σ) Bool) (f : T) {l : ImageEnds.Image σ}
    (same : List.Forall₂ Alike l.val image) (bounds : Std.U64 × Std.U64) (u : Usual image)
    (stocked : Stocked image (bounds.1.val,bounds.2.val))
    (all : ∀ s ∈ l.val, inst.call f s = ok true) :
    ∃ k o, bald_layout_symbol_range.edges.last_initialized inst l (.X86_64,false) bounds f = ok (some k) ∧
      LastData image (bounds.1.val,bounds.2.val) k.val ∧ image[k.val]? = some o := by
  obtain ⟨there,back⟩ := across same
  -- The test in Rust in the words of this file.
  have test {x : Seen σ} {o : Out} (mem : o ∈ image) (a : Alike x o) : ImageEnds.initialized bounds x = true ↔
      ¬zero o ∧ ¬protected_ (bounds.1.val,bounds.2.val) o := by
    unfold ImageEnds.initialized zero protected_
    unfold fin
    rw [a.flags,a.kind,a.addr,a.size,u.small o mem]
    simp only [decide_true,Bool.and_true,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not]
    refine and_congr Iff.rfl ?_
    omega
  obtain ⟨r,run,none_,some₁⟩ := ImageEnds.data_exact inst f l bounds all
  cases r with
  | none =>
    obtain ⟨n,o,at_,nz,past⟩ := stocked
    obtain ⟨x,at',a⟩ := back n o at_
    have := none_ rfl x (List.mem_of_getElem? at')
    rw [Bool.eq_false_iff] at this
    exact absurd ((test (List.mem_of_getElem? at_) a).mpr ⟨nz,by unfold protected_; dsimp only at past ⊢; omega⟩) this
  | some k =>
    obtain ⟨⟨x,at',good⟩,later⟩ := some₁ k rfl
    obtain ⟨o,at_,a⟩ := there _ x at'
    refine ⟨k,o,run,⟨⟨o,at_,(test (List.mem_of_getElem? at_) a).mp good⟩,fun n p lt h => ?_⟩,at_⟩
    obtain ⟨y,at₂,b⟩ := back n p h
    have := mt (test (List.mem_of_getElem? h) b).mpr (Bool.eq_false_iff.mp (later n y lt at₂))
    by_contra no
    exact this (not_or.mp no)

/-! ## The ordinary route of `prepare_globals` -/

private theorem least_up {a n m : Nat} (pos : 0 < a) (dvd : a ∣ m) (le : n ≤ m) : RunPacking.up a n ≤ m := by
  obtain ⟨-,even,lt⟩ := RunPacking.up_spec pos n
  obtain ⟨t,rfl⟩ := dvd
  obtain ⟨s,is⟩ := Nat.dvd_of_mod_eq_zero even
  rw [is] at lt ⊢
  by_contra no
  have : t + 1 ≤ s := by
    by_contra h
    exact no (Nat.mul_le_mul_left a (by omega))
  have := Nat.mul_le_mul_left a this
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

private theorem raised {x a s : Nat} {k : Nat} (two : a = 2^k) (small : k ≤ 12) (is : s = RunPacking.up a x) : x ≤ s ∧ s ≤ up x := by
  have pos : 0 < a := by rw [two]; exact Nat.one_le_two_pow
  rw [is]
  refine ⟨(RunPacking.up_spec pos x).1,least_up pos ?_ (up_spec _).1⟩
  refine Nat.dvd_trans (show a ∣ 4096 from ?_) (Nat.dvd_of_mod_eq_zero (by unfold up; omega))
  rw [two]
  exact Nat.pow_dvd_pow 2 small

/-- The `.bss` of an image whose initialized data ends at `d`. If it has bytes, it is the first zero-filled section. If it is
empty, there is none. Not covered: a `.bss` with contents in the file, and an empty one before other zero-filled sections. -/
def Described (image : List Out) (d : Nat) : Option (Seen σ) → Prop
  | none => True
  | some b => (b.size ≠ 0#u64 ∧ ∃ (k : Nat) (o : Out), image[k]? = some o ∧ zero o ∧
      (∀ (n : Nat) p, n < k → image[n]? = some p → ¬zero p) ∧ b.addr = o.addr) ∨
    b.size = 0#u64 ∧ (∀ o ∈ image, ¬zero o) ∧
      -- It has no address, or one that the layout gave it.
      ((b.addr = 0#u64 ∧ ∃ k ≤ 12, max b.align.val 1 = 2^k) ∨ (b.addr ≠ 0#u64 ∧ d ≤ b.addr.val ∧ b.addr.val ≤ up d))

/-- **`stocked` gives the edges** that `edges` asks for, up to the rounding of `_end`. -/
theorem stocked_split (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {l : ImageEnds.Image σ} (same : List.Forall₂ Alike l.val image) {relro : Std.U64 × Std.U64}
    (stocked : Stocked image (relro.1.val,relro.2.val)) (some_ : ∃ o ∈ image, code o) {j : Job}
    (writes : ∀ (k : Nat) o, LastData image (relro.1.val,relro.2.val) k → image[k]? = some o → o.flags &&& 1#u64 ≠ 0#u64)
    {b : Option (Seen σ)} (described : ∀ (k : Nat) o, LastData image (relro.1.val,relro.2.val) k → image[k]? = some o →
      Described image (fin o) b) :
    ∃ x, bald_layout_symbol_range.edges.stocked l b relro = ok (some x) ∧ ∀ e : bald_layout_linker_names.ImageEdges,
      e.exec_end = x.code → e.file_backed_end = x.data → e.bss_start = x.bss → e.end.val = (x.image.val + 7) / 8 * 8 →
        (∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) ∧ Split e image (relro.1.val,relro.2.val) j := by
  obtain ⟨there,back⟩ := across same
  have get {n : Std.Usize} {o : Out} (f : image[n.val]? = some o) : ∃ x, Slice.index_usize l n = ok x ∧ Alike x o := by
    obtain ⟨x,at',a⟩ := back _ o f
    exact ⟨x,by simp [Slice.index_usize,at'],a⟩
  have room {o : Out} (mem : o ∈ image) : fin o < 2^47 := by
    have p := u.alive o mem
    exact (laid.aligned o (is.1.subset mem) p.1 p.2.1).2
  have sum {x : Seen σ} {o : Out} (a : Alike x o) (mem : o ∈ image) :
      ∃ v, x.addr + x.size = ok v ∧ Std.U64.wrapping_add x.addr x.size = v ∧ v.val = fin o := by
    have := room mem
    obtain ⟨v,p,q,e⟩ := Straight.plus64 x.addr x.size (by rw [a.addr,a.size,Std.U64.max_eq]; unfold fin at this; omega)
    exact ⟨v,p,q,by rw [e,a.addr,a.size]; rfl⟩
  obtain ⟨k,d,run,ends,at_⟩ := data_taken
    bald_layout_symbol_range.edges.stocked.closure.Insts.CoreOpsFunctionFnTupleShared3OutputSectionBool () same relro u stocked
    (fun _ _ => rfl)
  obtain ⟨c,q,run₂,ends₂,at₂⟩ := code_taken same some_
  have md := List.mem_of_getElem? at_
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  -- The last section.
  obtain ⟨z,last_⟩ : ∃ z, image.getLast? = some z := by
    rw [List.getLast?_eq_getElem?]
    exact ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have mz := List.mem_of_getLast? last_
  have at₃ := last_
  rw [List.getLast?_eq_getElem?] at at₃
  have len : (Slice.len l).val = image.length := by simpa using same.length_eq
  obtain ⟨n,sub,wrap,nv⟩ := Straight.minusSize (Slice.len l) 1#usize (by rw [len]; show 1 ≤ _; omega)
  have nv : n.val = image.length - 1 := by rw [nv,len]; rfl
  obtain ⟨x,gx,ax⟩ := get at_
  obtain ⟨y,gy,ay⟩ := get at₂
  obtain ⟨w,gw,aw⟩ := get (n := n) (by rw [nv]; exact at₃)
  obtain ⟨vd,d₁,d₂,dv⟩ := sum ax md
  obtain ⟨vc,c₁,c₂,cv⟩ := sum ay (List.mem_of_getElem? at₂)
  obtain ⟨vz,z₁,z₂,zv⟩ := sum aw mz
  have big := room md
  have most : fin d ≤ fin z := by
    rcases Nat.lt_or_ge k.val (image.length - 1) with p|p
    · have := apart laid is u p at_ at₃
      unfold fin at *; omega
    · obtain e : k.val = image.length - 1 := by omega
      rw [e,at₃] at at_; cases at_; exact le_rfl
  -- The data ends behind RELRO.
  have behind : relro.2.val ≤ fin d := by
    obtain ⟨⟨o,f,nz,np⟩,later⟩ := ends
    cases at_.symm.trans f
    obtain ⟨m,t,f',dz,past⟩ := stocked
    rcases Nat.lt_trichotomy m k.val with p|rfl|p
    · have := apart laid is u p f' at_
      unfold fin at *; dsimp only at past; omega
    · rw [f'] at at_; cases at_; exact le_of_lt past
    · rcases later m t p f' with h|h
      · exact absurd h dz
      · unfold protected_ at h; dsimp only at h past; omega
  have own : x.flags &&& 1#u64 ≠ 0#u64 := by rw [ax.flags]; exact writes _ _ ends at_
  -- Zero-filled sections come last.
  have ahead {p : Out} (mem : p ∈ image) (kind : zero p) : fin d ≤ p.addr.val := by
    obtain ⟨m,f⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨⟨o,f',nz,-⟩,-⟩ := ends
    cases at_.symm.trans f'
    rcases Nat.lt_trichotomy k.val m with h|h|h
    · exact apart laid is u h at_ f
    · rw [← h,at_] at f; cases f; exact absurd kind nz
    · exact absurd (u.zeros m k.val _ _ h f at_ kind) nz
  -- Without zero-filled sections the data ends the image.
  have whole (none_ : ∀ o ∈ image, ¬zero o) : fin z = fin d := by
    rcases Nat.lt_or_ge k.val (image.length - 1) with p|p
    · rcases ends.2 _ z p at₃ with h|h
      · exact absurd h (none_ z mz)
      · have := apart laid is u p at_ at₃
        unfold protected_ at h; unfold fin at *; dsimp only at h; omega
    · obtain e : k.val = image.length - 1 := by omega
      rw [e,at₃] at at_; cases at_; rfl
  have self := (up_spec (fin z)).1
  have self' := (up_spec (fin d)).1
  have shape := described _ _ ends at_
  have clear : relro.2.val ≤ vd.val := by rw [dv]; exact behind
  have small : ∀ s, b = some s → s.size = 0#u64 → s.addr = 0#u64 → ∃ k, max s.align.val 1 = 2^k ∧ k < 64 ∧
      vd.val + 2^k < 2^64 := by
    rintro s rfl size none_
    rcases shape with ⟨h,-⟩|⟨-,-,⟨-,p,le,two⟩|⟨h,-⟩⟩
    · exact absurd size h
    · have : 2^p ≤ 2^12 := Nat.pow_le_pow_right (by decide) le
      exact ⟨p,two,by omega,by rw [dv]; omega⟩
    · exact absurd none_ h
  obtain ⟨s,t,run₃,start_,stop_⟩ := ImageEnds.stocked_exact b run run₂ ⟨gx,own,d₁,d₂⟩ ⟨gy,c₁,c₂⟩ ⟨n,sub,wrap,gw,z₁,z₂⟩ clear small
  suffices goal : ((∃ (k : Nat) (o : Out), image[k]? = some o ∧ zero o ∧
        (∀ (n : Nat) p, n < k → image[n]? = some p → ¬zero p) ∧ s = o.addr) ∨
        (∀ p ∈ image, zero p → s.val ≤ p.addr.val) ∧ fin d ≤ s.val ∧ s.val ≤ up (fin d)) ∧ fin z ≤ t.val ∧ t.val ≤ up (fin z) by
    obtain ⟨bss_,lo,hi⟩ := goal
    refine ⟨_,run₃,fun e one two three four => ⟨⟨c.val,q,ends₂,at₂,by rw [one]; exact cv⟩,?_⟩⟩
    exact .data stocked ends at_ (by rw [two]; exact dv) (by rw [three]; exact bss_) ⟨z,t.val,last_,lo,hi,four⟩
  cases b with
  | none =>
    obtain rfl : s = vd := start_
    obtain rfl : t = vz := stop_.resolve_right (by rintro ⟨_,h,-⟩; cases h)
    exact ⟨.inr ⟨fun p mem kind => by rw [dv]; exact ahead mem kind,by rw [dv],by rw [dv]; exact self'⟩,by rw [zv],by rw [zv]; exact self⟩
  | some b =>
    rcases shape with ⟨size,m,o,f,nobits,least,here⟩|⟨size,none_,place⟩
    · obtain rfl : s = b.addr := start_.1 (.inl size)
      obtain rfl : t = vz := stop_.resolve_right (by rintro ⟨_,h,h',-⟩; cases h; exact size h')
      exact ⟨.inl ⟨m,o,f,nobits,least,here⟩,by rw [zv],by rw [zv]; exact self⟩
    · have bounds : fin d ≤ s.val ∧ s.val ≤ up (fin d) := by
        rcases place with ⟨zero_,p,le,two⟩|⟨given,low,high⟩
        · exact raised two le (by rw [← dv]; exact start_.2 size zero_)
        · rw [start_.1 (.inr given)]; exact ⟨low,high⟩
      refine ⟨.inr ⟨fun p mem kind => absurd kind (none_ p mem),bounds⟩,?_⟩
      rcases stop_ with rfl|⟨-,-,-,rfl⟩
      · exact ⟨by rw [zv],by rw [zv]; exact self⟩
      · rw [whole none_]; exact bounds

#print axioms tight
#print axioms memory
#print axioms text
#print axioms data
#print axioms bss
#print axioms edges
#print axioms code_taken
#print axioms data_taken
#print axioms stocked_split
end EdgeStage
