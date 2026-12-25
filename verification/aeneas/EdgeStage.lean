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

/-- **Memory reaches the end of each section.** -/
theorem memory (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {o : Out} (mem : o ∈ image) :
    fin o ≤ Boundaries.value a.loads .memoryEnd := by
  obtain ⟨h,there,_,reach,live⟩ := home laid is u mem
  unfold Boundaries.value
  simp only [List.foldl_filter]
  exact le_trans reach ((fold_ge (fun p => p.segment.vaddr + p.segment.memsz) (fun p => p.segment.kind == 1 && p.segment.memsz != 0) a.loads 0).2 h there
    (by simp [kinds h there,live]))

/-- **So does the code.** -/
theorem text (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {o : Out} (mem : o ∈ image) (c : code o) :
    fin o ≤ Boundaries.value a.loads .textEnd := by
  obtain ⟨h,there,cr,reach,live⟩ := home laid is u mem
  have flag : h.flags &&& 1 ≠ 0 := by rw [cr.flags]; exact (access_code _).mpr c
  have form : Boundaries.value a.loads .textEnd = a.loads.foldl (fun n p =>
      if (p.segment.kind == 1 && p.segment.memsz != 0) && !(p.flags &&& 1 == 0) then max n (p.segment.vaddr + p.segment.memsz) else n) 0 := by
    unfold Boundaries.value
    simp only [List.foldl_filter]
    congr 1
    funext n p
    cases p.segment.kind == 1 && p.segment.memsz != 0 <;> cases p.flags &&& 1 == 0 <;> simp
  rw [form]
  exact le_trans reach ((fold_ge (fun p => p.segment.vaddr + p.segment.memsz) _ a.loads 0).2 h there (by
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨beq_iff_eq.mpr (kinds h there),bne_iff_ne.mpr live⟩,by simpa using flag⟩))

/-- The section at `k` ends the first run of code (`ImageEnds.code_exact`). -/
def LastCode (image : List Out) (k : Nat) : Prop :=
  (∃ o, image[k]? = some o ∧ code o) ∧ ∀ o, image[k + 1]? = some o → ¬code o

/-- **No code ends later than the last section with code.** -/
theorem last_code (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {k : Nat} (ends : LastCode image k) {last : Out} (at_ : image[k]? = some last) {p : Out} (h : p ∈ image) (cp : code p) : fin p ≤ fin last := by
  obtain ⟨⟨o,x,c⟩,next⟩ := ends
  cases at_.symm.trans x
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

/-- Each part with a place of its own lies in an output section, and code in one with code (`EdgeParts.rests`). -/
def Rests (j : Job) (l : Layout) (after : List Out) : Prop :=
  ∀ p ∈ j.parts, Named.rests p = true → ∃ o ∈ after, o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧
    (p.flags &&& 4 ≠ 0 → code o) ∧ o.addr.val ≤ (atId l p.block.id).address ∧ (atId l p.block.id).address + p.size ≤ fin o

/-- Each part with ordinary writable data lies in its output section (`EdgeParts.sits`). -/
def Sits (j : Job) (l : Layout) (after : List Out) : Prop :=
  ∀ p ∈ j.parts, partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false ∧ p.block.unwind = false →
    ∃ o ∈ after, o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧ (p.zeroFill = false → ¬zero o) ∧
      o.addr.val ≤ (atId l p.block.id).address ∧ (atId l p.block.id).address + p.size ≤ fin o

/-- The file stores what lies in a section that is not zero-filled. -/
private theorem filed (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {o : Out} (mem : o ∈ image)
    (nz : ¬zero o) {at_ n : Nat} (low : o.addr.val ≤ at_) (high : at_ + n ≤ fin o) : Named.Filed a.loads at_ n := by
  obtain ⟨h,there,c,-,-⟩ := home laid is u mem
  have s := (c.stored fun e => nz (UScalar.eq_of_val_eq e)).1
  have := c.start
  exact ⟨h,there,kinds h there,by omega,by unfold fin at high; omega⟩

/-- The last initialized section that is not RELRO (`ImageEnds.data_exact`). -/
def LastData (image : List Out) (relro : Nat × Nat) (k : Nat) : Prop :=
  (∃ o, image[k]? = some o ∧ ¬zero o ∧ ¬protected_ relro o) ∧
    ∀ (n : Nat) o, k < n → image[n]? = some o → zero o ∨ protected_ relro o

/-- The address follows everything that is stored, and nothing zero-filled starts before it. -/
def Cuts (image : List Out) (n : Nat) : Prop := ∀ o ∈ image, (¬zero o → fin o ≤ n) ∧ (zero o → n ≤ o.addr.val)

/-- **The end of the data.** It follows the last initialized section and RELRO. -/
theorem data (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {k : Nat}
    (ends : LastData image relro k) {last : Out} (at_ : image[k]? = some last) {n : Nat} (low : fin last ≤ n) (guarded : relro.2 ≤ n)
    (zeros : ∀ o ∈ image, zero o → n ≤ o.addr.val) : Cuts image n := by
  refine fun o mem => ⟨fun nz => ?_,zeros o mem⟩
  obtain ⟨i,x⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_trichotomy i k with l|rfl|g
  · have := apart laid is u l x at_
    unfold fin at *; omega
  · rw [x] at at_; cases at_; exact low
  · rcases ends.2 i o g x with z|z
    · exact absurd z nz
    · unfold protected_ at z; omega

/-- With other data behind RELRO, the end of the last initialized section is such an address. -/
theorem stocked_data (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) (stocked : Stocked image relro)
    {k : Nat} (ends : LastData image relro k) {last : Out} (at_ : image[k]? = some last) : relro.2 < fin last ∧ Cuts image (fin last) := by
  obtain ⟨n,d,y,dz,past⟩ := stocked
  have behind : relro.2 < fin last := by
    rcases Nat.lt_trichotomy n k with l|rfl|g
    · have := apart laid is u l y at_
      unfold fin at *; omega
    · rw [y] at at_; cases at_; exact past
    · rcases ends.2 n d g y with z|z
      · exact absurd z dz
      · unfold protected_ at z; omega
  refine ⟨behind,data laid is u ends at_ (le_refl _) (le_of_lt behind) fun o mem zo => ?_⟩
  obtain ⟨⟨o',x,nz,-⟩,-⟩ := ends
  cases at_.symm.trans x
  obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_trichotomy i k with l|rfl|g
  · exact absurd (u.zeros i k _ _ l z at_ zo) nz
  · rw [z] at at_; cases at_; exact absurd zo nz
  · exact apart laid is u g at_ z

/-- **The start of the zero-filled data.** Every section before it has contents. -/
theorem bss (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {k : Nat} {first : Out} (at_ : image[k]? = some first) (z : zero first)
    (least : ∀ (n : Nat) o, n < k → image[n]? = some o → ¬zero o) : Cuts image first.addr.val := by
  intro o mem
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_trichotomy i k with l|rfl|g
  · exact ⟨fun _ => apart laid is u l y at_,fun zo => absurd zo (least i o l y)⟩
  · rw [y] at at_; cases at_; exact ⟨fun nz => absurd z nz,fun _ => le_refl _⟩
  · have := apart laid is u g at_ y
    exact ⟨fun nz => absurd (u.zeros k i _ _ g at_ y z) nz,fun _ => by unfold fin at this; omega⟩

/-- Such an address divides the writable data as the reference asks. -/
theorem divides (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {j : Job} {l : Layout}
    (sits : Sits j l after) {n : Nat} (cuts : Cuts image n) : Named.Divides j l a.loads n := by
  intro p mp plain
  obtain ⟨o,mo,one,two,kind,low,high⟩ := sits p mp plain
  have mem := is.2 o mo one two (by have := plain.2.1; unfold fin at high; omega)
  split
  · refine fun _ => ?_
    by_cases zo : zero o
    · exact .inl (le_trans ((cuts o mem).2 zo) low)
    · exact .inr (filed laid is u mem zo low high)
  · rename_i zf
    exact .inl (le_trans high ((cuts o mem).1 (kind (Bool.eq_false_iff.mpr zf))))

/-- A part with ordinary writable data. -/
def Plain (p : Part) : Prop := partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false

/-- How `prepare_globals` takes the end of the data and the start of the zero-filled data, without a script.
`top` is an address in memory that they do not pass, such as the end of RELRO. -/
inductive Split (e : bald_layout_linker_names.ImageEdges) (image : List Out) (j : Job) (top : Nat) : Prop
  /-- Both names follow the stored data (`data`, `stocked_data` and `bss`). If RELRO protects all of it, they follow RELRO, and
  the LOAD ends there too. -/
  | data : Cuts image e.file_backed_end.val → Cuts image e.bss_start.val →
      (∃ o, image.getLast? = some o ∧ e.file_backed_end.val ≤ up (max (fin o) top) ∧ e.bss_start.val ≤ up (max (fin o) top) ∧
        fin o ≤ e.end.val ∧ e.end.val ≤ up (max (fin o) top)) → Split e image j top
  /-- Only zero-filled data. The end of the data lies somewhere before it. -/
  | zeros {k o} : (∀ p ∈ j.parts, Plain p → p.zeroFill = true) → image[k]? = some o → zero o →
      (∀ (n : Nat) p, n < k → image[n]? = some p → ¬zero p) → e.bss_start = o.addr → e.file_backed_end.val ≤ o.addr.val →
      (∃ o, image.getLast? = some o ∧ fin o ≤ e.end.val ∧ e.end.val ≤ up (fin o)) → Split e image j top
  /-- No data. `EmptyData.empty_exact` gives the place of the empty segment. -/
  | none {o} : (∀ p ∈ j.parts, ¬Plain p) → image.getLast? = some o → e.bss_start = e.file_backed_end →
      fin o ≤ e.file_backed_end.val → e.file_backed_end.val ≤ up (fin o) + 4096 →
      e.end.val = (e.file_backed_end.val + 7) / 8 * 8 → Split e image j top

private theorem up_mono {m n : Nat} (h : m ≤ n) : up m ≤ up n := by unfold up; omega

/-- **The names of the image serve the reference.** `ImageNames.serves` takes this for `_end`, `_edata`, `etext` and
`__bss_start`. `code_taken` and `data_taken` find the sections and `ImageEnds.end_exact` rounds the end. -/
theorem edges (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {j : Job} {l : Layout} (sits : Sits j l after) (rests : Rests j l after) {e : bald_layout_linker_names.ImageEdges}
    (ends : ∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) {top : Nat} (reach : top ≤ Boundaries.value a.loads .memoryEnd) (split_ : Split e image j top)
    (header : (EmptyArrays.headerLoad a.loads).isSome → e.base.val = Boundaries.value a.loads .header ∧
      ∃ h, e.header = some h ∧ h.val = Boundaries.value a.loads .header) : ImageNames.Edges e j l a.loads := by
  -- The section of a part belongs to the image.
  have held {p : Part} (mp : p ∈ j.parts) (r : Named.rests p = true) : ∃ o ∈ image, (p.flags &&& 4 ≠ 0 → EdgeStage.code o) ∧
      (atId l p.block.id).address + p.size ≤ fin o := by
    obtain ⟨o,mo,one,two,c,low,high⟩ := rests p mp r
    have big : 0 < p.size := by
      unfold Named.rests at r
      simp only [Bool.and_eq_true,decide_eq_true_eq] at r
      exact r.1.1.1
    exact ⟨o,is.2 o mo one two (by unfold fin at high; omega),c,high⟩
  obtain ⟨k,c,ends,x,eq⟩ := ends
  have code : Named.Past j l true e.exec_end.val ∧ e.exec_end.val ≤ Boundaries.value a.loads .textEnd := by
    rw [eq]
    refine ⟨fun p mp r exec => ?_,text laid is u (List.mem_of_getElem? x) ?_⟩
    · obtain ⟨o,mo,co,high⟩ := held mp r
      exact le_trans high (last_code laid is u ends x mo (co (exec rfl)))
    · obtain ⟨o,y,co⟩ := ends.1; cases x.symm.trans y; exact co
  have below {last : Out} (at_ : image.getLast? = some last) {n : Nat} {o : Out} (x : image[n]? = some o) : fin o ≤ fin last := by
    rw [List.getLast?_eq_getElem?] at at_
    have lt := (List.getElem?_eq_some_iff.mp x).1
    rcases Nat.lt_or_ge n (image.length - 1) with l|g
    · have := apart laid is u l x at_
      unfold fin at *; omega
    · obtain rfl : n = image.length - 1 := by omega
      rw [x] at at_; cases at_; exact le_rfl
  have most {last : Out} (at_ : image.getLast? = some last) : fin last ≤ Boundaries.value a.loads .memoryEnd :=
    memory laid is u (List.mem_of_getLast? at_)
  have page {last : Out} (at_ : image.getLast? = some last) (n : Nat) (h : n ≤ fin last) :
      n ≤ up (Boundaries.value a.loads .memoryEnd) + Named.spare j :=
    le_trans (le_trans (le_trans h (most at_)) (up_spec _).1) (Nat.le_add_right ..)
  have past {last : Out} (at_ : image.getLast? = some last) {n : Nat} (h : fin last ≤ n) : Named.Past j l false n := fun p mp r _ => by
    obtain ⟨o,mo,-,high⟩ := held mp r
    obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp mo
    exact le_trans (le_trans high (below at_ y)) h
  have final {last : Out} (at_ : image.getLast? = some last) (round : fin last ≤ e.end.val ∧ e.end.val ≤ up (fin last)) :
      Named.Past j l false e.end.val ∧ e.end.val ≤ up (Boundaries.value a.loads .memoryEnd) + Named.spare j := by
    have := most at_
    refine ⟨past at_ round.1,le_trans round.2 ?_⟩
    unfold up
    omega
  cases split_ with
  | data one two rounded =>
    obtain ⟨last,at_,low,low',round⟩ := rounded
    have most := up_mono (Nat.max_le.mpr ⟨most at_,reach⟩)
    exact ⟨code,⟨divides laid is u sits one,le_trans (le_trans low most) (Nat.le_add_right ..)⟩,
      ⟨divides laid is u sits two,le_trans (le_trans low' most) (Nat.le_add_right ..)⟩,
      ⟨past at_ round.1,le_trans (le_trans round.2 most) (Nat.le_add_right ..)⟩,header⟩
  | @zeros k' b all_ y nobits least eq₂ low rounded =>
    obtain ⟨last,at_,round⟩ := rounded
    have whole := divides laid is u sits (bss laid is u y nobits least)
    have under : b.addr.val ≤ fin last := le_trans (Nat.le_add_right ..) (below at_ y)
    refine ⟨code,⟨fun p mp plain => ?_,page at_ _ (le_trans low under)⟩,by rw [eq₂]; exact ⟨whole,page at_ _ under⟩,final at_ round,header⟩
    have := whole p mp plain
    rw [ite_eq_left (all_ p mp ⟨plain.1,plain.2.1,plain.2.2.1⟩)] at this ⊢
    exact fun b => (this b).imp_left (le_trans low)
  | @none last none_ at_ same low high round =>
    have empty_ (n : Nat) : Named.Divides j l a.loads n := fun p mp plain => absurd ⟨plain.1,plain.2.1,plain.2.2.1⟩ (none_ p mp)
    have room : Named.spare j = 4096 := by
      unfold Named.spare
      refine ite_eq_right fun some_ => ?_
      obtain ⟨p,mp,is⟩ := List.any_eq_true.mp some_
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true'] at is
      exact none_ p mp ⟨is.1.1,is.1.2,is.2⟩
    have most := most at_
    have high : e.file_backed_end.val ≤ up (Boundaries.value a.loads .memoryEnd) + 4096 := by
      have := up_mono most
      omega
    refine ⟨code,⟨empty_ _,by rw [room]; exact high⟩,by rw [same,room]; exact ⟨empty_ _,high⟩,?_,header⟩
    rw [room,round]
    refine ⟨past at_ (by omega),?_⟩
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

/-- What `last_initialized` finds, if `counts` accepts every section, as it does without a script. An ordinary image has code, which
RELRO does not protect. -/
theorem data_taken {T : Type} (inst : core.ops.function.Fn T (Seen σ) Bool) (f : T) {l : ImageEnds.Image σ}
    (same : List.Forall₂ Alike l.val image) (bounds : Std.U64 × Std.U64) (u : Usual image)
    (some_ : ∃ o ∈ image, ¬zero o ∧ ¬protected_ (bounds.1.val,bounds.2.val) o)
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
    obtain ⟨o,mem,good⟩ := some_
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨x,at',a⟩ := back n o at_
    have := none_ rfl x (List.mem_of_getElem? at')
    rw [Bool.eq_false_iff] at this
    exact absurd ((test mem a).mpr good) this
  | some k =>
    obtain ⟨⟨x,at',good⟩,later⟩ := some₁ k rfl
    obtain ⟨o,at_,a⟩ := there _ x at'
    refine ⟨k,o,run,⟨⟨o,at_,(test (List.mem_of_getElem? at_) a).mp good⟩,fun n p lt h => ?_⟩,at_⟩
    obtain ⟨y,at₂,b⟩ := back n p h
    have := mt (test (List.mem_of_getElem? h) b).mpr (Bool.eq_false_iff.mp (later n y lt at₂))
    by_contra no
    exact this (not_or.mp no)

#print axioms memory
#print axioms text
#print axioms last_code
#print axioms data
#print axioms stocked_data
#print axioms divides
#print axioms bss
#print axioms edges
#print axioms code_taken
#print axioms data_taken
end EdgeStage
