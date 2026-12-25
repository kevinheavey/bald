import ImageEnds
import ImageSections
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
def writes (o : Out) : Prop := o.flags.val.testBit 0 = true
def bss_ (o : Out) : Prop := o.name.val.map (·.val) = LinkReserved.ascii ".bss"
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
  /-- Nothing stored follows `.bss`. -/
  bss : ∀ (i j : Nat) o p, i < j → image[i]? = some o → image[j]? = some p → bss_ o → zero p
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
theorem apart (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {i j : Nat} {o p : Out}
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
    ∃ o ∈ after, o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧ writes o ∧ (p.zeroFill = false → ¬zero o) ∧
      (Named.outputName p.name = LinkReserved.ascii ".bss" ↔ bss_ o) ∧ o.addr.val ≤ (atId l p.block.id).address ∧ (atId l p.block.id).address + p.size ≤ fin o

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

/-- The address follows the stored data and comes before zero-filled `.bss`. GNU ld stores the bytes of `.bss` behind `__bss_start`, and
zero-filled data of other names can lie on both sides. -/
def Cuts (image : List Out) (n : Nat) : Prop :=
  ∀ o ∈ image, writes o → (¬zero o → ¬bss_ o → fin o ≤ n) ∧ (zero o → bss_ o → n ≤ o.addr.val)

/-- **The end of the data.** It follows the last initialized section and RELRO. -/
theorem data (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {k : Nat}
    (ends : LastData image relro k) {last : Out} (at_ : image[k]? = some last) {n : Nat} (low : fin last ≤ n) (guarded : relro.2 ≤ n)
    (zeros : ∀ o ∈ image, zero o → bss_ o → n ≤ o.addr.val) : Cuts image n := by
  refine fun o mem _ => ⟨fun nz _ => ?_,zeros o mem⟩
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
  refine ⟨behind,data laid is u ends at_ (le_refl _) (le_of_lt behind) fun o mem zo bo => ?_⟩
  obtain ⟨⟨o',x,nz,-⟩,-⟩ := ends
  cases at_.symm.trans x
  obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_trichotomy i k with l|rfl|g
  · exact absurd (u.bss i k _ _ l z at_ bo) nz
  · rw [z] at at_; cases at_; exact absurd zo nz
  · exact apart laid is u g at_ z

/-- **The start of `.bss`**, whether the file stores it or not. -/
theorem bss (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {k : Nat} {first : Out} (at_ : image[k]? = some first) (b : bss_ first)
    (least : ∀ (n : Nat) o, n < k → image[n]? = some o → ¬bss_ o) : Cuts image first.addr.val := by
  intro o mem _
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_trichotomy i k with l|rfl|g
  · exact ⟨fun _ _ => apart laid is u l y at_,fun _ bo => absurd bo (least i o l y)⟩
  · rw [y] at at_; cases at_; exact ⟨fun _ no => absurd b no,fun _ _ => le_refl _⟩
  · have := apart laid is u g at_ y
    exact ⟨fun nz => absurd (u.bss k i _ _ g at_ y b) nz,fun _ _ => by unfold fin at this; omega⟩

/-- **Without stored data** besides that of `.bss`, every address before `.bss` will do. -/
theorem cleared (none_ : ∀ o ∈ image, writes o → ¬zero o → bss_ o) {n : Nat} (low : ∀ o ∈ image, bss_ o → n ≤ o.addr.val) : Cuts image n :=
  fun o mem w => ⟨fun nz no => absurd (none_ o mem w nz) no,fun _ => low o mem⟩

/-- Such an address divides the writable data as the reference asks. -/
theorem divides (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {j : Job} {l : Layout}
    (sits : Sits j l after) {n : Nat} (cuts : Cuts image n) : Named.Divides j l a.loads n := by
  intro p mp plain
  obtain ⟨o,mo,one,two,w,kind,called,low,high⟩ := sits p mp plain
  have mem := is.2 o mo one two (by have := plain.2.1; unfold fin at high; omega)
  split
  · refine fun b => ?_
    by_cases zo : zero o
    · exact .inl (le_trans ((cuts o mem w).2 zo (called.mp b)) low)
    · exact .inr (filed laid is u mem zo low high)
  · rename_i zf
    by_cases b : bss_ o
    · exact .inr (called.mpr b)
    · exact .inl (le_trans high ((cuts o mem w).1 (kind (Bool.eq_false_iff.mpr zf)) b))

/-- A part with ordinary writable data. -/
def Plain (p : Part) : Prop := partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false

/-- How `prepare_globals` takes the end of the data and the start of the zero-filled data, without a script.
`top` is an address in memory that they do not pass, such as the end of RELRO. -/
inductive Split (e : bald_layout_linker_names.ImageEdges) (image : List Out) (j : Job) (top : Nat) : Prop
  /-- Both names divide the data (`data`, `stocked_data`, `bss` and `cleared`). If RELRO protects all of it, they follow RELRO, and
  the LOAD ends there too. -/
  | data : Cuts image e.file_backed_end.val → Cuts image e.bss_start.val →
      (∃ o, image.getLast? = some o ∧ e.file_backed_end.val ≤ up (max (fin o) top) ∧ e.bss_start.val ≤ up (max (fin o) top) ∧
        fin o ≤ e.end.val ∧ e.end.val ≤ up (max (fin o) top)) → Split e image j top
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

/-- **`placed` finds the image** in `prepare_globals`. No option chose the address of a section (`kept`). -/
theorem image_taken [bald_layout_symbol_range.Calls σ] {outsecs : Slice (Seen σ)} {order : Slice bald_layout_symbol_range.bald_layout_merge_types.OutputSectionId} {picked : List (Seen σ)}
    (picks : ImageSections.Picks outsecs.val order.val picked) (same : List.Forall₂ Alike picked after) (kept : ∀ s ∈ picked, s.rank ≠ 99#u16) :
    ∃ v image, bald_layout_symbol_range.edges.placed outsecs order false none = ok v ∧ List.Forall₂ Alike v.val image ∧ Image after image ∧
      ∀ o ∈ image, o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧ 0 < o.size.val := by
  obtain ⟨v,run,is⟩ := ImageSections.placed_exact picks
  obtain ⟨image,both,sub,all,from_⟩ := ImageSections.rows same
  refine ⟨v,image,run,by rw [is]; exact both,⟨sub,fun o mem one two three => all o mem fun s m r => ?_⟩,fun o mem => ?_⟩
  · refine (ImageSections.counted_iff s).mpr ?_
    rw [r.flags,r.kind,r.size]
    exact ⟨one,two,three,kept s m⟩
  · obtain ⟨s,_,r,c⟩ := from_ o mem
    have c := (ImageSections.counted_iff s).mp c
    rw [r.flags,r.kind,r.size] at c
    exact ⟨c.1,c.2.1,c.2.2.1⟩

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

/-- The `.bss` of an image whose initialized data ends at `d`. If it has bytes, it is the first section of the image with that name, whether
the file stores it or not. If it is empty, no section is zero-filled. Not covered: an empty one before zero-filled sections with other names. -/
def Described (image : List Out) (d : Nat) : Option (Seen σ) → Prop
  | none => True
  | some b => (b.size ≠ 0#u64 ∧ ∃ (k : Nat) (o : Out), image[k]? = some o ∧ bss_ o ∧
      (∀ (n : Nat) p, n < k → image[n]? = some p → ¬bss_ p) ∧ b.addr = o.addr) ∨
    b.size = 0#u64 ∧ (∀ o ∈ image, ¬zero o) ∧
      -- It has no address, or one that the layout gave it.
      ((b.addr = 0#u64 ∧ ∃ k ≤ 12, max b.align.val 1 = 2^k) ∨ (b.addr ≠ 0#u64 ∧ d ≤ b.addr.val ∧ b.addr.val ≤ up d))

/-- **`stocked` gives the edges** that `edges` asks for, up to the rounding of `_end`. -/
theorem stocked_split (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {l : ImageEnds.Image σ} (same : List.Forall₂ Alike l.val image) {relro : Std.U64 × Std.U64}
    (stocked : Stocked image (relro.1.val,relro.2.val)) (some_ : ∃ o ∈ image, code o)
    (writes : ∀ (k : Nat) o, LastData image (relro.1.val,relro.2.val) k → image[k]? = some o → o.flags &&& 1#u64 ≠ 0#u64)
    {b : Option (Seen σ)} (described : ∀ (k : Nat) o, LastData image (relro.1.val,relro.2.val) k → image[k]? = some o →
      Described image (fin o) b) :
    ∃ x, bald_layout_symbol_range.edges.stocked l b relro = ok (some x) ∧ ∀ e : bald_layout_linker_names.ImageEdges,
      e.exec_end = x.code → e.file_backed_end = x.data → e.bss_start = x.bss → e.end.val = (x.image.val + 7) / 8 * 8 →
        (∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) ∧ ∀ j top, Split e image j top := by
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
    bald_layout_symbol_range.edges.stocked.closure.Insts.CoreOpsFunctionFnTupleShared3OutputSectionBool () same relro u
    (by
      obtain ⟨_,o,f,nz,past⟩ := stocked
      exact ⟨o,List.mem_of_getElem? f,nz,fun h => by unfold protected_ at h; dsimp only at h past; omega⟩)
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
  obtain ⟨behind,whole_⟩ := stocked_data laid is u stocked ends at_
  have behind : relro.2.val ≤ fin d := le_of_lt behind
  have own : x.flags &&& 1#u64 ≠ 0#u64 := by rw [ax.flags]; exact writes _ _ ends at_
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
  suffices goal : (Cuts image s.val ∧ s.val ≤ up (fin z)) ∧ fin z ≤ t.val ∧ t.val ≤ up (fin z) by
    obtain ⟨⟨bss_,near⟩,lo,hi⟩ := goal
    refine ⟨_,run₃,fun e one two three four => ⟨⟨c.val,q,ends₂,at₂,by rw [one]; exact cv⟩,fun j top => ?_⟩⟩
    have wide := up_mono (Nat.le_max_left (fin z) top)
    refine .data (by rw [two,dv]; exact whole_) (by rw [three]; exact bss_) ⟨z,last_,?_,?_,?_,?_⟩
    · rw [two,dv]; exact le_trans (le_trans most self) wide
    · rw [three]; exact le_trans near wide
    · rw [four]; dsimp only; omega
    · refine le_trans ?_ wide
      rw [four]; dsimp only
      unfold up at hi ⊢; omega
  cases b with
  | none =>
    obtain rfl : s = vd := start_
    obtain rfl : t = vz := stop_.resolve_right (by rintro ⟨_,h,-⟩; cases h)
    exact ⟨⟨by rw [dv]; exact whole_,by rw [dv]; exact le_trans most self⟩,by rw [zv],by rw [zv]; exact self⟩
  | some b =>
    rcases shape with ⟨size,m,o,f,named,least,here⟩|⟨size,none_,place⟩
    · obtain rfl : s = b.addr := start_.1 (.inl size)
      obtain rfl : t = vz := stop_.resolve_right (by rintro ⟨_,h,h',-⟩; cases h; exact size h')
      have low : o.addr.val ≤ fin z := by
        have lt := (List.getElem?_eq_some_iff.mp f).1
        rcases Nat.lt_or_ge m (image.length - 1) with p|p
        · have := apart laid is u p f at₃
          unfold fin at *; omega
        · obtain e : m = image.length - 1 := by omega
          rw [e,at₃] at f; cases f; exact Nat.le_add_right ..
      exact ⟨⟨by rw [here]; exact bss laid is u f named least,by rw [here]; exact le_trans low self⟩,by rw [zv],by rw [zv]; exact self⟩
    · have bounds : fin d ≤ s.val ∧ s.val ≤ up (fin d) := by
        rcases place with ⟨zero_,p,le,two⟩|⟨given,low,high⟩
        · exact raised two le (by rw [← dv]; exact start_.2 size zero_)
        · rw [start_.1 (.inr given)]; exact ⟨low,high⟩
      refine ⟨⟨data laid is u ends at_ bounds.1 (le_trans behind bounds.1) fun p mem kind _ => absurd kind (none_ p mem),
        le_trans bounds.2 (up_mono most)⟩,?_⟩
      rcases stop_ with rfl|⟨-,-,-,rfl⟩
      · exact ⟨by rw [zv],by rw [zv]; exact self⟩
      · rw [whole none_]; exact bounds

/-- **The four values that `prepare_globals` takes from `proved`** are the edges that `edges` asks for, up to the rounding of `_end`. `general` are the values
of the code for all other links. -/
theorem proved_split (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image)
    {l : ImageEnds.Image σ} (same : List.Forall₂ Alike l.val image) {relro : Std.U64 × Std.U64}
    (stocked : Stocked image (relro.1.val,relro.2.val)) (some_ : ∃ o ∈ image, code o)
    (writes : ∀ (k : Nat) o, LastData image (relro.1.val,relro.2.val) k → image[k]? = some o → o.flags &&& 1#u64 ≠ 0#u64)
    {b : Option (Seen σ)} (described : ∀ (k : Nat) o, LastData image (relro.1.val,relro.2.val) k → image[k]? = some o →
      Described image (fin o) b) (filled : ∀ s, b = some s → s.size = 0#u64 ∨ s.sh_type = 8#u32) (general : Std.U64 × Std.U64 × Std.U64 × Std.U64) :
    ∃ code_ data_ bss_ end_, bald_layout_symbol_range.edges.proved general l b relro = ok (code_,data_,bss_,end_) ∧ ∀ e : bald_layout_linker_names.ImageEdges,
      e.exec_end = code_ → e.file_backed_end = data_ → e.bss_start = bss_ → e.end.val = (end_.val + 7) / 8 * 8 →
        (∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) ∧ ∀ j top, Split e image j top := by
  obtain ⟨x,run,rest⟩ := stocked_split laid is u same stocked some_ writes described
  exact ⟨_,_,_,_,ImageEnds.proved_exact general run filled,rest⟩

theorem writes_iff (o : Out) : writes o ↔ o.flags &&& 1#u64 ≠ 0#u64 := by
  unfold writes
  rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
  have e : o.flags.val &&& 1 = if o.flags.val.testBit 0 then 1 else 0 := by simpa using Nat.and_two_pow o.flags.val 0
  show _ ↔ ¬ o.flags.val &&& 1 = 0
  rw [e]; cases o.flags.val.testBit 0 <;> simp

/-- `writes` of `proved_split`: after a writable section all are writable, so the last initialized one is if any is. -/
theorem last_written (late : ∀ (i j : Nat) o p, i < j → image[i]? = some o → image[j]? = some p → writes o → writes p)
    (some_ : ∃ o ∈ image, writes o ∧ ¬zero o ∧ ¬protected_ relro o) {k : Nat} {o : Out} (ends : LastData image relro k) (at_ : image[k]? = some o) : o.flags &&& 1#u64 ≠ 0#u64 := by
  rw [← writes_iff]
  obtain ⟨p,mem,w,nz,free⟩ := some_
  obtain ⟨n,f⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_trichotomy n k with l|rfl|g
  · exact late n k p o l f at_ w
  · rw [f] at at_; cases at_; exact w
  · exact absurd (ends.2 n p g f) (not_or.mpr ⟨nz,free⟩)

#print axioms last_written
#print axioms proved_split
#print axioms memory
#print axioms text
#print axioms last_code
#print axioms data
#print axioms stocked_data
#print axioms divides
#print axioms cleared
#print axioms bss
#print axioms edges
#print axioms image_taken
#print axioms code_taken
#print axioms data_taken
#print axioms stocked_split
end EdgeStage
