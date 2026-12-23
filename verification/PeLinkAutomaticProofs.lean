import PeLinkProofs

/-! Data of a DLL that a program uses without `dllimport`. The link gives each
use the address of the import slot. MinGW's startup code then goes through a list
of these fields. The theorems say that afterwards a pointer holds the address of the
data itself, and that nothing else has changed. -/
namespace PeLink.Link
open CoreLink CoreLink.Patch Relr

/-- What `_pei386_runtime_relocator` does to one field: take away the
address of the slot and add what the slot holds, a pointer of `w` bytes. The
function stops the program if the sum does not fit in a narrow field. -/
def Plan.Correction.run (w base : Nat) (mem : Nat → Nat) (c : Plan.Correction) : Nat → Nat :=
  put mem c.field c.width (Reloc.low (8*c.width)
    ((value (Store.read mem c.field c.width) : Int)+value (Store.read mem c.slot w)-(base+c.slot)))

/-- The whole function, which finds the list in memory between two addresses.
None if it stops because it does not know the list's version. -/
def correct (w base start stop : Nat) (mem : Nat → Nat) : Option (Nat → Nat) :=
  (correctionsIn mem start stop).map (·.foldl (Plan.Correction.run w base) mem)

private theorem low_lt (n : Nat) (v : Int) : Reloc.low (8*n) v < 256^n := by
  have pos : (0 : Int) < ((2^(8*n) : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
  have := Int.emod_lt_of_pos v pos
  have := Int.emod_nonneg v (Int.ne_of_gt pos)
  have e : 256^n = 2^(8*n) := by rw [Nat.pow_mul]
  unfold Reloc.low
  omega

/-- Corrections elsewhere leave a range alone. -/
private theorem run_outside {w base c n : Nat} : ∀ {l : List Plan.Correction} {mem : Nat → Nat},
    (∀ e ∈ l, Apart (e.field,e.width) (c,n)) → Store.read (l.foldl (Plan.Correction.run w base) mem) c n = Store.read mem c n
  | [], _, _ => rfl
  | e :: l, mem, h => by
    rw [List.foldl_cons,run_outside fun d hd => h d (List.mem_cons_of_mem _ hd)]
    exact read_outside (h e List.mem_cons_self)

/-- Each correction sees the memory from before all of them. -/
private theorem run_exact {w base : Nat} : ∀ {l : List Plan.Correction} {mem : Nat → Nat},
    (l.map fun c => (c.field,c.width)).Pairwise Apart → (∀ c ∈ l, ∀ d ∈ l, Apart (c.field,c.width) (d.slot,w)) → ∀ c ∈ l,
      value (Store.read (l.foldl (Plan.Correction.run w base) mem) c.field c.width) = Reloc.low (8*c.width)
        ((value (Store.read mem c.field c.width) : Int)+value (Store.read mem c.slot w)-(base+c.slot))
  | e :: l, mem, far, slots, c, hc => by
    have ⟨first,rest⟩ := List.pairwise_cons.mp far
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [run_outside fun d hd => (first _ (List.mem_map_of_mem hd)).symm]
      exact (read_inside ..).trans (Nat.mod_eq_of_lt (low_lt ..))
    · rw [run_exact rest (fun a ha d hd => slots a (List.mem_cons_of_mem _ ha) d (List.mem_cons_of_mem _ hd)) c hc]
      unfold Plan.Correction.run
      rw [read_outside (first _ (List.mem_map_of_mem hc)),
        read_outside (slots e List.mem_cons_self c (List.mem_cons_of_mem _ hc))]

private theorem listed_congr {f g : Nat → Nat} {start stop : Nat} (h : ∀ a, start ≤ a → a < stop → f a = g a) :
    correctionsIn f start stop = correctionsIn g start stop := by
  unfold correctionsIn
  simp only
  split
  · rfl
  · have word : ∀ a, start ≤ a → a+4 ≤ stop → value (Store.read f a 4) = value (Store.read g a 4) := fun a low high =>
      congrArg value (read_congr fun i hi => h _ (by omega) (by omega))
    by_cases bad : stop < start ∨ (stop-start)%12 ≠ 0
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    · rw [word start (by omega) (by omega),word (start+4) (by omega) (by omega),word (start+8) (by omega) (by omega)]
      split
      · rfl
      · congr 1
        apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        rw [word _ (by omega) (by omega),word _ (by omega) (by omega),word _ (by omega) (by omega)]

/-! ## Which fields are corrected -/

private def agrees (d : Reloc.Dialect) (m : Machine) (kind : Nat) : Bool :=
  match correctable m kind, Reloc.entry d m kind with
  | some w, .rule k => k.field.width == w
  | some _, .none => false
  | _, _ => true

private def covers (d : Reloc.Dialect) (m : Machine) (kind : Nat) : Bool :=
  match Reloc.entry d m kind with
  | .rule ⟨.address,.bytes w _⟩ | .rule ⟨.relative _,.bytes w _⟩ => correctable m kind == some w
  | _ => true

private theorem all_agree (d : Reloc.Dialect) (m : Machine) (kind : Nat) : agrees d m kind = true ∧ covers d m kind = true := by
  by_cases low : kind < 21
  · exact (by decide : ∀ d ∈ [Reloc.Dialect.microsoft,.gnu], ∀ m ∈ [Machine.x64,.i386,.arm64], ∀ k < 21,
      agrees d m k = true ∧ covers d m k = true) d (by cases d <;> simp) m (by cases m <;> simp) kind low
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt low)
    cases d <;> cases m <;> exact ⟨rfl,rfl⟩

/-- The runtime can correct every pointer and every distance. -/
private theorem corrects {d : Reloc.Dialect} {m : Machine} {kind w : Nat} {f : Reloc.Formula} {o : Reloc.Fit}
    (h : Reloc.entry d m kind = .rule ⟨f,.bytes w o⟩) (ok : f = .address ∨ ∃ n, f = .relative n) :
    correctable m kind = some w := by
  have same := (all_agree d m kind).2
  unfold covers at same
  rcases ok with rfl | ⟨_,rfl⟩ <;> rw [h] at same <;> exact eq_of_beq same

variable {x : Plan} {b : ByteArray} {v : View} {r : Runtime}

private theorem resolve_kind {p : Part} {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup}
    (hq : q ∈ p.section_.fixups.toList) (s : String) : Reloc.entry x.dialect x.job.target q.kind ≠ .refused s := by
  intro h
  rcases (fields_exact e).2 q hq with e | ⟨_,_,e⟩ <;> simp [Plan.resolve,h] at e

/-- Each use has a correction, for its own field and slot. -/
private theorem correction_found {cs : List Plan.Correction} (e : x.corrections = .ok cs) {p : Part} (hp : p ∈ x.parts.toList)
    (loads : p.section_.discardable = false) {q : Fixup} (hq : q ∈ p.section_.fixups.toList)
    (used : x.resolved.isAutomatic p.piece.1 q.target = true) {w : Nat} (hw : correctable x.job.target q.kind = some w) :
    ∃ c ∈ cs, ∃ t, x.target p q = .ok (some t) ∧ t.absolute = false ∧ t.rva = c.slot ∧ c.field = p.address+q.offset ∧ c.width = w := by
  obtain ⟨all,ok,e⟩ := bind_ok.mp e
  cases e
  obtain ⟨ys,hy,ey⟩ := (mapM_mem ok).2 p hp
  simp only [loads,Bool.false_eq_true,ite_false] at ey
  obtain ⟨zs,hz,ey⟩ := bind_ok.mp ey
  cases ey
  obtain ⟨z,mz,ez⟩ := (mapM_mem hz).2 q hq
  have ez := label_ok ez
  unfold Plan.correction at ez
  simp only [used,ite_true,hw] at ez
  obtain ⟨t,ht,ez⟩ := bind_ok.mp ez
  cases t with
  | none => cases ez
  | some t =>
    obtain ⟨_,ok,ez⟩ := bind_ok.mp ez
    cases ez
    have ok : t.absolute = false ∧ 0 ≤ t.rva := by
      unfold require at ok
      split at ok
      · rename_i h; simpa using h
      · cases ok
    refine ⟨_,List.mem_mergeSort.mpr (List.mem_flatten.mpr ⟨_,hy,List.mem_filterMap.mpr ⟨_,mz,rfl⟩⟩),t,ht,ok.1,?_,rfl,rfl⟩
    simp only
    omega

/-- And each correction is for some use, outside the import tables. -/
private theorem correction_used {cs : List Plan.Correction} (e : x.corrections = .ok cs) {c : Plan.Correction} (hc : c ∈ cs) :
    ∃ p ∈ x.parts.toList, ∃ q ∈ p.section_.fixups.toList, x.resolved.isAutomatic p.piece.1 q.target = true ∧
      correctable x.job.target q.kind = some c.width ∧ c.field = p.address+q.offset ∧ ∃ t, x.target p q = .ok (some t) := by
  obtain ⟨all,ok,e⟩ := bind_ok.mp e
  cases e
  obtain ⟨ys,hy,hc⟩ := List.mem_flatten.mp (List.mem_mergeSort.mp hc)
  obtain ⟨p,hp,ey⟩ := (mapM_mem ok).1 ys hy
  refine ⟨p,hp,?_⟩
  split at ey
  · cases ey; cases hc
  · obtain ⟨zs,hz,ey⟩ := bind_ok.mp ey
    cases ey
    obtain ⟨z,mz,e⟩ := List.mem_filterMap.mp hc
    obtain ⟨q,hq,ez⟩ := (mapM_mem hz).1 z mz
    have ez := label_ok ez
    cases e
    refine ⟨q,hq,?_⟩
    unfold Plan.correction at ez
    split at ez
    · rename_i used
      split at ez
      · split at ez <;> cases ez
      · rename_i w hw
        obtain ⟨t,ht,ez⟩ := bind_ok.mp ez
        cases t with
        | none => cases ez
        | some t =>
          obtain ⟨_,_,ez⟩ := bind_ok.mp ez
          cases ez
          exact ⟨used,hw,rfl,_,ht⟩
    · cases ez

/-! ## The program after startup -/

/-- Memory after the runtime's corrections, compared with memory as the loader left it. -/
structure Started (x : Plan) (v : View) (mem after : Nat → Nat) (at_ : Nat) (found : String → ImportName → Nat) : Prop where
  /-- Each use of imported data changes by the distance from the slot to the data. -/
  uses : ∀ p ∈ x.parts.toList, p.section_.discardable = false → ∀ q ∈ p.section_.fixups.toList,
    x.resolved.isAutomatic p.piece.1 q.target = true → ∀ w, correctable x.job.target q.kind = some w →
      ∃ m ∈ v.imports.toList, m.delayed = false ∧ ∃ s ∈ m.slots.toList, ∃ t, x.target p q = .ok (some t) ∧
        t.absolute = false ∧ t.rva = s.1 ∧
        value (Store.read after (p.address+q.offset) w) = Reloc.low (8*w)
          ((value (Store.read mem (p.address+q.offset) w) : Int)+(found m.library s.2%2^(8*x.job.target.width) : Nat)-(at_+s.1))
  /-- Nothing changes away from those uses. -/
  others : ∀ a n, (∀ p ∈ x.parts.toList, ∀ q ∈ p.section_.fixups.toList, x.resolved.isAutomatic p.piece.1 q.target = true →
    ∀ w, correctable x.job.target q.kind = some w → Apart (p.address+q.offset,w) (a,n)) → Store.read after a n = Store.read mem a n

/-- MinGW's startup code understands the list in an audited image, and
corrects every use of imported data. -/
theorem started (h : Facts x b v r) (at_ : Nat) (found : String → ImportName → Nat) :
    ∃ after, correct x.job.target.width at_ x.list.1 x.list.2 (v.loaded b at_ found) = some after ∧ Started x v (v.loaded b at_ found) after at_ found := by
  obtain ⟨cs,ok⟩ := h.corrected
  obtain ⟨l,hl,same⟩ := ok.listed
  have perm : l.Perm cs := same ▸ (List.mergeSort_perm l _).symm
  have still : correctionsIn (v.loaded b at_ found) x.list.1 x.list.2 = some l := by
    rw [← hl]
    refine listed_congr fun a low high => ?_
    have quiet := untouched (b := b) at_ found (v := v) (c := a) (n := 1) fun w hw => by
      have := ok.quiet.1 w hw
      simp only [Apart] at this ⊢
      omega
    simpa [Mapped.number,Store.read,value] using quiet
  have far : (l.map fun c => (c.field,c.width)).Pairwise Apart :=
    ((Layout.separate_apart ok.apart).2.imp Or.inl).perm (perm.symm.map _) fun h => h.symm
  have slots : ∀ c ∈ l, ∀ d ∈ l, Apart (c.field,c.width) (d.slot,x.job.target.width) := by
    intro c hc d hd
    obtain ⟨p,hp,q,hq,used,wide,at_p,to,hto⟩ := correction_used ok.planned (perm.mem_iff.mp hc)
    obtain ⟨t,ht,isSlots,low,high⟩ := h.slotted _ (ok.filled d (perm.mem_iff.mp hd))
    rw [h.headed.machine] at high
    have differ : p ≠ t := by
      rintro rfl
      rw [ok.slots p hp isSlots q hq] at used
      cases used
    obtain ⟨fs,fields,_,each⟩ := fields_held h hp
    have inside : q.offset+c.width ≤ p.section_.size := by
      have same := (all_agree x.dialect x.job.target q.kind).1
      unfold agrees at same
      rw [wide] at same
      split at same
      · rename_i k e hk
        cases e
        obtain ⟨f,hf,offset,width,_⟩ := relocated fields hq hk hto
        have := (each f hf).1
        rw [offset,width,eq_of_beq same] at this
        exact this
      · cases same
      · rename_i rule none
        have := resolve_kind fields hq
        cases c : Reloc.entry x.dialect x.job.target q.kind with
        | none => exact (none _ rfl c).elim
        | rule k => exact (rule _ _ rfl c).elim
        | refused s => exact absurd c (this s)
    have := (parts_apart h hp ht).resolve_left differ
    simp only [Part.stop] at high
    simp only [Apart]
    omega
  refine ⟨_,by rw [correct,still]; rfl,?_,?_⟩
  · intro p hp loads q hq used w hw
    obtain ⟨c,hc,t,ht,moves,slot,field,rfl⟩ := correction_found ok.planned hp loads hq used hw
    obtain ⟨m,hm,s,hs,e⟩ : ∃ m ∈ v.imports.toList.filter (·.delayed == false), ∃ s ∈ m.slots.toList, s.1 = c.slot := by
      simpa [View.slots] using ok.filled c hc
    obtain ⟨hm,now⟩ := List.mem_filter.mp hm
    have now : m.delayed = false := by simpa using now
    refine ⟨m,hm,now,s,hs,t,ht,moves,by rw [slot,e],?_⟩
    have done := run_exact (w := x.job.target.width) (base := at_) (mem := v.loaded b at_ found) far slots c (perm.mem_iff.mpr hc)
    have holds := import_exact h.sound at_ found hm now hs
    rw [h.headed.machine,e,show 256 = 2^8 from rfl,← Nat.pow_mul] at holds
    rw [holds] at done
    rw [← field,done,e]
  · intro a n apart
    refine run_outside fun c hc => ?_
    obtain ⟨p,hp,q,hq,used,wide,at_p,_⟩ := correction_used ok.planned (perm.mem_iff.mp hc)
    rw [at_p]
    exact apart p hp q hq used _ wide

/-- After startup a pointer to imported data holds the address of the data, plus
the offset that the input asked for. `Started.uses` gives `m` and `s`. -/
theorem automatic_exact {mem after : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    (go : Started x v mem after at_ found) {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false)
    (still : p.isSlots = false) (loads : p.section_.discardable = false) {fs : List Plan.Field} (e : x.fields p = .ok fs)
    {q : Fixup} (hq : q ∈ p.section_.fixups.toList) (used : x.resolved.isAutomatic p.piece.1 q.target = true) {w : Nat}
    (hw : w = x.job.target.width) (hk : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.address,.bytes w .wrap⟩) :
    ∃ m ∈ v.imports.toList, m.delayed = false ∧ ∃ s ∈ m.slots.toList, ∃ t, x.target p q = .ok (some t) ∧ t.rva = s.1 ∧
      ((value (Store.read after (p.address+q.offset) w) : Int)-(found m.library s.2+
        (Reloc.extend (8*w) (Elf.number p.section_.data q.offset w)+q.addend)))%((2^(8*w) : Nat) : Int) = 0 := by
  obtain ⟨m,hm,now,s,hs,t,ht,moves,slot,done⟩ := go.uses p hp loads q hq used w (corrects hk (.inl rfl))
  refine ⟨m,hm,now,s,hs,t,ht,slot,?_⟩
  have before := pointer_exact h hp own still loads e hq hw hk ht moves
  rw [done,← hw]
  have : w = 4 ∨ w = 8 := by rw [hw]; cases x.job.target <;> simp [Machine.width]
  simp only [Reloc.low]
  rcases this with rfl | rfl <;> omega

/-- An instruction that refers to imported data by its distance reaches the data too. -/
theorem automatic_relative_exact {mem after : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    (go : Started x v mem after at_ found) {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false)
    (still : p.isSlots = false) (loads : p.section_.discardable = false) {fs : List Plan.Field} (e : x.fields p = .ok fs)
    {q : Fixup} (hq : q ∈ p.section_.fixups.toList) (used : x.resolved.isAutomatic p.piece.1 q.target = true)
    {n : Nat} {o : Reloc.Fit} (ho : o = .signed ∨ o = .wrap)
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.relative n,.bytes 4 o⟩) :
    ∃ m ∈ v.imports.toList, m.delayed = false ∧ ∃ s ∈ m.slots.toList, ∃ t, x.target p q = .ok (some t) ∧ t.rva = s.1 ∧
      ((at_+(p.address+q.offset)+n : Int)+value (Store.read after (p.address+q.offset) 4)-(found m.library s.2+
        (Reloc.extend 32 (Elf.number p.section_.data q.offset 4)+q.addend)))%2^32 = 0 := by
  obtain ⟨m,hm,now,s,hs,t,ht,_,slot,done⟩ := go.uses p hp loads q hq used 4 (corrects hk (.inr ⟨n,rfl⟩))
  refine ⟨m,hm,now,s,hs,t,ht,slot,?_⟩
  -- A distance has 32 bits, and a slot has at least as many.
  have narrow : ((found m.library s.2%2^(8*x.job.target.width) : Nat) : Int)%2^32 = (found m.library s.2 : Int)%2^32 := by
    have wide : ∀ m : Machine, 8*m.width = 32 ∨ 8*m.width = 64 := by intro m; cases m <;> simp [Machine.width]
    rcases wide x.job.target with e | e <;> rw [e] <;> omega
  rw [done]
  simp only [Reloc.low]
  rcases ho with rfl | rfl
  case inr =>
    have before := relative_wraps h hp own still e hq hk ht
    omega
  have before := relative_exact h hp own still e hq hk ht
  have : ∀ n, Reloc.extend 32 n = n ∨ Reloc.extend 32 n = (n : Int)-2^32 := by intro n; unfold Reloc.extend; split <;> simp
  rcases this (value (Store.read mem (p.address+q.offset) 4)) with e | e <;> rw [e] at before <;> omega

end PeLink.Link
