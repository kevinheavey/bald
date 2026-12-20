import RelrElf

/-!
Soundness of the image certificate. Start from PT_LOAD bytes, then
perform real byte reads and replacements in virtual address space.
No read after the initial mapping consults the file or the manifest.
-/
namespace Relr.Elf

open Mixed Store Mapping

def mapped (b : ByteArray) (e : Parsed) : File :=
  fun p => (loadedByte e.segments (bytes b) p).getD 0

def peek (w : Nat) (mem : File) (p : Nat) : Nat := value (read mem p w)

def update (w bias : Nat) (mem : File) (op : Action) : File :=
  let value := (op.explicitValue.getD (peek w mem op.site) + bias) % History.modulus w
  applyWrite mem ⟨op.site, order false (octets w value)⟩

def loaded (b : ByteArray) (e : Parsed) (bias : Nat) (ops : List Action) :=
  ops.foldl (update e.width bias) (mapped b e)

private theorem origin {b : ByteArray} {e : Parsed} (ok : layoutOk e.segments b.size)
    {p : Nat} (found : (field b e p).isSome) :
    peek e.width (mapped b e) p = (field b e p).getD 0 := by
  unfold field word at *
  cases h : mapRange e.segments b.size p e.width with
  | none => simp [h] at found
  | some a =>
    simp only [Option.map_some, Option.getD_some, peek, number]
    apply congrArg value
    apply List.map_congr_left
    intro i hi
    have q := (loaded_range ok h (bytes b) i (List.mem_range.mp hi)).2
    simp only [mapped, q, Option.getD_some]

private theorem placed {fs : List Field} {op : Action} (h : op ∈ expected fs) :
    ∃ f ∈ fs, f.site = op.site ∧ f.kind ≠ .fixed := by
  induction fs with
  | nil => simp [expected] at h
  | cons x xs ih =>
    have tail (k : op ∈ expected xs) : ∃ f ∈ x :: xs, f.site = op.site ∧ f.kind ≠ .fixed := by
      obtain ⟨f, hf, v⟩ := ih k
      exact Exists.intro f (And.intro (List.mem_cons_of_mem x hf) v)
    cases e : x.kind with
    | fixed =>
      simp only [expected, e] at h
      exact tail h
    | explicit =>
      simp only [expected, e, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, by simp, rfl, by simp [e]⟩
      · exact tail h
    | implicit =>
      simp only [expected, e, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, by simp, rfl, by simp [e]⟩
      · exact tail h

def Gap (w p q : Nat) := p + w ≤ q ∨ q + w ≤ p

private theorem apart {w : Nat} {fs : List Field}
    (sep : fs.Pairwise (fun x y => x.site + w ≤ y.site)) {x y : Field}
    (hx : x ∈ fs) (hy : y ∈ fs) (ne : x ≠ y) : Gap w x.site y.site := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hx with rfl | inside <;> rcases List.mem_cons.mp hy with rfl | hy
    · contradiction
    · exact .inl (a y hy)
    · exact .inr (a x inside)
    · exact ih b inside hy

private theorem simulate (w bias : Nat) (fs : List Field)
    (sep : fs.Pairwise (fun x y => x.site + w ≤ y.site))
    (ops : List Action) (valid : ∀ a ∈ ops, a ∈ expected fs)
    (mem : File) (m : History.Memory) (h : ∀ f ∈ fs, peek w mem f.site = m f.site) :
    ∀ f ∈ fs, peek w (ops.foldl (update w bias) mem) f.site = ops.foldl (eval w bias) m f.site := by
  induction ops generalizing m mem with
  | nil => exact h
  | cons a ops ih =>
    obtain ⟨g,hg,gp,_⟩ := placed (valid a (by simp))
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun x hx => valid x (by simp [hx]))
    intro f hf
    by_cases eq : f.site = a.site
    · have init := h f hf
      rw [eq] at init
      rw [eq, eval, ite_eq_left rfl, update, init]
      exact read_word mem a.site w _ false (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    · have gap := apart sep hg hf (by rintro rfl; exact eq gp)
      unfold Gap at gap
      rw [gp] at gap
      rw [eval, ite_eq_right eq, ← h f hf]
      unfold update peek
      rw [read_disjoint _ _ _ _ (by simp only [word_size]; exact gap)]

theorem frame (w bias : Nat) (mem : File) (ops : List Action) (p : Nat)
    (away : ∀ a ∈ ops, p < a.site ∨ a.site + w ≤ p) :
    ops.foldl (update w bias) mem p = mem p := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    rw [List.foldl_cons, ih _ (fun x hx => away x (by simp [hx]))]
    apply unchanged
    simp only [word_size]
    exact away a (by simp)

/-- All target words and the entire surrounding virtual byte image.
Only the actual relocation intervals can change. -/
structure Result (b : ByteArray) (e : Parsed) (fs : List Field) (bias : Nat)
    (ops : List Action) : Prop where
  values : ∀ f ∈ fs, peek e.width (loaded b e bias ops) f.site = intended e.width bias f
  counts : ∀ f ∈ fs, visits ops f.site = if f.kind = .fixed then 0 else 1
  outside : ∀ p, (∀ f ∈ fs, f.kind ≠ .fixed → p < f.site ∨ f.site + e.width ≤ p) →
    loaded b e bias ops p = mapped b e p
  mappedFields : ∀ f ∈ fs, ∃ o, mapRange e.segments b.size f.site e.width = some o ∧
    offsetOf e.segments f.site = some o ∧ o + e.width ≤ b.size
  disjoint : ∀ x ∈ fs, ∀ y ∈ fs, x ≠ y → ∀ i j,
    mapRange e.segments b.size x.site e.width = some i →
    mapRange e.segments b.size y.site e.width = some j → Gap e.width i j

theorem sound (b : ByteArray) (e : Parsed) (fs : List Field) (present strict : Bool)
    (ok : certify b e fs present strict) (bias : Nat) (ops : List Action)
    (perm : ops.Perm e.ops) : Result b e (normalize e.width fs) bias ops := by
  simp only [certify, Bool.and_eq_true] at ok
  have checked := ok.2
  have layout := ok.1.1.1.1.1.2
  have width : 0 < e.width := by
    have hw := ok.1.1.1.1.1.1
    simp at hw
    omega
  have sep := intervals _ _ (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp checked).1).1
  have correct := Mixed.exact _ width _ _ e.ops checked bias ops perm
  have pm := perm.trans (permutation _ _ _ _ checked)
  have valid := fun a (h : a ∈ ops) => pm.mem_iff.mp h
  have sim := simulate e.width bias _ sep ops valid (mapped b e) (fun p => (field b e p).getD 0)
    (fun f hf => origin layout (correct.1 f hf).1)
  constructor
  · intro f hf
    exact (sim f hf).trans (correct.1 f hf).2.2
  · exact fun f hf => (correct.1 f hf).2.1
  · intro p hp
    apply frame
    intro a ha
    obtain ⟨f,hf,eq,act⟩ := placed (valid a ha)
    rw [← eq]
    exact hp f hf act
  · intro f hf
    have mapped := (correct.1 f hf).1
    unfold field word at mapped
    cases h : mapRange e.segments b.size f.site e.width with
    | none => simp [h] at mapped
    | some i => exact ⟨i, rfl, mapRange_sound h⟩
  · intro x hx y hy ne i j hi hj
    exact mapRange_disjoint layout hi hj (apart sep hx hy ne)

private theorem commute_bytes (mem : File) (a b : Write)
    (gap : a.offset + a.bytes.length ≤ b.offset ∨ b.offset + b.bytes.length ≤ a.offset) :
    applyWrite (applyWrite mem a) b = applyWrite (applyWrite mem b) a := by
  funext p
  by_cases inside : b.offset ≤ p ∧ p < b.offset + b.bytes.length
  · rw [unchanged _ a p (by omega), changed _ b p inside, changed _ b p inside]
  · rw [unchanged _ b p (by omega)]
    by_cases hit : a.offset ≤ p ∧ p < a.offset + a.bytes.length
    · rw [changed _ a p hit, changed _ a p hit]
    · rw [unchanged _ a p (by omega), unchanged _ a p (by omega), unchanged _ b p (by omega)]

private theorem commute (w bias : Nat) (mem : File) (x y : Action)
    (gap : Gap w x.site y.site) :
    update w bias (update w bias mem x) y = update w bias (update w bias mem y) x := by
  unfold Gap at gap
  have away (a b : Action) (h : Gap w a.site b.site) :
      peek w (update w bias mem a) b.site = peek w mem b.site := by
    unfold update peek
    rw [read_disjoint _ _ _ _ (by simp only [word_size]; exact h)]
  conv => lhs; rw [update, away x y gap]
  conv => rhs; rw [update, away y x gap.symm]
  apply commute_bytes
  simp only [word_size]
  exact gap

private theorem reorder {w : Nat} (bias : Nat) (fs : List Field)
    (sep : fs.Pairwise (fun x y => x.site + w ≤ y.site))
    {xs ys : List Action} (perm : xs.Perm ys) (valid : ∀ a ∈ xs, a ∈ expected fs)
    (distinct : (xs.map Action.site).Nodup) (mem : File) :
    xs.foldl (update w bias) mem = ys.foldl (update w bias) mem := by
  induction perm generalizing mem with
  | nil => rfl
  | cons x _ ih =>
    exact ih (fun a h => valid a (by simp [h])) (List.nodup_cons.mp distinct).2 (update w bias mem x)
  | swap x y tail =>
    obtain ⟨a, ha, ax, _⟩ := placed (valid x (by simp))
    obtain ⟨b, hb, by', _⟩ := placed (valid y (by simp))
    have diff : b ≠ a := by
      intro eq
      have same := by'.symm.trans (eq ▸ ax : b.site = x.site)
      exact (List.nodup_cons.mp distinct).1 (by simp [same])
    have gap := apart sep hb ha diff
    rw [by', ax] at gap
    simp only [List.foldl_cons, commute w bias mem y x gap]
  | trans p _ ih₁ ih₂ =>
    exact (ih₁ valid distinct mem).trans
      (ih₂ (fun a h => valid a (p.mem_iff.mpr h)) ((p.map Action.site).nodup_iff.mp distinct) mem)

/-- Permuting the physical relocation operations preserves *all* virtual
bytes. This includes partial reads across the edge of a relocated field. -/
theorem byte_order_independent (b : ByteArray) (e : Parsed) (fs : List Field) (present strict : Bool)
    (ok : certify b e fs present strict) (bias : Nat) (ops : List Action)
    (perm : ops.Perm e.ops) : loaded b e bias ops = loaded b e bias e.ops := by
  simp only [certify, Bool.and_eq_true] at ok
  have h := ok.2
  have width : 0 < e.width := by
    have hw := ok.1.1.1.1.1.1
    simp at hw
    omega
  have sep := intervals _ _ (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1
  have pm := perm.trans (permutation _ _ _ _ h)
  exact reorder bias _ sep perm (fun a ha => pm.mem_iff.mp ha)
    ((pm.map Action.site).nodup_iff.mpr (Mixed.unique _ width _ sep)) _

end Relr.Elf
