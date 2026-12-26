import SystemLinkMeaning
import SystemLinkImage

/-! Boundary symbols for a static layout. The section bounds come from
packing and the same two maxima as Image.boundary. No entry or custom
section-range lookup is involved. -/
namespace DriverBssEdges
open SystemLink SystemLink.Meaning

def splitName (n : String) : Prop := n = "_edata" ∨ n = "edata" ∨ n = "__bss_start"
def endName (n : String) : Prop := n = "_end" ∨ n = "end"

def limit (l : Layout) (p : OutputSection → Bool) : Nat :=
  (l.sections.filter p).foldl (fun n s => max n (s.addr+s.size)) l.base

variable {l : Layout} {c : Case} {s : OutputSection} {p : OutputSection → Bool}

theorem limit_le {a : Nat} : limit l p ≤ a ↔ l.base ≤ a ∧
    ∀ t ∈ l.sections, p t = true → t.addr+t.size ≤ a := by
  unfold limit
  rw [← Array.foldl_toList,Array.toList_filter]
  suffices ∀ (xs : List OutputSection) (b : Nat),
      xs.foldl (fun n t => max n (t.addr+t.size)) b ≤ a ↔
        b ≤ a ∧ ∀ t ∈ xs, t.addr+t.size ≤ a by
    simp [this]
  intro xs
  induction xs with
  | nil => simp
  | cons t ts ih =>
    have step (u v : Nat) : max u v ≤ a ↔ u ≤ a ∧ v ≤ a := by omega
    simp [ih,step,and_assoc]

theorem member_le (mem : s ∈ l.sections) (yes : p s = true) :
    s.addr+s.size ≤ limit l p :=
  (limit_le.mp (Nat.le_refl (limit l p))).2 s mem yes

/-- An input occupies a piece of the indicated output, with the same
storage class. -/
structure Piece (d : Contribution) (i a : Nat) (s : OutputSection) (off : Nat) : Prop where
  listed : (i,off) ∈ s.pieces
  address : a = s.addr+off
  fits : off+d.size ≤ s.size
  zero : s.zero = d.zero
  tls : s.tls = d.tls

/-- Walk the solid sections in placement order. Padding is allowed.
After the first NOBITS section only zero storage may follow. -/
inductive Run : Nat → List OutputSection → Prop where
  | nil {pos} : Run pos []
  | cons {pos : Nat} {s : OutputSection} {rest : List OutputSection} (aligned : pos ≤ s.addr)
      (tail : s.zero = true → ∀ t ∈ rest, t.zero = true)
      (next : Run (s.addr+s.size) rest) : Run pos (s::rest)

theorem Run.order {pos xs} (run : Run pos xs) {z : OutputSection}
    (mem : z ∈ xs) (zero : z.zero = true) :
    pos ≤ z.addr ∧ ∀ t ∈ xs, t.zero = false → t.addr+t.size ≤ z.addr := by
  induction run with
  | nil => simp at mem
  | @cons pos s rest aligned tail _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · refine ⟨aligned,?_⟩
      intro t mt stored_
      rcases List.mem_cons.mp mt with rfl|after
      · simp [zero] at stored_
      · simp [tail zero t after] at stored_
    · obtain ⟨bound,others⟩ := ih later
      refine ⟨by omega,?_⟩
      intro t mt stored_
      rcases List.mem_cons.mp mt with rfl|after
      · exact bound
      · exact others t after stored_

/-- Independent of the edge map. Stored output may be separated from
BSS by alignment padding. Zero-sized and split inputs need no piece. -/
structure Packed (c : Case) (l : Layout) : Prop where
  pieces : ∀ i a, (i,a) ∈ c.present → (c.data i).size ≠ 0 → Case.whole (c.data i) = true →
    ∃ s ∈ l.sections, ∃ off, Piece (c.data i) i a s off
  run : Run l.base (l.sections.toList.filter (·.solid))

def stored (d : Contribution) : Bool :=
  d.writes && !d.zero && !d.tls && d.flags &&& 0x10000000 == 0

def bss (d : Contribution) : Bool :=
  d.writes && d.zero && !d.tls && outputName d.name == ".bss"

theorem bounds (h : Packed c l) {i a : Nat} (mem : (i,a) ∈ c.present)
    (nz : (c.data i).size ≠ 0) (whole : Case.whole (c.data i) = true) :
    (stored (c.data i) = true → a+(c.data i).size ≤ limit l (!·.zero)) ∧
    (bss (c.data i) = true → limit l (!·.zero) ≤ a) ∧
    ((!((c.data i).zero && (c.data i).tls)) = true → a+(c.data i).size ≤ limit l (·.solid)) := by
  obtain ⟨t,mt,off,q⟩ := h.pieces i a mem nz whole
  have fits : a+(c.data i).size ≤ t.addr+t.size := by
    rw [q.address,Nat.add_assoc]
    exact Nat.add_le_add_left q.fits _
  refine ⟨fun yes => Nat.le_trans fits (member_le mt ?_),fun yes => ?_,fun yes => Nat.le_trans fits (member_le mt ?_)⟩
  · simp only [stored,Bool.and_eq_true,Bool.not_eq_true'] at yes
    simp [q.zero,yes.1.1.2]
  · simp only [bss,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at yes
    have solid : t.solid = true := by simp [OutputSection.solid,q.tls,yes.1.2]
    have ord := h.run.order (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr mt,solid⟩)
      (q.zero.trans yes.1.1.2)
    rw [q.address]
    apply Nat.le_trans _ (Nat.le_add_right t.addr off)
    refine limit_le.mpr ⟨ord.1,?_⟩
    intro u mu hu
    have file : u.zero = false := by simpa using hu
    exact ord.2 u (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr mu,
      by simp [OutputSection.solid,file]⟩) file
  · simpa only [OutputSection.solid,q.zero,q.tls,Bool.and_comm] using yes

private theorem check {before after : Contribution → Bool} {a : Nat}
    (ok : ∀ i b, (i,b) ∈ c.present → (c.data i).size ≠ 0 → Case.whole (c.data i) = true →
      (before (c.data i) = true → b+(c.data i).size ≤ a) ∧
      (after (c.data i) = true → a ≤ b)) :
    (c.present.all fun (i,b) => let d := c.data i
      d.size == 0 || !Case.whole d || (!before d || decide (b+d.size ≤ a)) &&
        (!after d || decide (a ≤ b))) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,b⟩ mem
  by_cases nz : (c.data i).size = 0
  · simp [nz]
  by_cases w : Case.whole (c.data i) = true
  · obtain ⟨lo,hi⟩ := ok i b mem nz w
    cases h₁ : before (c.data i) <;> cases h₂ : after (c.data i) <;>
      simp [h₁,h₂] at lo hi ⊢ <;> simp [*]
  · simp [w]

/-- A partial map may carry any subset of the five aliases. -/
theorem edges (h : Packed c l) (names : ∀ n a, c.places.edge[n]? = some a →
    (splitName n ∧ a = limit l (!·.zero)) ∨ (endName n ∧ a = limit l (·.solid))) :
    c.edges = true := by
  unfold Case.edges
  apply List.all_eq_true.mpr
  rintro ⟨n,a⟩ mem
  rcases names n a (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem) with
    ⟨which,rfl⟩ | ⟨which,rfl⟩
  · have valid := check (c := c) (before := stored) (after := bss) (a := limit l (!·.zero))
      fun _ _ mb nz w => ⟨(bounds h mb nz w).1,(bounds h mb nz w).2.1⟩
    rcases which with rfl|rfl|rfl <;> exact valid
  · have valid := check (c := c) (before := fun d => !(d.zero && d.tls))
      (after := fun _ => false) (a := limit l (·.solid))
      fun _ _ mb nz w => ⟨(bounds h mb nz w).2.2,by simp⟩
    rcases which with rfl|rfl <;> exact valid

/-- Use the linker's own symbol computation when no script overrides
the requested names. -/
theorem image_edges (x : Image) (h : Packed c x.layout)
    (names : ∀ n a, c.places.edge[n]? = some a →
      (splitName n ∨ endName n) ∧ x.layout.defined[n]? = none ∧ a = x.boundary n) :
    c.edges = true := by
  apply edges h
  intro n a ha
  obtain ⟨which,free,rfl⟩ := names n a ha
  rcases which with splitName' | endName'
  · refine .inl ⟨splitName',?_⟩
    rcases splitName' with rfl|rfl|rfl <;> simp only [Image.boundary,free] <;> rfl
  · refine .inr ⟨endName',?_⟩
    rcases endName' with rfl|rfl <;> simp only [Image.boundary,free] <;> rfl

#print axioms bounds
#print axioms edges
#print axioms image_edges
end DriverBssEdges
