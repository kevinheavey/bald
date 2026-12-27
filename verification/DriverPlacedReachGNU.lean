import DriverPlacedReach

/-! A sufficient test for an ordinary run of solid output sections.
Check the address recurrence of SystemLink.arrange on the final rows.
This does not assume that every script, TLS template or sealed tail
has this shape. -/
namespace LinkReference.Equivalence.DriverPlacedReach
open SystemLink DriverFieldRange

/-- Independent limits on each output section, including internal
padding and linker-made contents. -/
structure Limit where
  region : Region
  size : Nat
  align : Nat

def charge (page : Nat) (prev : Region) : List Limit → Nat
  | [] => 0
  | c :: cs =>
    (if prev = c.region then 0 else page - 1) + (c.align - 1) + c.size +
      charge page c.region cs

/-- The first row may start at the first LOAD base, with its own region
as predecessor. Stop at an unrounded LOAD end. -/
def Packed (page : Nat) (stop : Nat) (prev : Region) (pos : Nat) :
    List OutputSection → List Limit → Prop
  | [], [] => stop = pos
  | u :: us, c :: cs =>
    u.solid = true ∧ u.region = c.region ∧ u.size ≤ c.size ∧ u.align ≤ c.align ∧
    u.addr = alignUp (if prev = u.region then pos else alignUp pos page) u.align ∧
    Packed page stop u.region (u.addr + u.size) us cs
  | _, _ => False

theorem padding (n a : Nat) : alignUp n a ≤ n + (a - 1) := by
  by_cases h : a = 0
  · simp [h,CoreLink.Layout.alignUp]
  have := CoreLink.Layout.alignUp_lt (n := n) (a := a) (by omega)
  omega

/-- The ordinary (non-erratum) branch of collect uses place. Count
internal padding separately from inter-section and inter-region gaps. -/
def pieceCharge (pieces : List (Nat × Nat)) : Nat :=
  (pieces.map fun p => p.1 + (p.2 - 1)).sum

theorem piecesBound (low : Nat) (pieces : List (Nat × Nat)) :
    CoreLink.Layout.stop low (CoreLink.Layout.place low pieces) ≤ low + pieceCharge pieces := by
  induction pieces generalizing low with
  | nil => simp [CoreLink.Layout.place,CoreLink.Layout.stop,pieceCharge]
  | cons p rest ih =>
    obtain ⟨n,a⟩ := p
    have step (xs : List (Nat × Nat)) :
        CoreLink.Layout.stop low ((alignUp low a,n) :: xs) =
        CoreLink.Layout.stop (alignUp low a + n) xs := by
      cases xs <;> simp [CoreLink.Layout.stop,List.getLast?_cons]
    rw [CoreLink.Layout.place,step]
    apply Nat.le_trans (ih _)
    have := padding low a
    simp only [pieceCharge,List.map_cons,List.sum_cons]
    omega

/-- Input-side size check for one final output section, with any
terminator explicitly charged. Use the actual ordered atom indices. -/
def sizes (p : Plan) (ids : List Nat) : List (Nat × Nat) :=
  ids.map fun i => (p.atoms[i]!.data.size,p.atoms[i]!.data.align)

theorem collected {p : Plan} {u : OutputSection} {ids : List Nat} {extra limit : Nat}
    (valid : ∀ i ∈ ids, i < p.atoms.size)
    (order : u.pieces.toList.map Prod.fst = ids)
    (shape : u.size = CoreLink.Layout.stop 0 (CoreLink.Layout.place 0 (sizes p ids)) + extra)
    (budget : pieceCharge (sizes p ids) + extra ≤ limit) :
    u.size ≤ limit ∧ ∀ piece ∈ u.pieces, piece.1 < p.atoms.size := by
  refine ⟨?_,fun piece mem => valid _ ?_⟩
  · have := piecesBound 0 (sizes p ids)
    omega
  · rw [← order]
    exact List.mem_map.mpr ⟨piece,by simpa using mem,rfl⟩

theorem Packed.bound {page stop prev pos us cs}
    (h : Packed page stop prev pos us cs) : stop ≤ pos + charge page prev cs := by
  induction us generalizing prev pos cs with
  | nil => cases cs <;> simp_all [Packed,charge]
  | cons u us ih =>
    cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      obtain ⟨_,reg,size,al,addr,rest⟩ := h
      have tail := ih rest
      have pad := padding (if prev = u.region then pos else alignUp pos page) u.align
      have gap := padding pos page
      simp only [charge,← reg]
      by_cases same : prev = u.region <;> simp only [same,↓reduceIte] at addr pad ⊢ <;> omega

/-- The list must be a contiguous slice of the final layout. Neither
the region count nor the number of intervening sections is fixed. -/
def Run (x : Image) (a b : Segment) (page : Nat) (prev : Region) (cs : List Limit) : Prop :=
  ∃ before rows after, x.layout.sections.toList = before ++ rows ++ after ∧
    Packed page (b.addr + b.memsz) prev a.addr rows cs

variable {x : Image} {i j : Nat} {r : Reloc} {s : Site} {a b : Segment}
  {page : Nat} {prev : Region} {cs : List Limit}

theorem Run.span (h : Run x a b page prev cs) :
    b.addr + b.memsz ≤ a.addr + charge page prev cs := by
  obtain ⟨_,_,_,_,packed⟩ := h
  exact packed.bound

theorem Placed.fromSections (h : Placed x i j r s a b)
    (order : a.addr + a.memsz ≤ b.addr) (run : Run x a b page prev cs)
    (small : charge page prev cs ≤ 2^31 + r.offset + 4) :
    s.Fits r ∧ ∀ buf : ByteArray, a.offset + a.filesz ≤ buf.size → Written x i r s buf := by
  have fit := h.forward order (by have := run.span; omega)
  exact ⟨fit,h.write fit⟩

/-- Tighten the two-region case. A page-aligned code LOAD can
grow to fill the page without moving the following data LOAD. -/
theorem onePage {base len page : Nat} (aligned : page ∣ base)
    (positive : 0 < len) (room : len ≤ page) :
    alignUp (base + len) page = base + page := by
  have pos : 0 < page := by omega
  have lo := CoreLink.Layout.le_alignUp (base + len) page
  have hi := CoreLink.Layout.alignUp_lt (n := base + len) pos
  have dv := CoreLink.Layout.alignUp_dvd (n := base + len) pos
  have d := Nat.dvd_sub dv aligned
  have eq : alignUp (base + len) page - base = page := by
    have lower := Nat.le_of_dvd (by omega) d
    apply Classical.byContradiction
    intro ne
    have d' := Nat.dvd_sub d (Nat.dvd_refl page)
    have := Nat.le_of_dvd (by omega) d'
    omega
  omega

theorem Placed.withinPage (h : Placed x i j r s a b)
    (aligned : page ∣ a.addr) (room : a.memsz ≤ page)
    (next : b.addr = alignUp (a.addr + a.memsz) page)
    (space : page + b.memsz ≤ 2^31 + r.offset + 4) :
    b.addr = a.addr + page ∧ s.Fits r := by
  have pos : 0 < a.memsz := by
    have := h.mapped
    have := h.room
    omega
  rw [onePage aligned pos room] at next
  exact ⟨next,h.forward (by omega) (by omega)⟩

#print axioms collected
#print axioms Packed.bound
#print axioms Placed.fromSections
#print axioms Placed.withinPage
end LinkReference.Equivalence.DriverPlacedReach
