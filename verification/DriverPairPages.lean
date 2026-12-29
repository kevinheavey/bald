import DriverImageStepped
import DriverImagePages
import DynPlace
import LinkReferenceSpec

/-! The stripped GNU pair. Keep the assigned segment type abstract as in
DriverImageStepped. The span equation is DriverPcWritable.Pass.shape,
before translating the segments into program headers. -/
namespace LinkReference.Equivalence.DriverPairPages
open SystemLink.Meaning
open Relr.Dynamic.Place (valid)

/-- The projections of an assigned segment, before erasing its section
indices. Use DriverPcWritable.span ∘ DefaultCalls.mapped for span and
Addresses.start for offset. The latter is the native offset for Filed
segments. No assumption about physical address linearity is needed. -/
structure Fields (α : Type) where
  span : α → Nat × Nat × Nat
  raw : α → Nat
  offset : α → Nat
  vaddr : α → Nat
  filesz : α → Nat
  memsz : α → Nat
  paddr : α → Nat

variable {α : Type} {gs : List α} {d : Fields α}

/-- Addresses.program at the fixed load page, including Addresses.step's
fallback for empty segments. Flags are read from the assigned span. -/
def Fields.program (d : Fields α) (g : α) : Program :=
  ⟨⟨1,d.offset g,d.vaddr g,d.filesz g,d.memsz g⟩,(d.span g).2.2,
    if d.filesz g = 0 ∧ ¬max 4096 (d.raw g) ∣ d.vaddr g then 4096 else max 4096 (d.raw g),
    d.paddr g⟩

/-- Project the very flags carried through pruning and assignment, including
the separate header segment whose range of section indices is empty. -/
theorem permissions
    (shape : gs.map d.span = [(1,0,4),(0,0,5),(1,2,6)]) :
    (gs.map d.program).map (·.flags) = [4,5,6] := by
  have flags := congrArg (List.map (fun t : Nat × Nat × Nat => t.2.2)) shape
  rw [List.map_map] at flags ⊢
  exact flags

/-- With the complete GNU writer table, even the count, TLS absence and
ordered readback can be recovered together. Only GNU_STACK is extra. -/
theorem table {b : ByteArray} {stack : Program}
    (shape : gs.map d.span = [(1,0,4),(0,0,5),(1,2,6)])
    (kind : stack.segment.kind = 0x6474e551)
    (rows : loads b = gs.map d.program ++ [stack]) :
    Relr.Elf.number b 56 2 = 4 ∧ Tls.Audit.headerRows b = [] ∧
      (loads b).filter (·.segment.kind == 1) = gs.map d.program := by
  have three : gs.length = 3 := by simpa using congrArg List.length shape
  have allLoads : ∀ h ∈ gs.map d.program, h.segment.kind = 1 := by
    rw [List.forall_mem_map]
    exact fun _ _ => rfl
  refine ⟨?_,?_,?_⟩
  · simpa [loads,three] using congrArg List.length rows
  · have none := List.filter_eq_nil_iff.mpr (show ∀ h ∈ gs.map d.program,
        ¬ (h.segment.kind == 7) = true from fun h m => by rw [allLoads h m]; decide)
    simp [Tls.Audit.headerRows,rows,List.filter_append,none,kind]
  · have all_ := List.filter_eq_self.mpr (show ∀ h ∈ gs.map d.program,
        (h.segment.kind == 1) = true from fun h m => beq_iff_eq.mpr (allLoads h m))
    simp [rows,List.filter_append,all_,kind]

/-- Sited.order allows a shared page when permissions agree. The three
different classes in the assigned vector rule out that alternative, even
for the non-adjacent pair. No separate Alone.pages premise is needed. -/
theorem separated {ps : List Program}
    (kinds : ∀ h ∈ ps, h.segment.kind = 1)
    (perm : ps.map (·.flags) = [4,5,6]) (order : ps.Pairwise NextLoad) :
    ps.Pairwise DriverImagePages.Before := by
  have different : ps.Pairwise (fun h k => h.flags ≠ k.flags) := by
    have nodup : (ps.map Program.flags).Nodup := by rw [perm]; decide
    exact List.pairwise_map.mp nodup
  refine (order.and different).imp_of_mem fun {h k} mh mk pair => ?_
  have gap := (pair.1 (kinds h mh) (kinds k mk)).1.resolve_right (fun e => pair.2 e.1)
  unfold up at gap
  rw [DriverImagePages.Before,DriverImagePages.boundary_iff]
  simp only [SystemLink.alignUp,show (4096 : Nat) ≠ 0 by decide,ite_false]
  rw [Nat.add_sub_assoc (by decide : 1 ≤ 4096)]
  exact Nat.mul_le_mul_right 4096 ((Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr gap)

/-- Assigned.each supplies Filed on each retained segment. This also
covers zero raw alignment on the segment reserved for the headers. -/
theorem alignment {a : Nat} (good : a = 0 ∨ valid a = true) :
    let n := max 4096 a
    n &&& (n-1) = 0 ∧ 4096 ∣ n := by
  intro n
  have floor : 4096 ≤ n := Nat.le_max_left ..
  have mask : n &&& (n-1) = 0 := by
    by_cases small : a ≤ 4096
    · rw [show n = 4096 from Nat.max_eq_left small]
      decide
    rw [show n = a from Nat.max_eq_right (by omega)]
    apply (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega : a ≠ 0)).mpr
    exact ⟨a.log2,eq_of_beq ((Bool.and_eq_true ..).mp (good.resolve_left (by omega))).1⟩
  exact ⟨mask,Nat.dvd_of_mod_eq_zero (DriverImageStepped.alignment floor mask).1⟩

/-- Use Pass.shape and Pass.placed.each on a.segments.val. By List.map_map,
the rows of (placedAt seed o ys a finish).loads are gs.map d.program.
Sited supplies full alignment congruence, the address bound and order.
Use read.headers, read.kind, read.table.tls and read.table.loaded from
DriverProductionHeaders.Readback plus the emitted count, or use table
above for the last three table facts. -/
theorem ofPass {b : ByteArray}
    (shape : gs.map d.span = [(1,0,4),(0,0,5),(1,2,6)])
    (filed : ∀ g ∈ gs, 0 < d.filesz g ∧ (d.raw g = 0 ∨ valid (d.raw g) = true))
    (same : ∀ h ∈ gs.map d.program,
      h.segment.offset % max 1 h.align = h.segment.vaddr % max 1 h.align)
    (low : ∀ h ∈ gs.map d.program, h.segment.vaddr + h.segment.memsz < 2^47)
    (order : (gs.map d.program).Pairwise NextLoad)
    (headers : DriverOpenStatic.Headers b) (fixed : Relr.Elf.number b 16 2 = 2)
    (four : Relr.Elf.number b 56 2 = 4) (tls : Tls.Audit.headerRows b = [])
    (loaded : (loads b).filter (·.segment.kind == 1) = gs.map d.program)
    (p : Selection) (w : Places) {point : Nat} (empty : w.startup = some (point,point)) :
    DriverProtectPair.wx (DriverLoadAlign.rows b) = true ∧
    ∀ f, File.open b w.startup = .ok f →
      (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = true := by
  have perm := permissions shape
  have alone := separated (by
    rw [List.forall_mem_map]
    exact fun _ _ => rfl) perm order
  have bits (h) (m : h ∈ gs.map d.program) :
      h.align &&& (h.align-1) = 0 ∧ 4096 ∣ max 1 h.align := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp m
    obtain ⟨pos,good⟩ := filed g hg
    simp only [Fields.program]
    rw [ite_eq_right (fun e => Nat.ne_of_gt pos e.1),
      Nat.max_eq_right (by omega : 1 ≤ max 4096 (d.raw g))]
    exact alignment good
  have page (h) (m : h ∈ gs.map d.program) :
      h.segment.offset % 4096 = h.segment.vaddr % 4096 := by
    have dvd := (bits h m).2
    rw [← Nat.mod_mod_of_dvd _ dvd,same h m,Nat.mod_mod_of_dvd _ dvd]
  refine ⟨DriverImagePages.permissions headers loaded perm alone,?_⟩
  intro f opened
  refine ⟨DriverImageStepped.ordered gs d.program d.raw (fun _ => rfl) headers fixed tls loaded
    (fun h m => (bits h m).1) same p w opened,?_⟩
  rw [empty] at opened
  exact DriverImagePages.pages headers four loaded perm page low alone opened p w

#print axioms permissions
#print axioms table
#print axioms separated
#print axioms alignment
#print axioms ofPass
end LinkReference.Equivalence.DriverPairPages
