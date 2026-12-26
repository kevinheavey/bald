import DriverExtent
import DriverWritersHeaders

/-! Fresh ELF64 output with symbols and section headers, without SHN_XINDEX.
Compute the split and table offsets as in bald-output and
bald-output-section-headers. Payloads describe whole serialized tables.
Their lengths determine the extent before any writes take place. -/
namespace DriverWriters.Separation
open SystemLink.Stages LinkRoutes

structure Tail where
  symbols : ByteArray
  strings : ByteArray
  names : ByteArray
  sections : ByteArray

namespace Tail
variable (t : Tail)

/-- Relative to symtab_off, which is itself eight-byte aligned. -/
def shoff := (t.symbols.size + t.strings.size + t.names.size + 7) / 8 * 8

def extra (unloaded : Nat) : DriverExtent.ExtraBytes :=
  ⟨unloaded,t.shoff + t.sections.size⟩

/-- The absolute section header offset in the ordinary section-name plan.
The unloaded input length need not be a multiple of eight. -/
theorem absolute (i : LayoutImage) (u : Nat) :
    let base := DriverExtent.base i (t.extra u)
    base + t.shoff = (base + t.symbols.size + t.strings.size + t.names.size + 7) / 8 * 8 := by
  unfold DriverExtent.base shoff
  omega

def pieces (base : Nat) : Pieces :=
  [(base,t.symbols), (base + t.symbols.size,t.strings),
   (base + t.symbols.size + t.strings.size,t.names), (base + t.shoff,t.sections)]

theorem inside {base n unloaded : Nat} (size : n = base + (t.extra unloaded).tail) :
    Plan.Inside base n (t.pieces base) := by
  intro q m
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at m
  simp only [extra,shoff] at size
  rcases m with rfl | rfl | rfl | rfl <;> simp only [shoff] <;> omega

theorem nonempty {base : Nat} (sym : 0 < t.symbols.size) (str : 0 < t.strings.size) :
    (∃ v, (base,v) ∈ stores (t.pieces base)) ∧
    ∃ v, (base + t.symbols.size,v) ∈ stores (t.pieces base) := by
  have first (q : Nat × ByteArray) (mem : q ∈ t.pieces base) (pos : 0 < q.2.size) :
      ∃ v, (q.1,v) ∈ stores (t.pieces base) := by
    have len : 0 < q.2.data.toList.length := by rw [Array.length_toList]; exact pos
    cases h : q.2.data.toList with
    | nil => simp [h] at len
    | cons b bs =>
      refine ⟨b,List.mem_flatMap.mpr ⟨q,mem,?_⟩⟩
      change (q.1,b) ∈ emit q.1 q.2.data.toList
      rw [h]
      exact List.mem_cons_self
  exact ⟨first (base,t.symbols) List.mem_cons_self sym,
    first (base + t.symbols.size,t.strings) (.tail _ List.mem_cons_self) str⟩

/-- Every emitted byte is outside even file-backed zero rooms and the
entire file extent of each nonempty LOAD, including gaps between rooms. -/
theorem unloaded {i : LayoutImage} {rooms : Array LayoutRoom} {u n : Nat} {x}
    (layout : DriverExtent.Checked i rooms)
    (size : DriverExtent.extent i (t.extra u) = some n)
    (mem : x ∈ stores (t.pieces (DriverExtent.base i (t.extra u)))) :
    x.1 < n ∧ 64 + i.table.2 ≤ x.1 ∧
    (∀ h ∈ i.loads, 0 < h.1.filesz → h.1.offset + h.1.filesz ≤ x.1) ∧
    ∀ r a off len, (r,a) ∈ i.solid rooms → i.filed r a = some (off,len) → off + len ≤ x.1 := by
  have b := DriverExtent.bounds layout size
  obtain ⟨lo,hi⟩ := (t.inside (unloaded := u) b.exactSize).bounds mem
  have pad := b.sorted.2.1
  have front := layout.front
  refine ⟨hi,by omega,?_,?_⟩
  · intro h m pos
    have := DriverExtent.load layout.paged m pos
    omega
  · intro r a off len m span
    have := layout.filed m span
    omega

open CoreLink

private theorem run {ps : Pieces} {b : ByteArray} {base : Nat}
    (h : Plan.Inside base b.size ps) : ∃ c, Patch.puts b ps = .ok c := by
  induction ps generalizing b with
  | nil => exact ⟨b,rfl⟩
  | cons q qs ih =>
    have fits := (h q List.mem_cons_self).2
    have one : Patch.put b q.1 q.2 = .ok (q.2.copySlice 0 b q.1 q.2.size) := ite_eq_left fits
    have len := (Patch.put_exact one).1
    obtain ⟨c,rest⟩ := ih (b := q.2.copySlice 0 b q.1 q.2.size) (by
      rw [len]
      exact fun x m => h x (.tail _ m))
    exact ⟨c,by simp only [Patch.puts,List.foldlM_cons,bind_ok]; exact ⟨_,one,rest⟩⟩

/-- On any mapped buffer the LinkRoutes trace really writes each table
and preserves the entire prefix, including the unloaded input. -/
theorem written {i : LayoutImage} {rooms : Array LayoutRoom} {u : Nat} {b : ByteArray}
    (layout : DriverExtent.Checked i rooms)
    (size : DriverExtent.extent i (t.extra u) = some b.size) :
    let base := DriverExtent.base i (t.extra u)
    let out := write b (stores (t.pieces base))
    Patch.puts b (t.pieces base) = .ok out ∧
      (∀ q ∈ t.pieces base, out.extract q.1 (q.1 + q.2.size) = q.2) ∧
      ∀ j < base, out.data[j]? = b.data[j]? := by
  let base := DriverExtent.base i (t.extra u)
  have bound := t.inside (unloaded := u) (DriverExtent.bounds layout size).exactSize
  obtain ⟨c,ok⟩ := run bound
  have ordered : (t.pieces base).Pairwise fun x y => x.1 + x.2.size ≤ y.1 ∨ y.1 + y.2.size ≤ x.1 := by
    simp [pieces,shoff,List.pairwise_cons]
    <;> omega
  obtain ⟨_,arrival,same⟩ := Patch.puts_exact ok ordered
  dsimp only
  rw [(puts ok).1]
  exact ⟨ok,fun q m => (arrival q m).2,fun j lt =>
    same j fun q m => .inl (Nat.lt_of_lt_of_le lt (bound q m).1)⟩

end Tail

/-- A copy or patch belongs to its assigned initialized room. Unloaded
input is limited to file_data_end, excluding the alignment gap. -/
def Placed (p : Plan) (unloaded : Nat) (g : Group) (ps : Pieces) : Prop :=
  ∀ q ∈ ps, (∃ r a, (r,a) ∈ p.image.solid p.rooms ∧ r.zero = false ∧ p.writer r a = g ∧
    a.offset ≤ q.1 ∧ q.1 + q.2.size ≤ a.offset + a.size) ∨
    (g = .inputs ∧ p.image.finish ≤ q.1 ∧ q.1 + q.2.size ≤ p.image.finish + unloaded)

variable {p : Plan} {u : Nat} {t : Tail}

theorem Placed.byte {g ps x} (h : Placed p u g ps) (m : x ∈ stores ps) :
    p.Room g x.1 ∨ g = .inputs ∧ p.image.finish ≤ x.1 ∧ x.1 < p.image.finish + u := by
  obtain ⟨q,mem,lo,hi⟩ := range m
  rcases h q mem with ⟨r,a,mr,z,w,l,b⟩ | ⟨e,l,b⟩
  · exact .inl ⟨r,a,mr,z,w,by omega,by omega⟩
  · exact .inr ⟨e,by omega,by omega⟩

/-- The four room writers, the unloaded tail and the two front headers
in exactly the grouping of Faithful.apart. -/
def jobs (p : Plan) (t : Tail) (inputs dynamic frames notes : Pieces) (elf phdr : ByteArray) :=
  groups ⟨stores inputs,stores notes⟩ (stores dynamic) (stores frames)
    (stores (t.pieces p.base)) (stores [(0,elf),(64,phdr)])

theorem facts {inputs dynamic frames notes : Pieces} {elf phdr : ByteArray}
    (layout : DriverExtent.Checked p.image p.rooms)
    (files : p.image.files p.rooms = true)
    (split : p.base = DriverExtent.base p.image (t.extra u))
    (size : DriverExtent.extent p.image (t.extra u) = some p.size)
    (contents : Placed p u .inputs inputs) (dyn : Placed p u .dynamic dynamic)
    (unwind : Placed p u .frames frames) (note : Placed p u .notes notes)
    (eh : elf.size = 64) (ph : phdr.size = p.image.table.2) :
    p.Facts (jobs p t inputs dynamic frames notes elf phdr) := by
  have b := DriverExtent.bounds layout size
  have pad : p.image.finish + u ≤ p.base := split.symm ▸ b.sorted.2.1
  have sorted : p.front ≤ p.image.finish ∧ p.image.finish ≤ p.base ∧ p.base ≤ p.size :=
    ⟨layout.front,by omega,split.symm ▸ b.sorted.2.2⟩
  have ok : p.Checked := ⟨files,b.roomsFit,sorted⟩
  have tail := t.inside (base := p.base) (n := p.size) (unloaded := u) (by rw [split]; exact b.exactSize)
  have head : Plan.Inside 0 p.front [(0,elf),(64,phdr)] := by
    intro q m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp [Plan.front,eh,ph]
  have fits {g ps} (h : Placed p u g ps) : ∀ x ∈ stores ps, x.1 < p.size := by
    intro x m
    rcases h.byte m with room | other
    · have := Plan.bounds ok room
      omega
    · omega
  have loaded {g ps} (h : Placed p u g ps) (ne : g ≠ .inputs) :
      ∀ x ∈ stores ps, p.Room g x.1 :=
    fun _ m => (h.byte m).resolve_right fun bad => ne bad.1
  refine ⟨ok,?_,?_,preserves_of_mem (loaded dyn (by decide)),preserves_of_mem (loaded unwind (by decide)),
    ?_,fun x m => Plan.bounds ok (loaded note (by decide) x m),
    fun _ m => (tail.bounds m).1,fun _ m => (head.bounds m).2⟩
  · intro g
    cases g with
    | inputs => exact fits contents
    | dynamic => exact fits dyn
    | frames => exact fits unwind
    | notes => exact fits note
    | tables => exact fun _ m => (tail.bounds m).2
    | headers =>
      intro x m
      have := head.bounds (x := x) m
      omega
  · apply preserves_of_mem
    intro x m
    rcases contents.byte m with r | h
    · exact .inl r
    · exact .inr ⟨h.2.1,by omega⟩
  · apply preserves_of_mem
    intro x m
    rcases List.mem_append.mp m with left | hdr
    · rcases List.mem_append.mp left with n | s
      · exact .inr (.inl (loaded note (by decide) x n))
      · exact .inr (.inr (Nat.le_trans sorted.2.1 (tail.bounds s).1))
    · exact .inl (head.bounds hdr).2

#print axioms Tail.absolute
#print axioms Tail.written
#print axioms Tail.unloaded
#print axioms facts
#print axioms Tail.nonempty
end DriverWriters.Separation
