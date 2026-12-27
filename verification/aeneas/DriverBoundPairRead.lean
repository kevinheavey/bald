import DriverBindTablesRows
import DriverReadJoinControls

/-! The two GNU invocations read the same symbol tables. Only section 1
is the home of a definition. The zero-size NOBITS entries are not homes. -/
namespace LinkReference.Equivalence.DriverBoundPair
open DriverPositiveExample.PC (files first)
open LinkShared (second)
open LinkObjects Relr.Elf.Objects
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def paths := ["a.o","b.o"]
def reg := [first,second]
def options := (DriverStripParity.state false paths).job.options

theorem diskBytes : paths.mapM files.read = some reg := rfl

theorem sameOptions (strip : Bool) :
    (DriverStripParity.state strip paths).job.options = options ∧ options.definitions = [] :=
  ⟨rfl,rfl⟩

def entry : Relr.Elf.Objects.Symbol := ⟨[95,115,116,97,114,116],1,16,0,0,0⟩
def provider : Relr.Elf.Objects.Symbol := ⟨[102],1,16,0,0,0⟩
def demand : Relr.Elf.Objects.Symbol := {provider with sect := 0}
def zero : Relr.Elf.Objects.Symbol := ⟨[],0,0,0,0,0⟩

private def check (b : ByteArray) (rows : List Relr.Elf.Objects.Symbol) (k : Nat) : Bool :=
  match readInfoAs 8 1 b with
  | .error _ => false
  | .ok f =>
    f.symbols.toList == rows &&
    (f.sections[1]?.any fun s => decide (s.flags &&& 2 ≠ 0 ∧ s.kind ≠ 7 ∧ s.size ≠ 0)) &&
    (f.sections[k]?.any fun s => decide (s.kind = 8 ∧ s.size = 0))

structure Read (b : ByteArray) (rows : List Relr.Elf.Objects.Symbol) (k : Nat) (f : FileInfo) : Prop where
  read : readInfoAs 8 1 b = .ok f
  symbols : f.symbols.toList = rows
  text : ∃ s, f.sections[1]? = some s ∧ BindLeaves.Ordinary s
  bss : ∃ s, f.sections[k]? = some s ∧ s.kind = 8 ∧ s.size = 0

private theorem readChecked {b rows k} (h : check b rows k = true) : ∃ f, Read b rows k f := by
  unfold check at h
  split at h
  · contradiction
  · rename_i f ok
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨f,ok,h.1.1,?_,?_⟩
    · have a := h.1.2
      cases e : f.sections[1]? with
      | none => simp [e] at a
      | some s =>
        obtain ⟨alloc,data,size⟩ : s.flags &&& 2 ≠ 0 ∧ s.kind ≠ 7 ∧ s.size ≠ 0 := by simpa [e] using a
        exact ⟨s,rfl,alloc,data,size⟩
    · have a := h.2
      cases e : f.sections[k]? with
      | none => simp [e] at a
      | some s => exact ⟨s,rfl,by simpa [e] using a⟩

theorem caller : ∃ f, Read first [zero,entry,demand] 4 f := readChecked (by decide +kernel)
theorem callee : ∃ f, Read second [zero,provider] 3 f := readChecked (by decide +kernel)

theorem homes : ∀ b ∈ reg, ∀ f, readInfoAs 8 1 b = .ok f →
    ∀ (n : Nat) x, f.symbols[n]? = some x → x.sect ≠ 0 → x.sect < 2^32 →
      ∃ s, f.sections[x.sect]? = some s ∧ BindLeaves.Ordinary s := by
  intro b mem f read n x row nz _
  have m := Array.mem_toList_iff.mpr (Array.mem_of_getElem? row)
  simp [reg] at mem
  rcases mem with rfl | rfl
  · obtain ⟨g,h⟩ := caller
    cases Except.ok.inj (read.symm.trans h.read)
    rw [h.symbols] at m
    simp at m
    rcases m with rfl | rfl | rfl
    · exact (nz rfl).elim
    · exact h.text
    · exact (nz rfl).elim
  · obtain ⟨g,h⟩ := callee
    cases Except.ok.inj (read.symm.trans h.read)
    rw [h.symbols] at m
    simp at m
    rcases m with rfl | rfl
    · exact (nz rfl).elim
    · exact h.text

#print axioms diskBytes
#print axioms sameOptions
#print axioms caller
#print axioms callee
#print axioms homes
end LinkReference.Equivalence.DriverBoundPair
