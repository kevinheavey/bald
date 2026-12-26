import LinkPatchSchedule
import LinkPatchUnion
import LinkLayout
import PatchedLink

/-! Fixed x86-64 fields in the decoded patch program. A FieldWrite is captured as
a copy with no holes. Its payload must match the relocation expression evaluated
at the full link's place, including truncation and byte order. A skipped field
must already read correctly and be disjoint from every destination. -/
namespace PatchField
open LinkPatch LinkLayout Relr.Elf Relr.Store PatchedLink

def covers (j : Nat) (f : Field) := decide (f.file ≤ j ∧ j < f.file + f.width)

/-- The full link's relocation overlay, indexed in section coordinates. -/
def overlay (base : Nat) (fs : List Field) (k : Nat) : Option Nat :=
  (fs.find? (covers (base+k))).bind fun f => f.write.bytes[base+k-f.file]?

theorem support (base : Nat) (fs : List Field) (k : Nat) :
    (overlay base fs k).isSome ↔ ∃ f ∈ fs, f.file ≤ base+k ∧ base+k < f.file+f.width := by
  unfold overlay
  cases h : fs.find? (covers (base+k)) with
  | none =>
    simp only [List.find?_eq_none,covers,decide_eq_true_eq] at h
    exact ⟨by simp,fun ⟨f,m,t⟩ => False.elim (h f m t)⟩
  | some f =>
    have hit := List.find?_some h
    simp only [covers,decide_eq_true_eq] at hit
    refine ⟨fun _ => ⟨f,List.mem_of_find?_eq_some h,hit⟩,fun _ => ?_⟩
    rw [Option.bind_some,List.getElem?_eq_getElem (by rw [Field.length]; omega)]
    rfl

def piece (base : Nat) (raw : List Nat) (fs : List Field) : Piece Nat :=
  ⟨base,raw,base+raw.length,overlay base fs⟩

def windows (base : Nat) (fs : List Field) : List Window :=
  Union.collect (fs.map fun f => ⟨f.file-base,f.file-base+f.width⟩)

/-- For exact-width relocation windows (e.g. PC32 and ABS64), even merged
adjacent windows contain no extra bytes. No equality of raw inputs is needed. -/
theorem steady {base : Nat} {a b : List Nat} {fs : List Field}
    (size : b.length = a.length) (lo : ∀ f ∈ fs, base ≤ f.file) :
    Steady (piece base a fs) (piece base b fs) (fun k => protectedAt (windows base fs) k) := by
  have iff_ (k) : (overlay base fs k).isSome ↔ protectedAt (windows base fs) k := by
    rw [support,windows,Union.exact]
    simp only [protectedAt,List.any_map,List.any_eq_true,Function.comp_apply,decide_eq_true_eq]
    apply exists_congr
    intro f
    exact and_congr_right fun m => by have := lo f m; omega
  refine ⟨rfl,size,rfl,fun k => (iff_ k).mp,fun k hit miss => ?_⟩
  have some_ := (iff_ k).mpr hit
  change overlay base fs k = none at miss
  simp [miss] at some_

def write (f : Field) : Copy := ⟨f.file,f.write.bytes,[]⟩

def matchesField (c : Copy) (f : Field) :=
  c.base == f.file && c.input == f.write.bytes && c.windows.isEmpty

def clearOf (c : Copy) (f : Field) :=
  decide (c.base + c.input.length ≤ f.file ∨ f.file + f.width ≤ c.base)

/-- A check on the decoded operations and predecessor only. Accept any order
and any subset of reusable fields. -/
def check (old : ByteArray) (ops : List Copy) (fs : List Field) :=
  checkFields old.size fs &&
  (ops.all fun c => fs.any (matchesField c)) &&
  fs.all fun f => ops.any (matchesField · f) ||
    (decide (Holds (bytes old) f) && ops.all (clearOf · f))

theorem match_iff (c : Copy) (f : Field) : matchesField c f ↔ c = write f := by
  cases c
  simp [matchesField,write,and_assoc]

variable {old data out : ByteArray} {ops : List Copy} {fs : List Field}

/-- The complete written value and the frame around the actual stores.
In particular, a one-operation plan preserves both neighbours and every
other byte, even inside the same section. -/
theorem exact (r : Parallel.Result old data out ops) (pass : check old ops fs) :
    (∀ f ∈ fs, Holds (bytes out) f) ∧
    ∀ j, (∀ f ∈ fs, write f ∈ ops → j < f.file ∨ f.file+f.width ≤ j) →
      bytes out j = bytes old j := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,match_iff,
    Bool.or_eq_true,decide_eq_true_eq,clearOf] at pass
  refine ⟨fun f m => ?_,fun j away => r.outside j ?_⟩
  · apply List.ext_getElem (by rw [read_length,Field.length])
    intro i hi hj
    rw [read_at]
    rcases pass.2 f m with ⟨c,mem,rfl⟩ | ⟨held,free⟩
    · exact r.byte mem i hj
    · rw [r.outside _ (by
        intro c mem
        have := free c mem
        rw [read_length] at hi
        omega)]
      exact (read_at (bytes old) f.file f.width i (by rwa [← held] at hj)).symm.trans
        (List.getElem_of_eq held _)
  · intro c mem
    obtain ⟨f,m,eq⟩ := pass.1.2 c mem
    subst c
    simpa only [write,Field.length] using away f m mem

end PatchField
