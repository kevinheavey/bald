import PeLinkTablesRead

/-! Write import thunks, which let code call an imported function as if
it were in the image. -/
namespace PeLink.Tables
open CoreLink Memory

/-- Bytes in a thunk. -/
def _root_.PeLink.Machine.thunkSize : Machine → Nat
  | .i386 | .x64 => 6
  | .arm64 => 12

/-- `adrp xN, target` at `a`. Both addresses are below 2 GiB, so the
distance always fits. -/
def adrp (register a target : Nat) : Nat :=
  let distance := (target/4096+2^21-a/4096)%2^21
  0x90000000+register+distance%4*2^29+distance/4*2^5

def thunkBytes (machine : Machine) (base a slot : Nat) : List UInt8 :=
  match machine with
  | .x64 => leBytes 2 0x25ff ++ leBytes 4 ((slot+2^32-(a+6))%2^32)
  | .i386 => leBytes 2 0x25ff ++ leBytes 4 (base+slot)
  | .arm64 => leBytes 4 (adrp 16 a slot) ++ leBytes 4 (0xf9400210+slot%4096/8*2^10) ++ leBytes 4 0xd61f0200

/-- A jump to the function whose address is in `slot`. On i386 it holds
an absolute address, which `thunkFields` lists. -/
def writeThunk (machine : Machine) (base a slot : Nat) : Result Piece := do
  require (a+machine.thunkSize ≤ 2^31 && slot < 2^31) s!"import thunk at {a} is out of range"
  -- The ARM64 load counts in units of eight bytes.
  require (machine != .arm64 || slot%8 = 0) s!"import slot {slot} is not aligned"
  require (machine != .i386 || base+slot < 2^32) s!"import slot {slot} is out of range"
  require (machine != .arm64 || a%4 = 0) s!"import thunk at {a} is not aligned"
  return .ofList a (thunkBytes machine base a slot)

/-- The fields of a thunk that need a base relocation, with IMAGE_REL_BASED_*. -/
def thunkFields (machine : Machine) (a : Nat) : List (Nat × Nat) :=
  match machine with
  | .i386 => [(a+2,3)]
  | .x64 | .arm64 => []

private theorem adrp_fields {x y : Nat} (hx : x < 4) (hy : y < 2^19) :
    (0x90000000+16+x*2^29+y*2^5)%32 = 16 ∧ (0x90000000+16+x*2^29+y*2^5)/2^24 = 144+32*x
    ∧ (0x90000000+16+x*2^29+y*2^5)/2^29%4 = x ∧ (0x90000000+16+x*2^29+y*2^5)/2^31 = 1
    ∧ (0x90000000+16+x*2^29+y*2^5)/2^5%2^19 = y := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem ldr_fields {y : Nat} (hy : y < 512) :
    (0xf9400210+y*2^10)%2^10 = 0x210 ∧ (0xf9400210+y*2^10)/2^22 = 0x3e5
    ∧ (0xf9400210+y*2^10)/2^10%4096 = y := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem adrp_page {a slot : Nat} (ha : a < 2^31) (hs : slot < 2^31) (aligned : slot%8 = 0) :
    (a/4096+(slot/4096+2^21-a/4096)%2^21)%2^21*4096+slot%4096/8*8 = slot := by omega

private theorem read_arm64 {m : Memory} {base a word load x y z : Nat}
    (e0 : m.number a 4 = .ok word) (e1 : m.number (a+4) 4 = .ok load)
    (e2 : m.number (a+8) 4 = .ok 0xd61f0200)
    (f : word%32 = 16 ∧ word/2^24 = 144+32*x ∧ word/2^29%4 = x ∧ word/2^31 = 1 ∧ word/2^5%2^19 = y)
    (g : load%2^10 = 0x210 ∧ load/2^22 = 0x3e5 ∧ load/2^10%4096 = z) :
    m.thunk .arm64 base a = .ok ((a/4096+(x+y*4))%2^21*4096+z*8) := by
  have ⟨f0,f1,f2,f3,f4⟩ := f
  have ⟨g0,g1,g2⟩ := g
  have c0 : (decide (word%32 = 16) && decide (word/2^24%32 = 16) && decide (word/2^31 = 1)) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
  have c1 : (decide (load%2^10 = 0x210) && decide (load/2^22 = 0x3e5)) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
  simp only [thunk,e0,e1,e2,c0,c1,f2,f4,g2,require,bind,Except.bind,pure,Except.pure,
    decide_true,ite_true]

/-- Reading a written thunk gives back its slot. -/
theorem read_thunk {machine : Machine} {base a slot : Nat} {p : Piece} {m : Memory}
    (ok : writeThunk machine base a slot = .ok p) (h : p.In m) :
    m.thunk machine base a = .ok slot := by
  simp only [writeThunk,bind,Except.bind] at ok
  split at ok
  · cases ok
  rename_i range
  split at ok
  · cases ok
  rename_i aligned
  split at ok
  · cases ok
  rename_i absolute
  split at ok
  · cases ok
  cases ok
  have range := require_ok.mp range
  have aligned := require_ok.mp aligned
  have absolute := require_ok.mp absolute
  simp only [Bool.and_eq_true,decide_eq_true_eq] at range
  have h := Piece.ofList_in.mp h
  cases machine with
  | x64 =>
    simp only [thunkBytes,holds_append,leBytes_length] at h
    have e0 := number_leBytes h.1 (by decide)
    have e1 := number_leBytes h.2 (by omega)
    simp only [Machine.thunkSize] at range
    simp only [thunk,e0,e1,require,bind,Except.bind,pure,Except.pure,decide_true,ite_true]
    congr 1; omega
  | i386 =>
    simp at absolute
    simp only [thunkBytes,holds_append,leBytes_length] at h
    have e0 := number_leBytes h.1 (by decide)
    have e1 := number_leBytes h.2 (by omega)
    simp [thunk,pointer,e0,e1,require,bind,Except.bind,pure,Except.pure]
  | arm64 =>
    simp only [Machine.thunkSize] at range
    simp at aligned
    have page := adrp_page (a := a) (by omega) range.2 aligned
    simp only [thunkBytes,adrp,holds_append,List.length_append,leBytes_length] at h
    have small : (slot/4096+2^21-a/4096)%2^21 < 2^21 := Nat.mod_lt _ (by decide)
    generalize (slot/4096+2^21-a/4096)%2^21 = d at h page small
    have both : d%4+d/4*4 = d := by omega
    rw [read_arm64 (number_leBytes h.1.1 (by omega)) (number_leBytes h.1.2 (by omega)) (number_leBytes h.2 (by decide))
      (adrp_fields (by omega) (by omega)) (ldr_fields (by omega)),both,page]

end PeLink.Tables
