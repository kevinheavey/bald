import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range

/-! The function index space of a module, as a list, without Rust. -/
namespace WasmFunctionSpace

/-- The linker's own functions, in this order. -/
inductive Own where
  /-- Calls the constructors. -/
  | constructors
  /-- Sets up a thread. -/
  | thread
  /-- Relocates data. -/
  | data
  /-- Fills memory. -/
  | memory
  /-- Relocates globals. -/
  | globals
  /-- Calls the two before it, if a module has both. -/
  | start
  deriving DecidableEq, Repr

inductive Fun where
  | outside (import_ : Nat)
  | own (which : Own)
  /-- Stands for a function that nothing defines. -/
  | missing (n : Nat)
  /-- A function of an object. -/
  | input (object code : Nat)
  deriving DecidableEq, Repr

/-- What precedes the functions of the input. The first `stubs` of these come before the missing ones. -/
structure Before where
  imported : Nat
  constructors : Bool
  thread : Bool
  stubs : Nat
  missing : Nat
  data : Bool
  memory : Bool
  globals : Bool

def one (b : Bool) (x : Own) : List Fun := if b then [.own x] else []
@[simp] theorem one_length (b : Bool) (x : Own) : (one b x).length = b.toNat := by cases b <;> rfl
theorem one_here {b : Bool} (h : b = true) (x : Own) : one b x = [.own x] := by simp [one, h]
theorem mem_one {b : Bool} {x : Own} {f : Fun} : f ∈ one b x ↔ b = true ∧ f = .own x := by cases b <;> simp [one]

namespace Before
variable (p : Before)
def start : Bool := p.globals && p.memory

/-- What the input's functions are numbered from, but for those that adapt signatures. -/
def rest : Nat := p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+p.missing+p.data.toNat+p.memory.toNat+p.globals.toNat+p.start.toNat

/-- The number of the input's function at place `i`. -/
def number (i : Nat) : Nat := if i < p.stubs then p.imported+p.constructors.toNat+p.thread.toNat+i else p.rest+(i-p.stubs)

theorem number_lt {i : Nat} (h : i < p.stubs) : p.number i = p.imported+p.constructors.toNat+p.thread.toNat+i := ite_eq_left h
theorem number_ge {i : Nat} (h : ¬ i < p.stubs) : p.number i = p.rest+(i-p.stubs) := ite_eq_right h

end Before

def input (k : Nat × Nat) : Fun := .input k.1 k.2

/-- **All functions**, by their numbers. `fs` are those of the input. -/
def space (p : Before) (fs : List (Nat × Nat)) : List Fun :=
  (List.range p.imported).map .outside ++ (one p.constructors .constructors ++ (one p.thread .thread ++ ((fs.take p.stubs).map input ++
    ((List.range p.missing).map .missing ++ (one p.data .data ++ (one p.memory .memory ++ (one p.globals .globals ++ (one p.start .start ++
      (fs.drop p.stubs).map input))))))))

variable {p : Before} {fs : List (Nat × Nat)}

theorem at_ {α : Type} {xs a b : List α} {x : α} {n : Nat} (h : xs = a ++ x :: b) (size : n = a.length) : xs[n]? = some x := by
  subst h size; simp

theorem length (few : p.stubs ≤ fs.length) : (space p fs).length = p.rest+(fs.length-p.stubs) := by
  simp [space, Before.rest]; omega

theorem outside_at {i : Nat} (h : i < p.imported) : (space p fs)[i]? = some (.outside i) := by
  unfold space
  rw [List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem missing_at {i : Nat} (few : p.stubs ≤ fs.length) (h : i < p.missing) :
    (space p fs)[p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+i]? = some (.missing i) := by
  unfold space
  have : List.range p.missing = List.range i ++ i :: (List.range (p.missing-i-1)).map (· + (i+1)) := by
    conv_lhs => rw [show p.missing = i+1+(p.missing-i-1) by omega, List.range_add, List.range_succ]
    simp [Nat.add_comm]
  rw [this]
  refine at_ (a := (List.range p.imported).map .outside ++ (one p.constructors .constructors ++ (one p.thread .thread ++ ((fs.take p.stubs).map input ++
    (List.range i).map .missing)))) (by simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]; rfl) ?_
  simp; omega

theorem constructors_at (h : p.constructors = true) : (space p fs)[p.imported]? = some (.own .constructors) := by
  unfold space
  rw [one_here h]
  exact at_ (a := (List.range p.imported).map .outside) rfl (by simp)

theorem thread_at (h : p.thread = true) : (space p fs)[p.imported+p.constructors.toNat]? = some (.own .thread) := by
  unfold space
  rw [one_here h]
  exact at_ (a := (List.range p.imported).map .outside ++ one p.constructors .constructors)
    (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl) (by simp)

/-- What precedes the linker's own functions that are not first. -/
private def front (p : Before) (fs : List (Nat × Nat)) : List Fun :=
  (List.range p.imported).map .outside ++ (one p.constructors .constructors ++ (one p.thread .thread ++ ((fs.take p.stubs).map input ++
    (List.range p.missing).map .missing)))
private theorem front_length (few : p.stubs ≤ fs.length) :
    (front p fs).length = p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+p.missing := by
  simp [front]; omega
private theorem split : space p fs = front p fs ++ (one p.data .data ++ (one p.memory .memory ++ (one p.globals .globals ++ (one p.start .start ++
      (fs.drop p.stubs).map input)))) := by simp only [space, front, List.append_assoc]

theorem data_at (few : p.stubs ≤ fs.length) (h : p.data = true) :
    (space p fs)[p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+p.missing]? = some (.own .data) := by
  rw [split, one_here h]
  exact at_ (a := front p fs) rfl (front_length few).symm

theorem memory_at (few : p.stubs ≤ fs.length) (h : p.memory = true) :
    (space p fs)[p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+p.missing+p.data.toNat]? = some (.own .memory) := by
  rw [split, one_here h]
  exact at_ (a := front p fs ++ one p.data .data) (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl) (by simp [front_length few])

theorem globals_at (few : p.stubs ≤ fs.length) (h : p.globals = true) :
    (space p fs)[p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+p.missing+p.data.toNat+p.memory.toNat]? = some (.own .globals) := by
  rw [split, one_here h]
  exact at_ (a := front p fs ++ (one p.data .data ++ one p.memory .memory)) (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    (by simp [front_length few, Nat.add_assoc])

theorem start_at (few : p.stubs ≤ fs.length) (h : p.start = true) :
    (space p fs)[p.imported+p.constructors.toNat+p.thread.toNat+p.stubs+p.missing+p.data.toNat+p.memory.toNat+p.globals.toNat]? = some (.own .start) := by
  rw [split, one_here h]
  exact at_ (a := front p fs ++ (one p.data .data ++ (one p.memory .memory ++ one p.globals .globals)))
    (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl) (by simp [front_length few, Nat.add_assoc])

/-- The number of each function of the input. -/
theorem input_at {i : Nat} {k : Nat × Nat} (few : p.stubs ≤ fs.length) (h : fs[i]? = some k) : (space p fs)[p.number i]? = some (input k) := by
  unfold Before.number
  split
  next lt =>
    have here : ((fs.take p.stubs).map input)[i]? = some (input k) := by simp [lt, h]
    have size : ((List.range p.imported).map Fun.outside ++ (one p.constructors .constructors ++ one p.thread .thread)).length =
      p.imported+p.constructors.toNat+p.thread.toNat := by simp [Nat.add_assoc]
    rw [show space p fs = ((List.range p.imported).map Fun.outside ++ (one p.constructors .constructors ++ one p.thread .thread)) ++
      ((fs.take p.stubs).map input ++ ((List.range p.missing).map .missing ++ (one p.data .data ++ (one p.memory .memory ++ (one p.globals .globals ++
        (one p.start .start ++ (fs.drop p.stubs).map input)))))) by simp only [space, List.append_assoc]]
    rw [← size, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]
  next ge =>
    have size : (front p fs ++ (one p.data .data ++ (one p.memory .memory ++ (one p.globals .globals ++ one p.start .start)))).length = p.rest := by
      simp [front_length few, Before.rest, Nat.add_assoc]
    rw [show space p fs = (front p fs ++ (one p.data .data ++ (one p.memory .memory ++ (one p.globals .globals ++ one p.start .start)))) ++
      (fs.drop p.stubs).map input by rw [split]; simp only [List.append_assoc]]
    rw [← size, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_drop,
      show p.stubs+(i-p.stubs) = i by omega, h]
    rfl

/-- **No two functions have one number**, and none is there twice. -/
theorem once (h : fs.Nodup) : (space p fs).Nodup := by
  have inj : Function.Injective input := fun a b e => by cases a; cases b; cases e; rfl
  have parts := List.nodup_append.mp (by rw [List.take_append_drop]; exact h : (fs.take p.stubs ++ fs.drop p.stubs).Nodup)
  have own : ∀ b x, (one b x).Nodup := by intro b x; cases b <;> simp [one]
  unfold space
  simp only [List.nodup_append, List.nodup_map_iff inj, own, parts.1, parts.2.1, List.mem_append, List.mem_map, List.mem_range, mem_one, true_and,
    List.nodup_map_iff (fun a b e => by cases e; rfl : Function.Injective Fun.outside),
    List.nodup_map_iff (fun a b e => by cases e; rfl : Function.Injective Fun.missing), List.nodup_range]
  have cut : ∀ a ∈ fs.take p.stubs, ∀ b ∈ fs.drop p.stubs, a ≠ b := parts.2.2
  have apart : ∀ a ∈ fs.take p.stubs, ∀ b ∈ fs.drop p.stubs, input a ≠ input b := fun a ha b hb e => cut a ha b hb (inj e)
  repeat' apply And.intro
  all_goals
    intro a ha b hb e
    subst e
    grind [input]

#print axioms input_at
#print axioms length
#print axioms once
end WasmFunctionSpace
