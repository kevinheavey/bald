/-! Successful GNU layout, projected to the fields relevant to frame
collection. The MIR check in DriverFrameChoiceMir covers the frame forks.
Earlier exits and the results of allocating output sections and merge
maps are parameters. No placement target or frame bit is supplied. -/
namespace DriverFrameChoice

abbrev Bytes := List Nat
def ascii (s : String) := s.toList.map Char.toNat

def frame (name : Bytes) : Bool :=
  name == ascii ".eh_frame" || (ascii ".eh_frame.").isPrefixOf name

/-- The earlier decisions of the serial classifier or Walk::decide.
A rejected or masked input is omitted. Property and architecture
attributes go to side lists and do not place any bytes here. -/
structure Guards where
  named : Bool
  omitted : Bool
  merge : Bool
  property : Bool
  attributes : Bool
  debugSuffix : Option Bytes

inductive Choice where
  | skip | merge | property | attributes | unwind | place
  deriving DecidableEq, Repr

def inName (g : Guards) (raw : Bytes) : Bytes :=
  match g.debugSuffix with
  | some suffix => ascii ".debug_" ++ suffix
  | none => raw

def classify (g : Guards) (raw : Bytes) : Choice :=
  if !g.named || g.omitted then .skip
  else if g.merge then .merge
  else if g.property then .property
  else if g.attributes then .attributes
  else if frame (inName g raw) then .unwind else .place

theorem unwind_iff (g : Guards) (raw : Bytes) :
    classify g raw = .unwind ↔ g.named = true ∧ g.omitted = false ∧ g.merge = false ∧
      g.property = false ∧ g.attributes = false ∧ g.debugSuffix = none ∧ frame raw = true := by
  have debug (s : Bytes) : frame (ascii ".debug_" ++ s) = false := by rfl
  unfold classify
  cases h : g.debugSuffix <;> simp only [inName,h,debug] <;> grind

/-- Identifiers at a successful sink. The file-local packed merge ID
has already been mapped to the global one. -/
structure Allocation where
  mergeId : Fin (2^32)
  output : Fin (2^32 - 3)
  offset : Nat

structure Row where
  target : Nat
  offset : Nat
  deriving DecidableEq, Repr

def dropped : Row := ⟨0,0⟩

def write (a : Allocation) : Choice → Row
  | .merge => ⟨2,a.mergeId.val⟩
  | .unwind => ⟨1,0⟩
  | .place => ⟨2^32 - 1 - a.output.val,a.offset⟩
  | _ => dropped

/-- Numeric premises of Route.dropped, merge_exact and output_exact.
The merge offset must fit the ID even if the tag is correct. -/
def Decodes (row : Row) : Prop :=
  row.target = 0 ∨ (row.target = 2 ∧ row.offset < 2^32) ∨
    ∃ id < 2^32 - 3, 2 < row.target ∧ row.target + id = 2^32 - 1

theorem encoded (a : Allocation) (c : Choice) :
    Decodes (write a c) ↔ c ≠ .unwind := by
  have := a.output.isLt
  have bound := a.mergeId.isLt
  cases c <;> simp [Decodes, write, dropped, bound]
  exact Or.inr (Or.inr ⟨a.output.val, by omega, by omega, by omega⟩)

/-- An arbitrary order of deliveries to a zero-initialized placement
slice. Serial skip and side-list items leave the slot untouched. -/
def step (choose : Nat → Choice) (alloc : Nat → Allocation) (rows : List Row) (i : Nat) :=
  match choose i with
  | .skip | .property | .attributes => rows
  | c => rows.set i (write (alloc i) c)

def loop (n : Nat) (choose : Nat → Choice) (alloc : Nat → Allocation) (order : List Nat) :=
  order.foldl (step choose alloc) (List.replicate n dropped)

theorem size (n : Nat) (choose : Nat → Choice) (alloc : Nat → Allocation) (order : List Nat) :
    (loop n choose alloc order).length = n := by
  suffices ∀ xs : List Row, (order.foldl (step choose alloc) xs).length = xs.length by
    rw [loop,this,List.length_replicate]
  induction order with
  | nil => intro xs; rfl
  | cons i rest ih =>
    intro xs
    rw [List.foldl_cons,ih]
    unfold step
    cases choose i <;> simp

theorem slot (n : Nat) (choose : Nat → Choice) (alloc : Nat → Allocation)
    (order : List Nat) (i : Nat) (lt : i < n) :
    (loop n choose alloc order)[i]? =
      some (if i ∈ order then write (alloc i) (choose i) else dropped) := by
  rw [← List.reverse_reverse order]
  generalize order.reverse = rev
  induction rev with
  | nil => simp [loop,lt]
  | cons j xs ih =>
    rw [List.reverse_cons]
    unfold loop
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold loop at ih
    generalize xs.reverse.foldl (step choose alloc) (List.replicate n dropped) = rows at ih ⊢
    by_cases same : i = j
    · subst j
      have inBounds := List.getElem?_eq_some_iff.mp ih
      simp only [List.mem_append,List.mem_singleton,or_true,ite_true]
      unfold step
      have ltRows := inBounds.choose
      cases h : choose i <;> simp only [List.getElem?_set_self ltRows, ih, h, write, ite_self]
    · simp only [List.mem_append,List.mem_singleton,same,or_false]
      unfold step
      cases choose j <;> simp [List.getElem?_set_ne (Ne.symm same), ih]

/-- Consume the exact decoder specifications from BaldStageTables.
The two ID types need only represent all u32 values. A later offset
edit need preserve the offset only on merged rows. -/
theorem alternatives {row : Row} (h : Decodes row)
    {M O : Type} (mv : M → Nat) (ov : O → Nat)
    (makeM : ∀ n < 2^32, ∃ id, mv id = n)
    (makeO : ∀ n < 2^32, ∃ id, ov id = n)
    {target offset : Nat} (tag : target = row.target)
    (preserve : target = 2 → offset = row.offset)
    {A B : Type} (okM : Option M → A) (okO : Option O → B) (merge : A) (output : B)
    (mergeExact : ∃ r, merge = okM r ∧ ∀ m, r = some m ↔ target = 2 ∧ mv m = offset)
    (outputExact : ∃ r, output = okO r ∧ ∀ o, r = some o ↔ 2 < target ∧ ov o + target = 2^32 - 1) :
    target = 0 ∨ (∃ m, merge = okM (some m)) ∨ ∃ o, output = okO (some o) := by
  subst target
  rcases h with zero | ⟨two,small⟩ | ⟨n,bound,gt,sum⟩
  · exact .inl zero
  · obtain ⟨m,id⟩ := makeM _ small
    obtain ⟨r,run,eq⟩ := mergeExact
    exact .inr (.inl ⟨m,run.trans (congrArg okM ((eq m).mpr ⟨two,id.trans (preserve two).symm⟩))⟩)
  · obtain ⟨o,id⟩ := makeO n (by omega)
    obtain ⟨r,run,eq⟩ := outputExact
    exact .inr (.inr ⟨o,run.trans (congrArg okO ((eq o).mpr ⟨gt,by omega⟩))⟩)

#print axioms alternatives
#print axioms unwind_iff
#print axioms encoded
#print axioms size
#print axioms slot
end DriverFrameChoice
