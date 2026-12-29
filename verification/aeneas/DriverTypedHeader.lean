import DriverHeaderJoinValues

/-! Recover the typed observations of the static finish constructor.
Tag each element separately so that section order and segment order
survive the homogeneous MIR value representation. -/
namespace DriverTypedHeader
open DriverHeaderJoin

inductive Value (A S I G M : Type) where
  | arch (a : A)
  | sectionRow (s : S)
  | id (i : I)
  | segment (g : G)
  | metadata (m : M)
  | note

/-- Observations in MIR field order. Optional fields tested only for
absence use isSome. Notes are observed only through their count. -/
structure Fields (A S I G M : Type) where
  lld : Bool
  arch : A
  machine : Nat
  script : Bool
  sections : List S
  order : List I
  frame : Bool
  interp : Bool
  tls : Bool
  pointer : Nat
  info : Bool
  address : Nat
  offset : Nat
  size : Nat
  segments : List G
  phnum : Nat
  spare : Nat
  stackExec : Bool
  stack : Option Nat
  pgste : Bool
  nobtcfi : Bool
  wx : Bool
  phdr : Bool
  align : Nat
  notes : Nat
  metadata : M

variable {A S I G M : Type}

def encode (x : Fields A S I G M) : List (Cell (Value A S I G M)) :=
  [.flag x.lld, .payload (.arch x.arch), .word x.machine, .flag x.script,
   .items (x.sections.map .sectionRow), .items (x.order.map .id),
   .flag x.frame, .flag x.interp, .flag x.tls, .word x.pointer,
   .flag x.info, .word x.address, .word x.offset, .word x.size,
   .items (x.segments.map .segment), .word x.phnum, .word x.spare,
   .flag x.stackExec, .slot x.stack, .flag x.pgste, .flag x.nobtcfi,
   .flag x.wx, .flag x.phdr, .word x.align, .items (List.replicate x.notes .note),
   .payload (.metadata x.metadata)]

private theorem tagged {α β : Type} {f : α → β} (inj : ∀ {x y}, f x = f y → x = y)
    {xs ys : List α} : xs.map f = ys.map f ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, ih, show f x = f y ↔ x = y from
        ⟨inj, congrArg f⟩]

set_option maxRecDepth 4096 in
theorem faithful (x y : Fields A S I G M) : encode x = encode y ↔ x = y := by
  have notes (n k : Nat) :
      List.replicate n (Value.note : Value A S I G M) = List.replicate k .note ↔ n = k :=
    ⟨fun h => by simpa using congrArg List.length h, fun h => by rw [h]⟩
  cases x
  cases y
  simp only [encode, List.cons.injEq, Cell.flag.injEq, Cell.word.injEq, Cell.items.injEq,
    Cell.slot.injEq, Cell.payload.injEq, Value.arch.injEq, Value.metadata.injEq,
    tagged Value.sectionRow.inj, tagged Value.id.inj, tagged Value.segment.inj,
    notes, and_true, Fields.mk.injEq]

/-- The three vectors here are the incoming ones. In particular the
segment vector is the one before the mutable borrow. -/
structure Source (S I G M : Type) where
  sections : List S
  order : List I
  metadata : M
  pointer : Nat
  segments : List G
  address : Nat
  offset : Nat
  size : Nat
  phnum : Nat
  spare : Nat
  stackExec : Bool
  phdr : Bool

def prepare (p : Source S I G M) : Prepared (Value A S I G M) :=
  ⟨p.sections.map .sectionRow, p.order.map .id, p.pointer, .metadata p.metadata,
   p.segments.map .segment, p.address, p.offset, p.size, p.phnum, p.spare,
   p.stackExec, p.phdr⟩

def result (p : Source S I G M) (arch : A) (stack : Option Nat) (last : List G) :
    Fields A S I G M :=
  ⟨false, arch, 62, false, p.sections, p.order, false, false, false, p.pointer,
   false, p.address, p.offset, p.size, last, p.phnum, p.spare, p.stackExec,
   stack, false, false, false, p.phdr, 4096, 0, p.metadata⟩

/-- Characterize any candidate output by running the constructor, with
only the page call specified. In particular there are no field-copy
hypotheses on the candidate. -/
theorem projected (p : Source S I G M) (arch : A) (stack : Option Nat)
    (stated : List (Value A S I G M) → Nat → Bool → Value A S I G M →
      Option (Nat × List (Value A S I G M)))
    (last : List G) (pages : stated (p.segments.map .segment) 4096 false (.arch arch) =
      some (4096, last.map .segment)) (x : Fields A S I G M) :
    run moves records (inputs (prepare p) (.arch arch) stack) stated = some (encode x) ↔
      x = result p arch stack last := by
  rw [staticFields (prepare p) (.arch arch) stack stated (last.map .segment) pages]
  change some (encode (result p arch stack last)) = some (encode x) ↔ _
  rw [Option.some.injEq, faithful, eq_comm]

#print axioms faithful
#print axioms projected
end DriverTypedHeader
