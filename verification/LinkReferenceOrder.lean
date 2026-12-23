import LinkStartupAudit

/-! The few sections whose order a program depends on. Constructors run in
the order of their array, and the pieces of .init and .fini form one
routine. Elsewhere the linker chooses. -/
namespace LinkReference.Order
open LinkObjects LinkPlan Relr.Elf

/-- Command-line objects and the sections of one file keep their order.
Linkers put extracted archive members in different places. -/
def before (named : List Nat) (p q : Part) : Prop :=
  let f := p.block.id / LinkIndex.stride
  let g := q.block.id / LinkIndex.stride
  if f = g then p.block.id < q.block.id else f < g ∧ f ∈ named ∧ g ∈ named

instance (named p q) : Decidable (before named p q) := by unfold before; infer_instance

/-- An empty section has no contents to order. -/
def precedes (l : Layout) (p q : Part) : Prop :=
  p.size = 0 ∨ q.size = 0 ∨ (atId l p.block.id).address + p.size ≤ (atId l q.block.id).address

instance (l p q) : Decidable (precedes l p q) := by unfold precedes; infer_instance

/-- The suffix of a constructor section, if any, is a priority. Otherwise GNU
ld compares names, and its order can have cycles, as with `.init_array.2`,
`.init_array.10` and `.init_array.1a`. -/
def numbered (name : List Nat) : Bool :=
  [".init_array.",".fini_array.",".ctors.",".dtors."].all (fun n => !(LinkReserved.ascii n).isPrefixOf name) ||
    (LinkArrays.family name).isSome

/-- The order of two constructors is fixed: by priority, then by input.
GNU ld and Bald compare names if two spellings have one priority, as in
`.init_array.00101` from GCC and `.init_array.101` from Clang. The last
priority has no number, and its two names count as one. -/
def first (named : List Nat) (p q : Part) : Prop :=
  LinkArrays.order p.name < LinkArrays.order q.name ∨
    (LinkArrays.order p.name = LinkArrays.order q.name ∧ before named p q ∧
      (p.name = q.name ∨ LinkArrays.order p.name % 65537 = 65536))

instance (named p q) : Decidable (first named p q) := by unfold first; infer_instance

/-- Lower priorities come first, then the input order. -/
def Arrays (named : List Nat) (j : Job) (l : Layout) : Prop :=
  (∀ p ∈ j.parts, numbered p.name = true) → ∀ p ∈ j.parts, (LinkArrays.family p.name).isSome →
    ∀ q ∈ j.parts, LinkArrays.family q.name = LinkArrays.family p.name → first named p q → precedes l p q

instance (named j l) : Decidable (Arrays named j l) := by unfold Arrays; infer_instance

/-- A SHF_LINK_ORDER table follows the order of the sections it describes. -/
def Linked (j : Job) (l : Layout) : Prop :=
  ∀ p ∈ j.parts, ∀ o ∈ p.block.linkOrder, ∀ q ∈ j.parts, ∀ r ∈ q.block.linkOrder,
    p.name = q.name → (atId l o).address < (atId l r).address → precedes l p q

instance (j l) : Decidable (Linked j l) := by unfold Linked; infer_instance

/-- Control falls through from p to q. -/
def Falls (l : Layout) (b : ByteArray) (p q : Part) : Prop :=
  let start := (atId l p.block.id).file + p.size
  let stop := (atId l q.block.id).file
  precedes l p q ∧ start ≤ stop ∧ stop ≤ b.size ∧
    (atId l q.block.id).address + (atId l p.block.id).file = (atId l p.block.id).address + stop ∧
    StartupAudit.decode (stop - start) (Relr.Store.read (bytes b) start (stop - start)) = true

instance (l b p q) : Decidable (Falls l b p q) := by unfold Falls; infer_instance

def Routine (named : List Nat) (l : Layout) (b : ByteArray) (ps : List Part) : Prop :=
  ∃ qs : List Part, qs.Perm (ps.filter (0 < ·.size)) ∧ qs.Pairwise (fun p q => ¬before named q p) ∧
    ∀ x ∈ qs.zip qs.tail, Falls l b x.1 x.2

structure Kept (named : List Nat) (j : Job) (l : Layout) (b : ByteArray) : Prop where
  arrays : Arrays named j l
  linked : Linked j l
  routines : ∀ name ∈ [".init",".fini"].map LinkReserved.ascii, Routine named l b
    (j.parts.filter fun p => startup p.name p.flags && p.name == name)

end LinkReference.Order
