import SlotStage
import IfuncCanonical

/-! Project the IPLT after ranking and alias processing into the scan claim.
A slot is addressed by its current index. An indirect call can use a private
slot. Address computation in a program also needs a canonical stub at the
resolver's file, section and offset. -/
namespace SystemLink.Stages.Ifunc
open Relr Meaning

structure Table where
  names : List Key
  slot : Key → Option Nat
  owner : Nat → Option Key
  canonical : Key → Bool

namespace Table

def ofLists (rows : List (Key × Nat)) (keys : List Key) (canonical : Key → Bool) : Table :=
  ⟨rows.map Prod.fst, fun k => rows.lookup k, fun i => keys[i]?, canonical⟩

/-- Use the key of the actual slot, even when another name requested it. -/
def record (place : Key → Place) (s : Slots) (k e : Key) (direct : Bool) : Slots :=
  let calls := (s.calls.insert k).insert e
  match place e with
  | .inside f n off =>
    { s with calls, stub := if direct then s.stub.insert ((f,n),off) e else s.stub }
  | _ => { s with calls }

def step (t : Table) (place : Key → Place) (k : Key) (s : Slots) : Slots :=
  match (t.slot k).bind t.owner with
  | some e => record place s k e (t.canonical k)
  | none => s

def project (t : Table) (p : Selection) (base : Slots) : Slots :=
  t.names.foldr (t.step p.plan.place) base

def Stub (place : Key → Place) (s : Slots) (f n off : Nat) : Prop :=
  ∃ e, s.stub[((f,n),off)]? = some e ∧ s.calls.contains e = true ∧ place e = .inside f n off

variable {place : Key → Place} {s : Slots} {k e j : Key} {f n off : Nat} {b : Bool}

theorem record_call (h : j = k ∨ s.calls.contains j = true) :
    (record place s k e b).calls.contains j = true := by
  rcases h with rfl | h <;> unfold record <;> split <;> simp [Std.HashSet.contains_insert, *]

/-- Overwriting a place with another representative still gives a callable
stub there. The projection imposes no equality of slot numbers. -/
theorem record_stub (h : (b = true ∧ place e = .inside f n off) ∨ Stub place s f n off) :
    Stub place (record place s k e b) f n off := by
  by_cases new : b = true ∧ place e = .inside f n off
  · exact ⟨e, by simp [record,new.1,new.2], by simp [record,new.2,Std.HashSet.contains_insert], new.2⟩
  obtain ⟨j,old,call,at_⟩ := h.resolve_left new
  refine ⟨j,?_,record_call (.inr call),at_⟩
  unfold record
  split <;> try exact old
  rename_i g m pos eq
  by_cases yes : b = true
  · have apart : ((g,m),pos) ≠ ((f,n),off) := by
      intro same
      cases same
      exact new ⟨yes,eq⟩
    simp [yes,Std.HashMap.getElem?_insert,apart,old]
  · simp [yes,old]

/-- A name and its slot survive all later insertions in the projection. -/
theorem listed {t : Table} {names : List Key} (mem : k ∈ names)
    (found : (t.slot k).bind t.owner = some e) :
    let u := names.foldr (t.step place) s
    u.calls.contains k = true ∧
      (t.canonical k = true → place e = .inside f n off → Stub place u f n off) := by
  induction names with
  | nil => contradiction
  | cons j js ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · rw [step,found]
      exact ⟨record_call (.inl rfl),fun can at_ => record_stub (.inl ⟨can,at_⟩)⟩
    obtain ⟨call,stub⟩ := ih later
    rw [step]
    split
    · exact ⟨record_call (.inr call),fun can at_ => record_stub (.inr (stub can at_))⟩
    · exact ⟨call,stub⟩

/-- Require the representative at the correct place for both branches
and addresses. Only addresses need the canonical bit. -/
def Allocated (t : Table) (place : Key → Place) (k : Key) (address : Prop) : Prop :=
  k ∈ t.names ∧ ∃ i e, t.slot k = some i ∧ t.owner i = some e ∧
    place e = place k ∧ (address → t.canonical k = true)

theorem allocated {rows : List (Key × Nat)} {keys : List Key} {canonical : Key → Bool}
    {i : Nat} {address : Prop} (slot : rows.lookup k = some i) (bound : i < keys.length)
    (right : place keys[i] = place k) (direct : address → canonical k = true) :
    (ofLists rows keys canonical).Allocated place k address := by
  refine ⟨?_,i,keys[i],slot,List.getElem?_eq_getElem bound,right,direct⟩
  change k ∈ rows.map Prod.fst
  clear direct right
  induction rows with
  | nil => contradiction
  | cons row rows ih =>
    simp only [List.lookup] at slot
    split at slot
    · rename_i eq
      simp [beq_iff_eq.mp eq]
    · exact List.mem_cons_of_mem _ (ih slot)


def fromAliases (names keys : List Key) (u : IfuncCanonical.Table) : Table :=
  ⟨names,fun k => (u k).slot,fun i => keys[i]?,fun k => (u k).canonical⟩

/-- Names are the scanner's requested spellings and keys are the ranked
physical IPLT entries. Follow the script graph to establish canonicality.
The input-to-reference projection is only used on a defined resolver. -/
theorem afterAliases (d : IfuncCanonical.Inputs) {edges : IfuncCanonical.Edges}
    {loc : Key → Option IfuncCanonical.Place} {names keys : List Key} {t u : IfuncCanonical.Table}
    (before : IfuncCanonical.Valid loc (keys.map loc) t)
    (seed : ∀ j, j ∈ d.seeds ↔ (t j).canonical)
    (body : ∀ a b o, d.defined a = some o → d.defined b = some o → loc a = loc b)
    (same : ∀ b j, j ∈ edges b → loc j = loc b)
    {todo fuel} (all : ∀ j, j ∈ todo ↔ (IfuncCanonical.direct d t j).canonical)
    (run : IfuncCanonical.walk edges fuel todo (IfuncCanonical.direct d t) = some u)
    (agree : ∀ j f n off, loc j = some (f,some n,off) → place j = .inside f n off)
    (mem : k ∈ names) {address : Prop}
    (used : (t k).slot.isSome ∨ IfuncCanonical.Reach edges (IfuncCanonical.direct d t) k)
    (defined : ∃ f n off, loc k = some (f,some n,off))
    (direct : address → IfuncCanonical.Reach edges (IfuncCanonical.direct d t) k) :
    (fromAliases names keys u).Allocated place k address := by
  obtain ⟨valid,post⟩ := IfuncCanonical.coverage d before seed body same all run
  have has := (post k).2.1.mpr (used.imp_right (post k).1.mpr)
  obtain ⟨i,slot⟩ := Option.isSome_iff_exists.mp has
  have right := valid.right k i slot
  rw [List.getElem?_map] at right
  obtain ⟨e,owner,where_⟩ := Option.map_eq_some_iff.mp right
  obtain ⟨f,n,off,locate⟩ := defined
  exact ⟨mem,i,e,slot,owner,(agree e f n off (where_.trans locate)).trans (agree k f n off locate).symm,
    fun h => (post k).1.mpr (direct h)⟩

/-- The representative may have a different spelling. Changing its file
or section while retaining the offset, losing its index, or dropping the
canonical bit all break address coverage. -/
theorem controls :
    let place := fun k => Place.inside (k / 4) (k % 2) 8
    let table := fun keys can => ofLists [(0,0)] keys (fun _ => can)
    (table [2] true).Allocated place 0 True ∧
      ¬(table [4] true).Allocated place 0 True ∧
      ¬(table [1] true).Allocated place 0 True ∧
      ¬(table [] true).Allocated place 0 True ∧
      ¬(table [2] false).Allocated place 0 True ∧
      (table [2] false).Allocated place 0 False := by
  simp [Allocated,ofLists,List.lookup]

variable {t : Table} {p : Selection} {base : Slots} {address : Prop}

/-- Both the called spelling and the canonical representative are projected.
No address lookup is required for a call-only IFUNC. -/
theorem projected (h : t.Allocated p.plan.place k address) :
    (t.project p base).calls.contains k = true ∧
    (address → Slots.stands p (t.project p base) k = true) := by
  obtain ⟨mem,i,e,slot,owner,same,direct⟩ := h
  have found : (t.slot k).bind t.owner = some e := by rw [slot]; exact owner
  have call : (t.project p base).calls.contains k = true :=
    (listed (place := p.plan.place) (s := base) (f := 0) (n := 0) (off := 0) mem found).1
  refine ⟨call,fun need => ?_⟩
  have can := direct need
  unfold Slots.stands
  split <;> try exact call
  rename_i f n off loc
  split
  · obtain ⟨j,stub,has,at_⟩ := (listed (place := p.plan.place) (s := base) mem found).2 can (same.trans loc)
    change (t.project p base).stub[((f,n),off)]? = some j at stub
    change (t.project p base).calls.contains j = true at has
    simp [stub,has,at_,loc]
  · exact call

end Table

def target (p : Selection) (a : Atom) (n : Nat) : Key :=
  p.link.key a.file (Slots.source p a).relocs[n]!.symbol

/-- The same call/jump instruction test as the relative rule of `serves`. -/
def jumps (p : Selection) (a : Atom) (n : Nat) : Bool :=
  let d := Slots.source p a
  let r := d.relocs[n]!
  d.code && r.offset > 0 && r.addend == -4 && [0xe8,0xe9].contains (Elf.bytes d.data (r.offset-1))

def Uses (p : Selection) (a : Atom) (n : Nat) (r : Rule) : Prop :=
  Slots.indirect p (target p a n) = true ∧ X86.rule (Slots.source p a).relocs[n]!.code = some r ∧
  (r.value = .branch ∨ r.value = .branchFromTable ∨ r.value = .relative ∨ r.value = .fromTable)

def needsAddress (p : Selection) (a : Atom) (n : Nat) (r : Rule) : Prop :=
  (r.value = .relative ∨ r.value = .fromTable) ∧ jumps p a n = false

variable {t : Table} {p : Selection} {a : Atom} {n : Nat} {r : Rule}

/-- PLT32 and PLTOFF64 use the slot directly. PC-relative and GOTOFF64
rows use it as a call or as the address, according to the instruction. -/
theorem serves (base : Slots) (changes : Section → Nat → Bool)
    (row : Uses p a n r)
    (covered : t.Allocated p.plan.place (target p a n) (needsAddress p a n r)) :
    Slots.serves p (t.project p base) changes a n = true := by
  obtain ⟨indirect,rule,kind⟩ := row
  obtain ⟨call,stands⟩ := Table.projected (base := base) covered
  have reach : Slots.reached p (t.project p base) (target p a n) = true := by
    simp [Slots.reached,call]
  have addr (relative : r.value = .relative ∨ r.value = .fromTable) (no : jumps p a n = false) :
      Slots.addressed p (t.project p base) (target p a n) = true := by
    simp [Slots.addressed,indirect,stands ⟨relative,no⟩]
  unfold target at reach addr
  unfold jumps at addr
  simp only [Slots.serves,rule]
  apply Bool.or_eq_true_iff.mpr
  right
  rcases kind with h | h | h | h
  · simp only [h,reach]
  · simp only [h,reach]
  · simp only [h]
    split
    · exact reach
    · rename_i no
      exact addr (.inl h) (by simpa only [Bool.not_eq_true] using no)
  · simp only [h]
    split
    · exact reach
    · rename_i no
      exact addr (.inr h) (by simpa only [Bool.not_eq_true] using no)

/-- Total projection of completed scanner tables. This models the slot
report, independently of whether collecting those tables can fail. -/
def scan (tables : Selection → (Section → Bool) → Table)
    (base : Selection → (Section → Bool) → Slots) (p : Selection) (kept : Section → Bool) :=
  some ((tables p kept).project p (base p kept))

/-- Only rows outside the four IFUNC rules remain for the other stages.
The IFUNC premises concern the physical table and the input instruction.
Neither `stands` nor `serves` for those rows is assumed. -/
theorem claim (tables : Selection → (Section → Bool) → Table)
    (base : Selection → (Section → Bool) → Slots) (changes : Selection → Section → Nat → Bool)
    (covered : ∀ p (kept : Section → Bool), Slots.Accepted p → ∀ a ∈ p.atoms, kept (a.file,a.data.index) = true →
      ∀ n < (Slots.source p a).relocs.size, ∀ r, Uses p a n r →
        (tables p kept).Allocated p.plan.place (target p a n) (needsAddress p a n r))
    (other : ∀ p (kept : Section → Bool), Slots.Accepted p → ∀ a ∈ p.atoms, kept (a.file,a.data.index) = true →
      ∀ n < (Slots.source p a).relocs.size, (¬∃ r, Uses p a n r) →
        Slots.serves p ((tables p kept).project p (base p kept)) (changes p) a n = true) :
    Slots.Claim (scan tables base) changes := by
  constructor
  · intro p kept s ok result
    cases Option.some.inj result
    intro a mem live n lt
    by_cases row : ∃ r, Uses p a n r
    · obtain ⟨r,use⟩ := row
      exact serves _ _ use (covered p kept ok a mem live n lt r use)
    · exact other p kept ok a mem live n lt row
  · exact fun _ _ _ => .inl rfl

namespace Example

private def code : Contribution :=
  ⟨1,".text",1,6,1,13,0,0,⟨#[0x48,0x8D,0x05,0,0,0,0,0xE8,0,0,0,0,0xC3]⟩,
    #[⟨3,2,2,-4,none,none⟩,⟨8,4,1,-4,none,none⟩]⟩

private def input : ObjectFile :=
  { (default : ObjectFile) with
    machine := .x86
    sections := #[default,code]
    symbols := #[default,⟨"f",0,10,0,.inside 1,12,1,0⟩,⟨"alias",0,10,0,.inside 1,12,1,0⟩] }

private def program : Selection :=
  { options := {}, atoms := #[⟨0,code⟩],
    link := ⟨{files := #[input], names := #[#[none,none,none]], dropped := #[{}]},#[0]⟩ }

private def table := Table.ofLists [(1,0),(2,0)] [1] (fun k => k == 2)

/-- A PC32 address of a local alias and a PLT32 call to the native spelling.
The two rows use the representative at the same resolver. -/
theorem rows (changes : Section → Nat → Bool) :
    Slots.serves program (table.project program {}) changes ⟨0,code⟩ 0 = true ∧
    Slots.serves program (table.project program {}) changes ⟨0,code⟩ 1 = true := by
  constructor
  · apply serves (r := Rule.whole .relative 4 .signed)
    · exact ⟨rfl,rfl,.inr (.inr (.inl rfl))⟩
    exact ⟨by change 2 ∈ [1,2]; decide,0,1,rfl,rfl,rfl,fun _ => rfl⟩
  · apply serves (r := Rule.whole .branch 4 .signed)
    · exact ⟨rfl,rfl,.inl rfl⟩
    exact ⟨by change 1 ∈ [1,2]; decide,0,1,rfl,rfl,rfl,fun h => by
      rcases h.1 with eq | eq <;> cases eq⟩

theorem enough (changes : Section → Nat → Bool) :
    Slots.Enough program (table.project program {}) changes (fun _ => true) := by
  intro a mem _ n small
  change a ∈ (#[⟨0,code⟩] : Array Atom) at mem
  have eq : a = ⟨0,code⟩ := by simpa using mem
  subst a
  change n < 2 at small
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact (rows changes).1
  · exact (rows changes).2

theorem accepted : Slots.Accepted program := by
  have ok : (match Plan.scan program.options program.link program.atoms with
    | .ok _ => true
    | .error _ => false) = true := by cbv
  unfold Slots.Accepted
  split at ok
  · exact ⟨_,by assumption⟩
  · contradiction

/-- Keeping the call slots alone cannot serve the address calculation. -/
theorem noCanonical :
    let u := {table with canonical := fun _ => false}
    Slots.serves program (u.project program {}) (fun _ _ => false) ⟨0,code⟩ 0 = false := by
  cbv

end Example

#print axioms Table.allocated
#print axioms Table.afterAliases
#print axioms Table.controls
#print axioms Table.projected
#print axioms serves
#print axioms claim
#print axioms Example.enough
#print axioms Example.accepted
#print axioms Example.noCanonical

end SystemLink.Stages.Ifunc
