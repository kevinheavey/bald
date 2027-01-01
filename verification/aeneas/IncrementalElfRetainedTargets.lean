import IncrementalElfRetained
import CopyOwners
import SectionTargets

/-! Current references for direct strong names defined by the work list.
The full binding rule and select_owner read the same ordered candidates.
The section and offset come from the winner's definition table. -/
open Aeneas Aeneas.Std Result ChangedNames bald_elf_replace_references
namespace IncrementalElfRetained

structure Definitions where
  candidates : List Std.Usize
  symbol : Nat → Option (Std.U32 × Std.U64)
  currentSlot : Nat → Nat

def strong (d : Definitions) : List CopyOwners.Definition :=
  d.candidates.map fun k => ⟨k,false,false,false,false,false⟩

def meaning (t : Tables) (d : Definitions) : Option (Meaning File) := do
  let some k ← CopyOwners.fullLink (strong d) .undef none | some .missing
  let o ← t.batch[k.val]?
  let (i,v) ← d.symbol k.val
  some (.place (o.file,i.val) (Int.ofNat v.val))

/-- Check the selected batch slot against its current command row and
check the symbol against that row's input headers. -/
def Selected (t : Tables) (d : Definitions) : Prop :=
  ∃ k r i v, CopyOwners.patch (strong d) none = ok (some (some k)) ∧
    t.current[d.currentSlot k.val]? = some r ∧ r.source = .work k.val ∧
    d.symbol k.val = some (i,v) ∧ i.val ∈ r.eligible

theorem winner {t : Tables} {d : Definitions} {q : Section} {z : Int}
    (idx : Indexed t) (checked : Selected t d) (is : meaning t d = some (.place q z)) :
    Active t q := by
  obtain ⟨k,r,i,v,run,get,src,sym,mem⟩ := checked
  rw [CopyOwners.owner_exact] at run
  have win : CopyOwners.fullLink (strong d) .undef none = some (some k) := by simpa using run
  have row := idx r (List.mem_of_getElem? get)
  rw [src] at row
  simp [meaning,win,row,sym] at is
  exact is.1 ▸ (show Active t (r.file,i.val) from ⟨r,List.mem_of_getElem? get,rfl,mem⟩)

structure Scan where
  from_ : Std.Usize
  rows : Slice SectionTargets.Rela
  symbols : Slice SectionTargets.Symbol
  spelling : Nat → Spelling

def collect : core.ops.function.FnMut (List Target) Target SectionTargets.Answer :=
  ⟨⟨fun _ _ => ok (.Ok ())⟩,fun l x => ok (.Ok (),l ++ [x])⟩

def walk (a : Scan) := bald_elf_replace_references.of collect a.from_ a.rows a.symbols []
def refs (a : Scan) := a.rows.val.flatMap (SectionTargets.targets a.from_ a.symbols.val)

theorem walked (a : Scan) : walk a = ok (.Ok (),refs a) := by
  have all (xs acc : List Target) : SectionTargets.told collect acc xs = ok (.Ok (),acc ++ xs) := by
    induction xs generalizing acc with
    | nil => simp [SectionTargets.told]
    | cons x xs ih => simpa [SectionTargets.told,collect] using ih (acc ++ [x])
  rw [walk,SectionTargets.of_exact,all,List.nil_append]
  rfl

/-- Input projection. A self-reference does not have to be reported by
the walker. Symbol indices are local to the current object. -/
structure Read {Say : Type} (new : Link File Spelling Say) (s : Section) (a : Scan) : Prop where
  index : a.from_.val = s.2
  localRef : ∀ i, (new.input s.1).own s.2 i → i = s.2 ∨ ∃ j, .Section j ∈ refs a ∧ j.val = i
  globalRef : ∀ n, (new.input s.1).uses s.2 n → ∃ j, .Name j ∈ refs a ∧ a.spelling j.val = n

/-- Validate the actual callback transcript against the current input,
without consulting the set of sections output by the patch. -/
def Valid (t : Tables) (d : Spelling → Definitions) (r : Row) (a : Scan) : Target → Prop
  | .Section j => j.val ∈ r.eligible
  | .Name j => Selected t (d (a.spelling j.val))

structure References {Say : Type} (t : Tables) (new : Link File Spelling Say) where
  defs : Spelling → Definitions
  scan : Section → Scan
  read : ∀ s, Active t s → Read new s (scan s)
  binding : ∀ s, Active t s → ∀ n, (new.input s.1).uses s.2 n → new.means n = meaning t (defs n)
  valid : ∀ r ∈ t.current, ∀ i ∈ r.eligible, let a := scan (r.file,i)
    ∃ xs, walk a = ok (.Ok (),xs) ∧ ∀ x ∈ xs, Valid t defs r a x

variable {Say : Type} {t : Tables} {new : Link File Spelling Say} {live : Nat → Nat → Prop}
  {c : Command File Spelling Say} {before p : Patched File Spelling}

theorem validated (a : References t new) (r : Row) (mem : r ∈ t.current) (i : Nat) (h : i ∈ r.eligible) :
    ∀ x ∈ refs (a.scan (r.file,i)), Valid t a.defs r (a.scan (r.file,i)) x := by
  obtain ⟨xs,run,valid⟩ := a.valid r mem i h
  rw [walked] at run
  have eq : refs (a.scan (r.file,i)) = xs := by simpa using run
  rw [eq]
  exact valid

theorem own (v : View t live c new before p) (bits : Exact t live) (a : References t new)
    (s : Section) (i : Nat) (has : p.has s) (ref : (new.input s.1).own s.2 i) : p.has (s.1,i) := by
  have active := (inventory v.order bits s).mp ((v.image s).mp has)
  rcases (a.read s active).localRef i ref with rfl | ⟨j,mem,rfl⟩
  · exact has
  obtain ⟨r,h,file,here⟩ := active
  obtain ⟨f,n⟩ := s
  change f = r.file at file
  subst f
  exact roots v bits _ ((v.noGC _).mpr ⟨r,h,rfl,validated a r h n here _ mem⟩)

theorem names (v : View t live c new before p) (bits : Exact t live) (a : References t new)
    (s : Section) (n : Spelling) (q : Section) (z : Int) (has : p.has s)
    (use : (new.input s.1).uses s.2 n) (eq : new.means n = some (.place q z)) : p.has q := by
  have active := (inventory v.order bits s).mp ((v.image s).mp has)
  rw [a.binding s active n use] at eq
  obtain ⟨j,mem,rfl⟩ := (a.read s active).globalRef n use
  obtain ⟨r,h,file,here⟩ := active
  obtain ⟨f,i⟩ := s
  change f = r.file at file
  subst f
  exact roots v bits q ((v.noGC q).mpr (winner v.order (validated a r h i here _ mem) eq))

/-- The remaining fields belong to edit detection, name resolution and
the history of the actual writes. No quietness promise is needed here. -/
theorem checked {old : Link File Spelling Say} {quiet : Section → Prop}
    (v : View t live c new before p) (bits : Exact t live) (a : References t new)
    (edited : ∀ f, Moved old new f → p.repaired f)
    (clear : ∀ n, Touched old new n → new.means n ≠ none)
    (found : ∀ s n, p.has s → (new.input s.1).uses s.2 n → p.repaired s.1 ∨ Touched old new n →
      new.means n ≠ some .missing)
    (wrote : ∀ s n, p.has s → p.repaired s.1 → (new.input s.1).uses s.2 n → p.leads s n = new.means n)
    (stays : ∀ s n, p.has s → ¬p.repaired s.1 → (new.input s.1).uses s.2 n → ¬Touched old new n →
      p.leads s n = before.leads s n)
    (reaches : ∀ s n, p.has s → ¬p.repaired s.1 → (new.input s.1).uses s.2 n → Touched old new n →
      p.leads s n = new.means n) :
    Checked c quiet old new before p :=
  ⟨edited,clear,found,wrote,stays,reaches,roots v bits,own v bits a,names v bits a,
    fun s h => .inl (reached v bits s h),there v⟩

#print axioms winner
#print axioms walked
#print axioms validated
#print axioms own
#print axioms names
#print axioms checked
end IncrementalElfRetained
