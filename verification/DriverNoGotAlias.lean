import DriverNoSlotPC
import DriverOwesJoinStatic
import ImageStageJoin

/-! The GOT alias condition of the opened output. Direct distances do not
name GOT words. Writable contributions can still be present. -/
namespace LinkReference.Equivalence.DriverNoGotAlias
open SystemLink SystemLink.Meaning SystemLink.Stages

/-- Inspect the original fields of every contribution with a base.
Require a known relative rule, independently of the bytes at the field. -/
def Relative (c : Case) : Prop :=
  ∀ i base, (i,base) ∈ c.present → ∀ r ∈ (c.data i).relocs,
    ∃ rule, X86.rule r.code = some rule ∧ rule.value = .relative

/-- The scan mask may include more sections than the output has. -/
theorem ofCovers {c : Case} {kept : Section → Bool}
    (ok : DriverNoSlotPC.covers c.program kept = true)
    (live : ∀ s, (c.places.base[s]?).isSome = true → kept s = true) : Relative c := by
  simp only [DriverNoSlotPC.covers,Bool.and_eq_true,List.all_eq_true] at ok
  intro i base here r mem
  simp only [Case.present,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,
    Prod.mk.injEq] at here
  obtain ⟨j,lt,b,found,rfl,rfl⟩ := here
  have atom : c.program.atoms[j]! ∈ c.program.atoms := by
    rw [getElem!_pos c.program.atoms j lt]
    exact Array.getElem_mem lt
  have rows := ok.2 _ (Array.mem_toList_iff.mpr atom)
  have keep := live _ (Option.isSome_of_eq_some found)
  simp only [keep,Bool.not_true,Bool.false_or,List.all_eq_true] at rows
  rw [data_source] at mem
  obtain ⟨n,h,rfl⟩ := Array.mem_iff_getElem.mp mem
  have row := rows n (List.mem_range.mpr h)
  simp only [DriverNoSlotPC.direct,Bool.and_eq_true,beq_iff_eq,
    getElem!_pos (Slots.source c.program c.program.atoms[j]!).relocs n h] at row
  rw [row.1.1]
  exact ⟨.whole .relative 4 .signed,rfl,rfl⟩

private abbrev Range := Nat × Nat × Bool

private def advance (ends : Option (Nat × Nat)) (x : Range) : Option (Nat × Nat) := do
  let (a,n,own) := x
  let (variables,words) ← ends
  guard ((if own then words else variables) ≤ a)
  return if own then (max variables (a+n),words) else (variables,max words (a+n))

/-- With only variables in the sorted sweep, the end of the last GOT
word stays zero, regardless of the order and sizes of the variables. -/
private theorem sweep (xs : List Range) (mine : ∀ x ∈ xs, x.2.2 = true) (v : Nat) :
    (xs.foldl advance (some (v,0))).isSome = true := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,n,own⟩ := x
    have eq : own = true := mine _ List.mem_cons_self
    subst own
    rw [List.foldl_cons]
    exact ih (fun x mem => mine x (List.mem_cons_of_mem _ mem)) (max v (a+n))

private theorem variables (used filled own : List Range)
    (noUses : used = []) (noFills : filled = []) (mine : ∀ x ∈ own, x.2.2 = true) :
    (((used ++ filled ++ own).mergeSort fun x y => x.1 ≤ y.1).foldl advance (some (0,0))).isSome = true := by
  rw [noUses,noFills,List.nil_append,List.nil_append]
  apply sweep
  exact fun x mem => mine x ((List.mergeSort_perm _ _).mem_iff.mp mem)

/-- The startup read rules out loader fills. The rule dispatch rules out
uses before consulting any displacement, relaxation or table address. -/
theorem slots {c : Case} {b : ByteArray} {a : Nat}
    (opened : File.open b c.places.startup = .ok c.file)
    (empty : c.places.startup = some (a,a)) (rows : Relative c) : c.slots = true := by
  rw [empty] at opened
  have entries : c.view.entries = [] := (StaticNoDynamic.startup opened).2.2.2 rfl
  unfold Case.slots
  dsimp only
  apply variables
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    obtain ⟨⟨i,base⟩,here,used⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,m,hit⟩ := List.mem_filterMap.mp used
    obtain ⟨rule,known,rel⟩ := rows i base here r (Array.mem_toList_iff.mp m)
    simp only [known,bind,Option.bind_some,rel,Option.bind_none] at hit
    contradiction
  · rw [entries]; rfl
  · intro x mem
    obtain ⟨⟨i,base⟩,_,hit⟩ := List.mem_filterMap.mp mem
    dsimp only at hit
    split at hit
    · cases hit; rfl
    · contradiction

/-- Supply the slots field without assuming the alias check or a scan result. -/
theorem contents {c : Case} {b : ByteArray} {a : Nat}
    (opened : File.open b c.places.startup = .ok c.file)
    (empty : c.places.startup = some (a,a)) (rows : Relative c)
    (sections : c.sections = true) (routines : c.routines = true) (edges : c.edges = true)
    (featured : c.featured = true) (resolvers : c.resolvers = true) (guarded : c.guarded = true) :
    DriverOwesJoin.Contents c :=
  ⟨sections,routines,edges,slots opened empty rows,featured,resolvers,guarded⟩

#print axioms ofCovers
#print axioms slots
#print axioms contents
end LinkReference.Equivalence.DriverNoGotAlias
