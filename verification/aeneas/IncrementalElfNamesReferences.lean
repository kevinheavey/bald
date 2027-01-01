import IncrementalElfNamesClear
import SectionTargets

/-! Observe the translated relocation traversal of an ordinary object.
Names are read at the absolute symbol index in the referring file. -/
open Aeneas Aeneas.Std Result
open bald_elf_replace_references
namespace IncrementalElfNames

structure Section where
  index : Std.Usize
  relas : Slice SectionTargets.Rela
  symbols : Slice SectionTargets.Symbol

abbrev Site := ChangedNames.Part File
abbrev Strings := File → Std.Usize → Spelling

/-- Reading symbol i in two files need not give the same name. -/
structure Use where
  site : Site
  sym : Std.Usize
  key : Spelling

def emit (strings : Strings) (site : Site) : Target → Option Use
  | .Name i => some ⟨site,i,strings site.1 i⟩
  | .Section _ => none

def collect (strings : Strings) (site : Site) :
    core.ops.function.FnMut (List Use) Target SectionTargets.Answer :=
  let add := fun (xs : List Use) t => (.Ok (),xs ++ (emit strings site t).toList)
  ⟨⟨fun xs t => ok (add xs t).1⟩,fun xs t => ok (add xs t)⟩

def walk (strings : Strings) (site : Site) (sec : Section) :=
  bald_elf_replace_references.of (collect strings site) sec.index sec.relas sec.symbols []

def emitted (strings : Strings) (site : Site) (sec : Section) : List Use :=
  (sec.relas.val.flatMap (SectionTargets.targets sec.index sec.symbols.val)).filterMap (emit strings site)

theorem walk_exact (strings : Strings) (site : Site) (sec : Section) :
    walk strings site sec = ok (.Ok (),emitted strings site sec) := by
  have all (ts : List Target) (xs : List Use) :
      SectionTargets.told (collect strings site) xs ts =
        ok (.Ok (),xs ++ ts.filterMap (emit strings site)) := by
    induction ts generalizing xs with
    | nil => simp [SectionTargets.told]
    | cons t ts ih =>
      rw [SectionTargets.told]
      simp only [collect,bind_ok]
      specialize ih (xs ++ (emit strings site t).toList)
      unfold collect at ih
      rw [ih,List.append_assoc,List.filterMap_cons]
      cases emit strings site t <;> simp
  unfold walk
  rw [SectionTargets.of_exact,all,List.nil_append]
  rfl

/-- A semantic use has a relocation and an actual nonlocal row in this object.
A missing index is insufficient since the translated visitor skips it. -/
def Refers (strings : Strings) (site : Site) (sec : Section) (n : Spelling) : Prop :=
  sec.index.val = site.2 ∧ ∃ row ∈ sec.relas.val, ∃ sym,
    sec.symbols.val[row.sym.val]? = some sym ∧ ¬SectionTargets.Local sym ∧
    strings site.1 (UScalar.cast .Usize row.sym) = n

theorem reported {strings site sec n} (ref : Refers strings site sec n) :
    ∃ uses i, walk strings site sec = ok (.Ok (),uses) ∧
      ⟨site,i,n⟩ ∈ uses ∧ strings site.1 i = n := by
  obtain ⟨_,row,mem,sym,atRow,global,rfl⟩ := ref
  refine ⟨_,_,walk_exact strings site sec,?_,rfl⟩
  apply List.mem_filterMap.mpr
  refine ⟨.Name (UScalar.cast .Usize row.sym),List.mem_flatMap.mpr ⟨row,mem,?_⟩,rfl⟩
  simp only [SectionTargets.targets,atRow,List.mem_append]
  exact .inr (by simp [global])

#print axioms walk_exact
#print axioms reported
end IncrementalElfNames
