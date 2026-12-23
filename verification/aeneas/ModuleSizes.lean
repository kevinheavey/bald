import PeDefinitionTypes
import Straight

/-! How the statements of a module-definition file combine with the command line and with an earlier file. -/
open Aeneas Aeneas.Std Result bald_pe_definition_types
namespace ModuleSizes
set_option linter.unusedSimpArgs false

/-- One part of `STACKSIZE` or `HEAPSIZE` over the command line's value. GNU ld takes a zero, lld-link does not. -/
def part (gnu : Bool) (asked : Option Std.U64) (old : Std.U64) : Std.U64 :=
  match asked with
  | none => old
  | some v => if gnu = false ∧ v.val = 0 then old else v

theorem override_exact (size : Option (Std.U64 × Option Std.U64)) (reserve commit : Std.U64) (gnu : Bool) :
    override_sizes size reserve commit gnu =
      ok (part gnu (size.map (·.1)) reserve,part gnu (size.bind (·.2)) commit) := by
  have zero : ∀ v : Std.U64, (v != 0#u64) = !decide (v.val = 0) := by
    intro v
    by_cases h : v = 0#u64
    · subst h; rfl
    · have : v.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
      simp [h,this]
  unfold override_sizes
  rcases size with _ | ⟨r,_ | c⟩
  · rfl
  · cases gnu <;> by_cases h : r.val = 0 <;> simp [part,zero,h,core.option.Option.filter]
  · cases gnu <;> by_cases h : r.val = 0 <;> by_cases k : c.val = 0 <;>
      simp [part,zero,h,k,core.option.Option.filter,override_sizes.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once]

/-- What the last statement said, which `--output-def` writes. -/
def said : DefinitionSize → Option (Std.U64 × Option Std.U64)
  | .Absent => none
  | .Reserve r | .InheritedCommit r _ => some (r,none)
  | .WithCommit r c => some (r,some c)

/-- What the image gets: the commit can be that of an earlier file. -/
def used : DefinitionSize → Option (Std.U64 × Option Std.U64)
  | .Absent => none
  | .Reserve r => some (r,none)
  | .WithCommit r c | .InheritedCommit r c => some (r,some c)

theorem said_exact (s : DefinitionSize) : DefinitionSize.declared s = ok (said s) := by cases s <;> rfl
theorem used_exact (s : DefinitionSize) : DefinitionSize.image s = ok (used s) := by cases s <;> rfl

/-- A later file replaces the reserve, and the commit only if it has one. -/
def over (old new : Option (Std.U64 × Option Std.U64)) : Option (Std.U64 × Option Std.U64) :=
  match new with
  | none => old
  | some (r,c) => some (r,c.or (old.bind (·.2)))

theorem size_exact (a b : DefinitionSize) :
    ∃ c, DefinitionSize.merge a b = ok c ∧ said c = (said b).or (said a) ∧ used c = over (used a) (used b) := by
  cases a <;> cases b <;> exact ⟨_,rfl,rfl,rfl⟩

private theorem appended {T : Type} (x y : alloc.vec.Vec T) (room : x.val.length + y.val.length ≤ Std.Usize.max) :
    ∃ r e, append_entries x y = ok (r,e) ∧ r.val = x.val ++ y.val := by
  unfold append_entries
  by_cases h : y.val = []
  · refine ⟨x,y,?_,by simp [h]⟩
    simp [alloc.vec.Vec.is_empty,h]
  · refine ⟨.from (x.val ++ y.val) (by simpa using room),alloc.vec.Vec.new _,?_,by simp⟩
    simp only [alloc.vec.Vec.append,dite_eq_left room]
    simp [alloc.vec.Vec.is_empty,h]

/-- The lists of both files, which memory has to hold. -/
def Room (a b : ModuleDefinition) : Prop :=
  a.sections.val.length + b.sections.val.length ≤ Std.Usize.max ∧ a.exports.val.length + b.exports.val.length ≤ Std.Usize.max ∧
  a.excluded_symbols.val.length + b.excluded_symbols.val.length ≤ Std.Usize.max ∧
  a.directives.val.length + b.directives.val.length ≤ Std.Usize.max ∧ a.imports.val.length + b.imports.val.length ≤ Std.Usize.max

/-- A later file replaces the statements it has and adds to the lists. `LIBRARY` or `NAME` comes with its name. The caller
has reported the later file's warnings by then. -/
theorem merge_exact (a b : ModuleDefinition) (room : Room a b) :
    ∃ c, ModuleDefinition.merge a b = ok c ∧
      c.name = b.name.or a.name ∧ c.library = (if b.name.isSome then b.library else a.library) ∧
      c.image_base = b.image_base.or a.image_base ∧ c.image_version = b.image_version.or a.image_version ∧
      c.description = b.description.or a.description ∧
      said c.stack = (said b.stack).or (said a.stack) ∧ used c.stack = over (used a.stack) (used b.stack) ∧
      said c.heap = (said b.heap).or (said a.heap) ∧ used c.heap = over (used a.heap) (used b.heap) ∧
      c.sections.val = a.sections.val ++ b.sections.val ∧ c.exports.val = a.exports.val ++ b.exports.val ∧
      c.excluded_symbols.val = a.excluded_symbols.val ++ b.excluded_symbols.val ∧
      c.directives.val = a.directives.val ++ b.directives.val ∧ c.imports.val = a.imports.val ++ b.imports.val ∧
      c.warnings = a.warnings := by
  obtain ⟨an,al,ab,at_,ah,av,ad,s1,e1,x1,d1,i1,w1⟩ := a
  obtain ⟨bn,bl,bb,bs,bh,bv,bd,s2,e2,x2,d2,i2,w2⟩ := b
  obtain ⟨r1,r2,r3,r4,r5⟩ := room
  obtain ⟨s,_,sr,sv⟩ := appended s1 s2 r1
  obtain ⟨e,_,er,ev⟩ := appended e1 e2 r2
  obtain ⟨x,_,xr,xv⟩ := appended x1 x2 r3
  obtain ⟨d,_,dr,dv⟩ := appended d1 d2 r4
  obtain ⟨i,_,ir,iv⟩ := appended i1 i2 r5
  obtain ⟨st,str,st1,st2⟩ := size_exact at_ bs
  obtain ⟨hp,hpr,hp1,hp2⟩ := size_exact ah bh
  unfold ModuleDefinition.merge
  refine ⟨⟨bn.or an,if bn.isSome then bl else al,bb.or ab,st,hp,bv.or av,bd.or ad,s,e,x,d,i,w1⟩,?_,rfl,rfl,rfl,rfl,rfl,st1,st2,hp1,hp2,sv,ev,xv,dv,iv,rfl⟩
  cases bn <;> cases bb <;> cases bv <;> cases bd <;>
    simp [core.option.Option.is_some,str,hpr,sr,er,xr,dr,ir,uncurry]

#print axioms override_exact
#print axioms said_exact
#print axioms used_exact
#print axioms merge_exact
end ModuleSizes
