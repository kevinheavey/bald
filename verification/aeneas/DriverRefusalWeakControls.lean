import SymbolStepCases
import LoopRounds

namespace LinkReference.Equivalence.DriverRefusalWeak.Controls
open Aeneas Aeneas.Std Result bald_resolve_walk
open SymbolStepCases (list file table reports)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def undefined (weak : Bool) :=
  { SymbolStepCases.symbol (if weak then 0x20#u8 else 0x10#u8) with st_shndx := 0#u16 }

private def object (weak : Bool) :=
  { file 0#u32 (undefined weak) with origin := ⟨0#u32,0#u32,0#u32⟩ }

private def source (weak : Bool) : Inputs (σ := Unit) :=
  ⟨list [object weak] (by simp),list [none],⟨false,false⟩⟩

private def initial : ShardNotes :=
  ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩

private theorem runBind {α β : Type} {m : Result α} {k : α → Result β} {x y}
    (one : m = ok x) (two : k x = ok y) : (m >>= k) = ok y := by
  rw [one,bind_tc_ok,two]

private theorem nextRound {α β : Type} {body : α → Result (ControlFlow α β)}
    {x y z} (first : body x = ok (.cont y)) (rest : loop body y = ok z) :
    loop body x = ok z := (LoopRounds.more first).trans rest

private theorem firstFile {msg} :
    core.option.Option.expect
      (U32.checked_add (UScalar.cast UScalarTy.U32 0#usize) bald_resolve_types.StrongReference.FILE_BASE)
      msg = ok 3#u32 := by
  have cast : UScalar.cast UScalarTy.U32 0#usize = 0#u32 := by scalar_tac
  rw [cast,bald_resolve_types.StrongReference.FILE_BASE]
  have spec := U32.checked_add_bv_spec 0#u32 3#u32
  cases eq : U32.checked_add 0#u32 3#u32 with
  | none => simp [eq,U32.max,U32.numBits] at spec
  | some z =>
    rw [eq] at spec
    have h : z = 3#u32 := by have := spec.2.1; scalar_tac
    rw [h]
    rfl

private theorem taken (weak : Bool) :
    ∃ out, visit table reports (source weak) (0#usize,object weak) 0#usize (none,false)
      none (list []) initial [] = ok out ∧
      ∃ g, out.1 = some g ∧ g.rank = 0#u8 ∧ g.def = .WeakUndef ∧
        g.strong = (if weak then 0#u32 else 3#u32) ∧ out.2.2.2 = [] := by
  cases weak
  all_goals
    apply Exists.intro
    apply And.intro
    · repeat' first
        | with_reducible rfl
        | with_reducible_and_instances apply runBind
        | with_unfolding_all apply runBind
        | with_unfolding_all rfl
        | exact firstFile
    · exact ⟨_,rfl,rfl,rfl,by with_unfolding_all rfl,rfl⟩

#print axioms taken

/-- Changing only the binding of a plain undefined symbol keeps the same
rank and definition but removes the encoded file reference. -/
theorem undefinedWalk (weak : Bool) :
    ∃ out, walk_shard table reports (source weak) none (list []) initial [] = ok out ∧
      ∃ g, out.1 = some g ∧ g.rank = 0#u8 ∧ g.def = .WeakUndef ∧
        g.strong = (if weak then 0#u32 else 3#u32) ∧ out.2.2.2 = [] := by
  obtain ⟨⟨t,s,n,r⟩,ran,flag⟩ := taken weak
  obtain ⟨i,iv,one⟩ := LoopRounds.number 0#usize 1#usize (by simp)
  have last := LoopRounds.noNumber i 1#usize (by simp [iv])
  refine ⟨(t,s,n,r),?_,flag⟩
  unfold walk_shard walk_shard_loop
  apply nextRound
  · apply runBind one
    apply runBind
    · apply runBind rfl
      apply runBind rfl
      apply runBind rfl
      apply runBind rfl
      apply runBind rfl
      apply nextRound
      · apply runBind one
        apply runBind ran
        rfl
      · apply LoopRounds.last
        apply runBind last
        rfl
    · rfl
  · apply LoopRounds.last
    apply runBind last
    rfl

#print axioms undefinedWalk

end LinkReference.Equivalence.DriverRefusalWeak.Controls
