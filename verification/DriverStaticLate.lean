import DriverOwesJoinStatic
import DriverStaticTableJoin
import DriverFileNoFrames

/-! Join the five late owners on one reader result. An empty startup
relocation interval imposes no emptiness requirement on constructors. -/
namespace LinkReference.Equivalence.DriverOwesJoin
open SystemLink.Meaning

structure StaticLate (c : Case) (b : ByteArray) : Prop where
  layout : Layout c
  contents : Contents c
  empty : ∃ a, c.places.startup = some (a,a)
  static : c.options.static = true
  kind : c.view.kind = 2
  interp : c.view.interp = none
  count : c.places.count = 0
  arrays : StaticNoDynamic.EmptyArrays c ∨ DriverCtorOrder.Arrays c
  frames : (c.options.frameHeader = false ∧
      (c.present.all fun x => !SystemLink.Frames.named (c.data x.1)) = true) ∨
    (DriverFileNoFrames.Absent c.program ∧ DriverOpenStatic.Headers b ∧ DriverFileNoFrames.ZeroCount b)
  quiet : TraceCoverage.quiet c = true
  bare : TraceCoverage.bare c.view = true

/-- Old witnesses need no new facts about headers or array boundary symbols. -/
theorem Static.toLate {c : Case} (h : Static c) (b : ByteArray) : StaticLate c b := by
  refine ⟨h.layout,h.contents,h.empty,?_,h.fixed.kind,h.fixed.interp,h.fixed.count,
    .inl h.fixed.arrays,.inl ⟨h.disabled,h.absent⟩,h.quiet,h.bare⟩
  rw [SystemLink.Options.static,h.fixed.exec,h.fixed.noLoader]
  rfl

theorem StaticLate.five {c : Case} {b : ByteArray} (h : StaticLate c b)
    (opened : File.open b c.places.startup = .ok c.file) : Five c := by
  obtain ⟨a,empty⟩ := h.empty
  refine ⟨h.layout.delivers,?_,h.contents.delivers opened empty,?_,
    TraceCoverage.delivers h.quiet h.bare⟩
  · apply (DriverStaticTableJoin.tables_iff h.static opened empty).mpr
    rw [empty] at opened
    have read := (DriverStaticTableJoin.reads (c := c) opened).1
    obtain ⟨_,tags,_,_⟩ := StaticNoDynamic.startup opened
    refine ⟨?_,(DriverNoInterpreter.noInterp_iff opened).mp h.interp,h.count,?_,?_⟩
    · rw [Short.num_eq,← read.kind,h.kind]
    · simp [DriverStaticTableJoin.records]
    · rcases h.arrays with none_ | placed
      · exact StaticNoDynamic.constructors tags none_
      · exact DriverCtorOrder.constructors tags placed
  · rcases h.frames with ⟨off,absent⟩ | ⟨inputs,headers,zero⟩
    · exact unwinding off absent
    · exact DriverFileNoFrames.opened (w := c.places) inputs headers h.empty (fun _ => zero) opened

theorem StaticLate.owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (facts : ∀ files args p extra kept x t l b,
      Ready s m files args p extra kept x t l → s.write x t l = some b →
      ∃ f, File.open b (m.places t l).startup = .ok f ∧
        StaticLate ⟨p.grown extra,m.places t l,f⟩ b) :
    ∀ stage, Owes s m stage := by
  apply ofWrite
  intro files args p extra kept x t l b ready written
  obtain ⟨f,opened,h⟩ := facts files args p extra kept x t l b ready written
  exact ⟨f,opened,h.five opened⟩

#print axioms Static.toLate
#print axioms StaticLate.five
#print axioms StaticLate.owes
end LinkReference.Equivalence.DriverOwesJoin
