import DriverDriveMemberInputs
import DriverDriveMemberMir
import DriverDriveSites

/-! Specialize DriverDriveSites.Aux.member on the actual direct worker
batch. The original leaf is retained outside the recognized MIR path.
The implicit-argument call is a separate leaf. -/
namespace LinkReference.Equivalence.DriverDriveMember
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverFreshExits (Fresh argv)
open CoreLink (Files)

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {ε G P R D L : Type}

def call (raw : G → Inputs (BaldStage.Parsed τ)) (g : G) :
    Option (Except ε Unit × G) :=
  Mir.execute Mir.append Mir.callback (fun row => fields row.object) (raw g) g

/-- Erase the Rust unit only after observing the returned result. Keep
the batch carried by the execution, including unprojected fields. -/
def project (s : Aux ε G) (raw : G → Inputs (BaldStage.Parsed τ)) : Aux ε G :=
  { s with member := fun g =>
      match call (ε := ε) raw g with
      | some (.ok (),g') => .ok g'
      | some (.error e,_) => .error e
      | none => s.member g }

theorem returned (s : Aux ε G) (raw : G → Inputs (BaldStage.Parsed τ))
    {g first rest} (batch_ : raw g = first :: rest)
    (x86 : (fields first.object).1 = 62) :
    call (ε := ε) raw g = some (.ok (),g) ∧ (project s raw).member g = .ok g ∧
    localRun nonRel Op.implied g ((project s raw).member g) = some (.ok g) := by
  have h : call (ε := ε) raw g = some (.ok (),g) := by
    unfold call
    rw [batch_]
    exact Mir.unchanged _ _ _ _ x86
  have same : (project s raw).member g = .ok g := by simp only [project,h]
  exact ⟨h,same,by rw [memberReturn,same]⟩

variable {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  {i : BaldStage.Inner} {src : Bald.Source τ} {fs : Files} {x : BaldStage.Settings}
  {r : Native (Bald.Types i τ) ε G P R D L} {state : DriverFreshExits.State}

/-- Expansion succeeds and the first result is at index zero, not just
somewhere in the batch. No load, resolution or finish hypothesis. -/
theorem reached (layouts : bald_input_parse.Layouts σ)
    (fresh : Fresh fs state) (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
    (s : Aux ε G) (raw : G → Inputs (BaldStage.Parsed τ)) (workers : Workers r src fs x raw) :
    ∃ g a b u v, r.expand fs argv = .ok g ∧
      (raw g)[0]? = some ⟨"a.o",a,u⟩ ∧ (raw g)[1]? = some ⟨"b.o",b,v⟩ ∧
      (raw g).length = 2 ∧
      Mir.first Mir.callback (fun row => fields row.object) (raw g) =
        some (some (62,u.file.big_endian)) ∧
      call (ε := ε) raw g = some (.ok (),g) ∧ (project s raw).member g = .ok g ∧
      localRun nonRel Op.implied g ((project s raw).member g) = some (.ok g) := by
  obtain ⟨g,a,b,u,v,run,left,plain,_,one,_,eq⟩ := ordered fresh reads raw workers
  have x86 := firstMachine layouts plain (lead a u left one)
  refine ⟨g,a,b,Bald.stamp src.origin 0 u,Bald.stamp src.origin 1 v,run,
    by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,?_,returned s raw eq x86⟩
  rw [eq,Mir.head]
  exact congrArg (fun n => some (some (n,u.file.big_endian))) x86

theorem member (layouts : bald_input_parse.Layouts σ)
    (fresh : Fresh fs state) (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
    (s : Aux ε G) (raw : G → Inputs (BaldStage.Parsed τ)) (workers : Workers r src fs x raw)
    (g : G) (expanded : r.expand fs argv = .ok g) : (project s raw).member g = .ok g := by
  obtain ⟨g',_,_,_,_,run,_,_,_,_,_,same,_⟩ := reached layouts fresh reads lead s raw workers
  cases run.symm.trans expanded
  exact same

/-- The direct clause now has only the independent implicit-argument
obligation left. The other caller observations are exactly those of
DriverDriveSites.intake. -/
def intake (layouts : bald_input_parse.Layouts σ)
    (fresh : Fresh fs state) (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
    (s : Aux ε G) (raw : G → Inputs (BaldStage.Parsed τ)) (workers : Workers r src fs x raw)
    (ready : s.setup fs argv = .ok ())
    (implicitArgs : ∀ g, r.expand fs argv = .ok g → s.implicitArgs g = .ok ())
    (plain : ∀ g p e, r.expand fs argv = .ok g → r.load g = .ok p →
      r.finish p = .error e → s.quotes e = false)
    (loaded : ∀ g, r.expand fs argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object) :
    Intake (DriverDriveSites.project r (project s raw) fs) (Bald.front i src) fs x :=
  DriverDriveSites.intake r (project s raw) fs (Bald.front i src) x raw ready
    (fun g h => ⟨implicitArgs g h,member layouts fresh reads lead s raw workers g h⟩)
    plain workers loaded

#print axioms returned
#print axioms reached
#print axioms member
#print axioms intake
end LinkReference.Equivalence.DriverDriveMember
