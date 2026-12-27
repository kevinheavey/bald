import DriverDriveMemberHeader
import DriverProductionRootBald

/-! Identify the first element seen by append_member from the fresh
direct workers. Positions refer to the operands, including when their
bytes coincide. Only the leading object needs a machine observation. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace LinkReference.Equivalence.DriverDriveMember
open DriverProductionRoot DriverProductionObserve
open DriverFreshExits (Fresh argv)
open CoreLink (Files)

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]

def fields (u : BaldStage.Parsed τ) : Nat × Bool :=
  (u.file.e_machine.val,u.file.big_endian)

/-- The two field projections for the same object across extractions.
The origin in the output-apply view can be different. -/
def ParsedBy (σ : Type) [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
    (b : ByteArray) (u : BaldStage.Parsed τ) : Prop :=
  ∃ par storage, ∃ (options : bald_input_parse.ParseOptions) (nm : Str)
      (d : Slice Std.U8) (a : bald_input_parse.bald_input_types.ObjectFile (σ := σ)),
    bytes d.val = b ∧ options.lld = false ∧
    bald_input_parse.object_file (σ := σ) par storage nm d options = ok (.Ok (some a)) ∧
    u.file.e_machine = a.e_machine ∧ u.file.big_endian = a.big_endian

theorem stampFields (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
    bald_output_apply_types.bald_input_origin.Origin) (n : Nat) (u : BaldStage.Parsed τ) :
    fields (Bald.stamp origin n u) = fields u := rfl

theorem firstMachine (layouts : bald_input_parse.Layouts σ)
    {b : ByteArray} {u : BaldStage.Parsed τ}
    (plain : DriverFreshExits.plain b) (parsed : ParsedBy σ b u) :
    (fields u).1 = 62 := by
  obtain ⟨par,storage,options,nm,d,a,rfl,gnu,run,copy,_⟩ := parsed
  obtain ⟨_,read⟩ := readOfPlain plain
  change u.file.e_machine.val = 62
  rw [copy]
  exact machine layouts gnu read run

variable {i : BaldStage.Inner} {src : Bald.Source τ} {fs : Files} {x : BaldStage.Settings}
  {ε G P R D L : Type} {r : Native (Bald.Types i τ) ε G P R D L}

/-- This is the workers equation of DriverDriveSites.intake before using
any result from the implied inputs or materialization calls. -/
def Workers (r : Native (Bald.Types i τ) ε G P R D L) (src : Bald.Source τ)
    (fs : Files) (x : BaldStage.Settings) (raw : G → Inputs (BaldStage.Parsed τ)) : Prop :=
  (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
    ((groups (Bald.front i src) fs x).mapM id).map (x,·)

abbrev ReadPair (i : BaldStage.Inner) (src : Bald.Source τ) (fs : Files) (x : BaldStage.Settings) :=
  DriverProductionObserve.Reads (Bald.front i src) fs x (fun u => BaldStage.bytesOf u.file.data)

/-- Link the eager parser of operand zero to a successful GNU object_file.
No policy on the second object's header is needed. -/
def Leading (σ : Type) [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
    (src : Bald.Source τ) (fs : Files) (x : BaldStage.Settings) : Prop :=
  ∀ b u, fs.read "a.o" = some b → src.parse x 0 "a.o" b = some u → ParsedBy σ b u

theorem ordered {state} (fresh : Fresh fs state)
    (reads : ReadPair i src fs x) (raw : G → Inputs (BaldStage.Parsed τ))
    (workers : Workers r src fs x raw) :
    ∃ g a b u v, r.expand fs argv = .ok g ∧ fs.read "a.o" = some a ∧
      DriverFreshExits.plain a ∧ fs.read "b.o" = some b ∧
      src.parse x 0 "a.o" a = some u ∧ src.parse x 1 "b.o" b = some v ∧
      raw g = [⟨"a.o",a,Bald.stamp src.origin 0 u⟩,⟨"b.o",b,Bald.stamp src.origin 1 v⟩] := by
  obtain ⟨a,left,plain⟩ := fresh.left
  obtain ⟨b,right,_⟩ := fresh.right
  obtain ⟨w,one,_⟩ := reads.eager 0 (by decide) a left
  obtain ⟨z,two,_⟩ := reads.eager 1 (by decide) b right
  have made : expand (Bald.front i src) fs x paths =
      some [⟨"a.o",a,w⟩,⟨"b.o",b,z⟩] := by
    refine expand_iff.mpr ⟨rfl,?_⟩
    rintro (_ | _ | k) h
    · exact ⟨a,w,left,one,rfl⟩
    · exact ⟨b,z,right,two,rfl⟩
    · simp [paths] at h
  unfold Workers at workers
  erw [serialGroups (front := Bald.front i src) (fs := fs) (x := x),made] at workers
  cases h : r.expand fs argv with
  | error e => rw [h] at workers; cases workers
  | ok g =>
    rw [h] at workers
    have eq := congrArg Prod.snd (Option.some.inj workers)
    change (src.parse x 0 "a.o" a).map (Bald.stamp src.origin 0) = some w at one
    change (src.parse x 1 "b.o" b).map (Bald.stamp src.origin 1) = some z at two
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp one
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp two
    exact ⟨g,a,b,u,v,rfl,left,plain,right,hu,hv,eq⟩

#print axioms firstMachine
#print axioms ordered
end LinkReference.Equivalence.DriverDriveMember
