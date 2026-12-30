import MachoInputBytes
import MachoReadCommands

/-! All load commands. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open MachoLink.Read (readHeader readCommands Command)
namespace MachoInput
-- Some steps are needed in only one of the two overflow modes.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The commands were read one after another. -/
inductive Steps (σ : Type) [Foreign σ] [Calls σ] (nm : Str) (d : Slice Std.U8) (hdr : bald_macho_types.MachHeader64) : Tables → List Command → Tables → Prop
  | nil {t} : Steps σ nm d hdr t [] t
  | cons {t t1 t2 c rest code s} (is : code.val = c.code) (data : bytes s.val = c.data) (run : read_command (σ := σ) nm d hdr code s t = ok (.Ok (),t1))
      (more : Steps σ nm d hdr t1 rest t2) : Steps σ nm d hdr t (c :: rest) t2

theorem loop_steps (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {size : Nat} : ∀ {cs : List Command} {n p : Nat}
    {t t' : Tables} {it : bald_macho_read.Commands} {o}, Standing d.val size n p it → MachoLink.Read.Walk (bytes (field d.val 32 size)) n p cs →
    read_commands_loop (σ := σ) nm d hdr t it = ok (t',o) → (o = none ∧ Steps σ nm d hdr t cs t') ∨ ∃ e, o = some (.Err e) := by
  intro cs
  induction cs with
  | nil =>
    intro n p t t' it out at_ walk h
    unfold read_commands_loop at h
    rw [loop] at h
    peel h with r step
    unfold read_commands_loop.body at step
    peel step with x go
    obtain ⟨o,it'⟩ := x
    rcases next_ok pods.toReads at_ walk go with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,no,_⟩
    · cases same step
      cases same h
      exact .inl ⟨rfl,.nil⟩
    · cases no
  | cons c rest ih =>
    intro n p t t' it out at_ walk h
    unfold read_commands_loop at h
    rw [loop] at h
    peel h with r step
    unfold read_commands_loop.body at step
    peel step with x go
    obtain ⟨o,it'⟩ := x
    rcases next_ok pods.toReads at_ walk go with ⟨no,_⟩ | ⟨off,lc,s,c',rest',q,m,same_,rfl,is,data,more,after⟩
    · cases no
    · cases same_
      peel step with y run
      obtain ⟨r1,t1⟩ := y
      peel step with cf tried
      rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · cases same step
        exact (ih after more h).imp_left fun ⟨e,all⟩ => ⟨e,.cons is data run all⟩
      · peel step with r2 back
        cases same step
        cases same h
        obtain ⟨e,rfl⟩ := residual_is back
        exact .inr ⟨e,rfl⟩

theorem commands_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {t : Tables} {head : MachoLink.Read.Header}
    (is : HeaderOf d.val hdr) (lean : readHeader (bytes d.val) = .ok head) (h : read_commands (σ := σ) nm d hdr = ok (.Ok t)) :
    ∃ t0, Tables.Insts.CoreDefaultDefault.default = ok t0 ∧ Steps σ nm d hdr t0 head.commands.toList t := by
  unfold read_commands at h
  peel h with t0 fresh
  refine ⟨t0,fresh,?_⟩
  peel h with r found
  peel h with cf tried
  rcases branched.mp tried with ⟨it,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual_ok h).elim
  dsimp only at h
  obtain ⟨_,_,at_,walk⟩ := iter_ok is lean found
  peel h with x go
  obtain ⟨t1,o⟩ := x
  rcases loop_steps pods at_ walk go with ⟨rfl,all⟩ | ⟨e,rfl⟩
  · cases same h
    exact all
  · cases same h

#print axioms commands_ok

end MachoInput
