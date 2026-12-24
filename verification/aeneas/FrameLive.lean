import EhFrameRuns
import Straight

/-! An FDE stays exactly if the link keeps the code that it describes, whatever FDEs came before. -/
open Aeneas Aeneas.Std Result bald_eh_frame_runs
namespace FrameLive

variable {T : Type} {inst : live.Targets T} {t : T} {here there : Std.U32 → Option Bool} {fixed : Std.U32 → Bool}

/-- What the lookups say of each local and global symbol: whether its section is dropped, if it has one. `fixed` says whether it is
absolute. -/
def Says (inst : live.Targets T) (t : T) (here there : Std.U32 → Option Bool) (fixed : Std.U32 → Bool) : Prop :=
  ∀ s, inst.own t s = ok (here s) ∧ inst.global t s = ok (there s) ∧ inst.absolute t s = ok (fixed s)

/-- Whether the FDE for code at symbol `s` stays, where globals begin at `first`. -/
def stays (here there : Std.U32 → Option Bool) (fixed : Std.U32 → Bool) (first : Nat) (lld : Bool) (s : Std.U32) : Bool :=
  if s.val < first then match here s with
    | some d => !d
    | none => !lld && s != 0#u32
  else if s = 0#u32 ∨ lld = true ∧ fixed s = true then false
  else match there s with
    | some d => !d
    | none => !lld

/-- For code in a section, only that section matters: the reference keeps an FDE if the section of its symbol is linked. -/
theorem in_section {first : Nat} {lld : Bool} {s : Std.U32} {d : Bool} (local_ : s.val < first) (is : here s = some d) :
    stays here there fixed first lld s = !d := by
  unfold stays
  rw [ite_eq_left local_,is]

theorem keeps_exact (told : Says inst t here there fixed) (s : Std.U32) (first : Std.Usize) (lld : Bool) :
    live.keeps inst t s first lld = ok (stays here there fixed first.val lld s) := by
  obtain ⟨a,b,c⟩ := told s
  have cast : (UScalar.cast .Usize s : Std.Usize).val = s.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have order : (UScalar.cast .Usize s : Std.Usize) < first ↔ s.val < first.val := by
    change _ < first.val ↔ _
    rw [cast]
  unfold live.keeps stays
  simp only [lift,bind_ok,order,a,b,c]
  by_cases low : s.val < first.val
  · simp only [low,ite_true]
    cases lld <;> cases here s <;> simp
  · simp only [low,ite_false]
    by_cases zero : s = 0#u32 <;> cases lld <;> cases fixed s <;> cases there s <;> simp [zero]

/-- The remembered answer is right. -/
def Right (answer : Std.U32 → Bool) : live.Last → Prop
  | none => True
  | some (s,k) => k = answer s

theorem last_exact (told : Says inst t here there fixed) (first : Std.Usize) (lld : Bool) (l : live.Last)
    (right : Right (stays here there fixed first.val lld) l) (s : Std.U32) :
    ∃ l', live.Last.keeps inst l t s first lld = ok (stays here there fixed first.val lld s,l') ∧ Right (stays here there fixed first.val lld) l' := by
  have fresh := keeps_exact told s first lld
  unfold live.Last.keeps
  cases l with
  | none => exact ⟨some (s,_),by simp only [fresh,bind_ok],rfl⟩
  | some p =>
    obtain ⟨last,k⟩ := p
    by_cases same : last = s
    · subst same
      have right : k = _ := right
      exact ⟨some (last,k),by simp only [uncurry_apply_pair,ite_true,← right],right⟩
    · exact ⟨some (s,_),by simp only [uncurry_apply_pair,same,ite_false,fresh,bind_ok],rfl⟩

/-- The answers for the FDEs of one file, in order. -/
def answers (inst : live.Targets T) (t : T) (first : Std.Usize) (lld : Bool) : live.Last → List Std.U32 → Result (List Bool)
  | _, [] => ok []
  | l, s :: ss => do
    let (k,l) ← live.Last.keeps inst l t s first lld
    let ks ← answers inst t first lld l ss
    ok (k :: ks)

/-- **The remembered symbol changes no answer**: each FDE stays or goes by its own symbol. -/
theorem answers_exact (told : Says inst t here there fixed) (first : Std.Usize) (lld : Bool) : ∀ (ss : List Std.U32) (l : live.Last),
    Right (stays here there fixed first.val lld) l → answers inst t first lld l ss = ok (ss.map (stays here there fixed first.val lld))
  | [], _, _ => rfl
  | s :: ss, l, right => by
    obtain ⟨l',run,right'⟩ := last_exact told first lld l right s
    simp only [answers,run,bind_ok,uncurry_apply_pair,answers_exact told first lld ss l' right',List.map_cons]

#print axioms in_section
#print axioms keeps_exact
#print axioms answers_exact
end FrameLive
