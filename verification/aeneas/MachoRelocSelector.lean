import MachoRelocPointer

/-! A call of `_objc_msgSend$...`. The reference defines these names as symbols
of a file that it makes, one at each stub, and then relocates as usual. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field
namespace MachoRelocSelector
open MachoRelocPointer

variable {N E T : Type} (find : Names N E) {sites : section.Sites T N E} {names : N} {index : Std.Usize}

/-- The answers about an ordinary symbol at `stub`. -/
def at_ (stub : Std.U64) : Names N E :=
  { find with
    imported := fun _ => ok false
    weak_stub := fun _ => ok none
    selector_stub := fun _ => ok none
    address := fun _ => ok (.Ok stub)
    apart := fun _ _ => ok none
    «section» := fun _ => ok none }

theorem unmoved (u : Std.U64) : U64.wrapping_add_signed u 0#i64 = u := by
  apply UScalar.eq_of_val_eq
  have := MachoRelocNames.wrapped u 0#i64
  have small := MachoRelocNames.small64 u
  have zero : (0#i64 : Std.I64).val = 0 := rfl
  omega

/-- Bald treats the call as one of a symbol at the stub, for any addend. -/
theorem arm64_selector {out : Slice Std.U8} {f : Fixup} {v : T} {stub : Std.U64} {b : Bool} (kind : f.kind = 2#u8)
    (imported : find.imported names = ok b) (own : f.addend = 0#i64 → b = false ∧ find.weak_stub names = ok none)
    (selector : find.selector_stub names = ok (some stub)) :
    arm64.apply find sites out f names index v = arm64.apply (at_ find stub) sites out f names index v := by
  have first : arm64.aim find f.kind f.addend names = ok (.Ok (.Cell stub)) := by
    by_cases zero : f.addend = 0#i64
    · obtain ⟨rfl,weak⟩ := own zero
      follow [arm64.aim,kind,imported,selector,weak]
      exact ite_self _
    · follow [arm64.aim,kind,imported,selector,zero]
  have second : arm64.aim (at_ find stub) f.kind f.addend names = ok (.Ok (.Place stub false)) := by
    by_cases zero : f.addend = 0#i64 <;> follow [arm64.aim,kind,at_,place,zero]
  have moved : offset (at_ find stub) stub f.addend names = ok (U64.wrapping_add_signed stub f.addend) := by
    by_cases zero : f.addend = 0#i64
    · simp [offset,zero,unmoved]
    · simp [offset,zero,at_]
  simp only [arm64.apply,first,second,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,moved,lift]
  have no : ∀ g : Bool → Result (core.result.Result Unit (Failure E) × Slice Std.U8 × T),
      (do let b ← (match f.kind with
            | 0#uscalar => ok true
            | 11#uscalar => ok true
            | _ => ok false : Result Bool)
          g b) = g false := by
    intro g
    split
    · rename_i h; rw [kind] at h; exact absurd h (by decide)
    · rename_i h; rw [kind] at h; exact absurd h (by decide)
    · simp only [bind_ok]
  exact ((no _).trans (by simp only [Bool.false_eq_true,ite_false])).symm

theorem x64_selector {out : Slice Std.U8} {f : Fixup} {stub : Std.U64} {b z : Bool} (kind : f.kind = 2#u8)
    (starts : x86_64.starts out f.at = ok z)
    (imported : find.imported names = ok b) (own : z = true → b = false ∧ find.weak_stub names = ok none)
    (selector : find.selector_stub names = ok (some stub)) :
    x86_64.apply find out f names = x86_64.apply (at_ find stub) out f names := by
  have first : x86_64.aim find out f names = ok (.Ok (.Cell stub)) := by
    cases z with
    | true =>
      obtain ⟨rfl,weak⟩ := own rfl
      follow [x86_64.aim,kind,starts,imported,selector,weak]
    | false => follow [x86_64.aim,kind,starts,imported,selector]
  have second : x86_64.aim (at_ find stub) out f names = ok (.Ok (.Place stub false)) := by
    cases z <;> follow [x86_64.aim,kind,starts,at_,place]
  have data : ¬f.kind = bald_macho_types.X86_64_RELOC_UNSIGNED := by rw [kind,bald_macho_types.X86_64_RELOC_UNSIGNED]; decide
  simp only [x86_64.apply,first,second,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,data,ite_false]
  have kept : x86_64.relax E out f (.Cell stub) = x86_64.relax E out f (.Place stub false) := by simp [x86_64.relax]
  have aims (a : Std.I64) (input : Std.U64) :
      x86_64.target find (.Cell stub) a input names = x86_64.target (at_ find stub) (.Place stub false) a input names := by
    by_cases zero : a = 0#i64 <;> simp [x86_64.target,at_,zero]
  simp only [x86_64.store,kept,aims]

#print axioms arm64_selector
#print axioms x64_selector

end MachoRelocSelector
