import ArgsElfFormats
import LiteralText

/-! `--pack-dyn-relocs` and glibc's RELR switch. -/
open Aeneas Aeneas.Std Result
namespace bald_args_elf_formats
open relocation_packing
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

/-- The tables that a mode asks for: RELR, Android's packed relocations, and glibc's RELR dependency. -/
def tables (mode : Str) : Option (Bool × Bool × Bool) :=
  if mode = toStr "none" then some (false,false,false)
  else if mode = toStr "android" then some (false,true,false)
  else if mode = toStr "relr" then some (true,false,false)
  else if mode = toStr "android+relr" then some (true,true,false)
  else none

def seen (p : ResolvedPacking) : Result (Bool × Bool × Bool) := do
  let relr ← p.relr
  let android ← p.android
  let glibc ← p.glibc
  ok (relr,android,glibc)

/-- A stored mode gives its tables, or the text to complain about. glibc's switch wins over any mode. -/
def Holds (p : PackingFormat) (mode : Str) : Prop := ∀ glibc : Bool,
  if glibc then ∃ r, p.resolve true = ok (.Ok r) ∧ seen r = ok (true,false,true)
  else match tables mode with
    | some t => ∃ r, p.resolve false = ok (.Ok r) ∧ seen r = ok t
    | none => p.resolve false = ok (.Err mode)

private theorem seen_all (r : ResolvedPacking) : seen r = ok (match r with
    | .None => (false,false,false) | .Android => (false,true,false) | .Relr => (true,false,false)
    | .AndroidRelr => (true,true,false) | .Glibc => (true,false,true)) := by
  cases r <;> simp [seen,ResolvedPacking.relr,ResolvedPacking.android,ResolvedPacking.glibc,
    ResolvedPacking.Insts.CoreCmpPartialEqResolvedPacking.eq,Discriminant.read_discriminant,ResolvedPacking.read_discriminant]

/-- One option. GNU mode refuses an unknown mode and keeps the earlier one. -/
theorem strict (p : PackingFormat) (mode : Str) (unknown : tables mode = none) : p.set mode false = ok (.Err mode,p) := by
  unfold tables at unknown
  unfold PackingFormat.set
  split_ifs at unknown with a b c d
  simp [a,b,c,d]

private theorem stored (p : PackingFormat) (mode : Str) (valid : mode.utf8.IsValidUTF8) :
    ∃ q, p.set mode true = ok (.Ok (),q) ∧ Holds q mode := by
  unfold PackingFormat.set
  simp only [core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,ite_true]
  by_cases a : mode = toStr "none"
  · refine ⟨.None,by simp [a],fun glibc => ?_⟩
    cases glibc <;> simp [tables,a,PackingFormat.resolve,seen_all]
  by_cases b : mode = toStr "android"
  · refine ⟨.Android,by rw [ite_eq_right a]; rw [ite_eq_left b],fun glibc => ?_⟩
    have a' : ¬ toStr "android" = toStr "none" := b ▸ a
    cases glibc <;> simp only [tables,b,a',PackingFormat.resolve] <;> simp [seen_all]
  by_cases c : mode = toStr "relr"
  · refine ⟨.Relr,by rw [ite_eq_right a]; rw [ite_eq_right b]; rw [ite_eq_left c],fun glibc => ?_⟩
    have a' : ¬ toStr "relr" = toStr "none" := c ▸ a
    have b' : ¬ toStr "relr" = toStr "android" := c ▸ b
    cases glibc <;> simp only [tables,c,a',b',PackingFormat.resolve] <;> simp [seen_all]
  by_cases d : mode = toStr "android+relr"
  · refine ⟨.AndroidRelr,by rw [ite_eq_right a]; rw [ite_eq_right b]; rw [ite_eq_right c]; rw [ite_eq_left d],fun glibc => ?_⟩
    have a' : ¬ toStr "android+relr" = toStr "none" := d ▸ a
    have b' : ¬ toStr "android+relr" = toStr "android" := d ▸ b
    have c' : ¬ toStr "android+relr" = toStr "relr" := d ▸ c
    cases glibc <;> simp only [tables,d,a',b',c',PackingFormat.resolve] <;> simp [seen_all]
  · obtain ⟨t,make,view⟩ := Str.owned_borrow mode valid
    refine ⟨.Invalid t,by simp only [a,b,c,d,ite_false,make,bind_ok,bind_tc_ok],fun glibc => ?_⟩
    have view : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t = ok mode := view
    cases glibc <;> simp [tables,a,b,c,d,PackingFormat.resolve,seen_all,view]

/-- LLD stores any mode and looks only at the last one, once glibc's switch has settled. -/
theorem history (p : PackingFormat) (modes : List Str) (last : Str) (valid : ∀ m ∈ modes ++ [last], m.utf8.IsValidUTF8) :
    ∃ q, (modes ++ [last]).foldlM (fun (p : PackingFormat) mode => do
        let (_,p) ← p.set mode true
        ok p) p = ok q ∧ Holds q last := by
  have all : ∀ (modes : List Str) (p : PackingFormat), (∀ m ∈ modes, m.utf8.IsValidUTF8) → ∃ q,
      modes.foldlM (fun (p : PackingFormat) mode => do
        let (_,p) ← p.set mode true
        ok p) p = ok q := by
    intro modes
    induction modes with
    | nil => exact fun p _ => ⟨p,rfl⟩
    | cons m modes ih =>
      intro p valid
      obtain ⟨q,run,_⟩ := stored p m (valid m (by simp))
      obtain ⟨r,rest⟩ := ih q fun m mem => valid m (by simp [mem])
      exact ⟨r,by simpa [run] using rest⟩
  obtain ⟨m,run⟩ := all modes p fun m mem => valid m (by simp [mem])
  obtain ⟨q,step,holds⟩ := stored m last (valid last (by simp))
  exact ⟨q,by rw [List.foldlM_append,run]; simp [step],holds⟩

/-- Without any option there is no packing. -/
theorem unset : Holds .None (toStr "none") := by
  intro glibc
  cases glibc <;> simp [tables,PackingFormat.resolve,seen_all]

/-- LLD only refuses an unknown mode if it is the last one. -/
theorem history_example : ∃ q, ([toStr "android",toStr "zstd"] ++ [toStr "relr"]).foldlM (fun (p : PackingFormat) mode => do
    let (_,p) ← p.set mode true
    ok p) .None = ok q ∧ Holds q (toStr "relr") :=
  history .None _ _ (by simp only [List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
                        decide +kernel)

theorem strict_example : PackingFormat.set .Relr (toStr "zstd") false = ok (.Err (toStr "zstd"),.Relr) :=
  strict _ _ (by simp [tables,LiteralText.toStr_inj])

#print axioms history
#print axioms strict
#print axioms unset
#print axioms history_example
#print axioms strict_example
end bald_args_elf_formats
