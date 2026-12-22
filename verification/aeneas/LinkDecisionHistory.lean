import LinkDecisionSource
import LinkPatchEvidence

/-! Relate translated dispatcher calls to the complete pre-validation
comparison trace, including skipped sections. Every scan sees the
same prior file. The resulting operations run in producer order. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result Relr Relr.Elf Relr.Store LinkHistoryNative

def tag (p : Request) (n : Std.Usize) (answer : PatchPolicy.bald_input_patch_compare.Comparison) :=
  (if p.sec.executable then 3 else 0) + (choice (p.job n) answer).tag

def writesOf (p : Request) (n : Std.Usize) (answer : PatchPolicy.bald_input_patch_compare.Comparison) :=
  (choice (p.job n) answer).writes (p.job n).copy

inductive Trace (old : Block) : List Decision.Source → List Nat → List Write → Prop where
  | nil : Trace old [] [] []
  | call {p n answer ss tags ws}
      (ready : Ready p n) (same : p.prior = old) (called : run p = ok answer)
      (tail : Trace old ss tags ws) :
      Trace old (p.source n :: ss) (tag p n answer :: tags) (writesOf p n answer ++ ws)

theorem Trace.determined {old src flags ws} (t : Trace old src flags ws) :
    flags = src.map (Decision.report (memory old)) ∧ ws = Decision.select (memory old) src := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | @call p n answer ss tags ws ready same ran _ ih =>
    obtain ⟨result,call,effect⟩ := dispatch ready
    rw [ran,Result.ok.injEq] at call
    subst result
    simp only [tag,writesOf,effect,same,ih.1,ih.2,Decision.select,List.flatMap_cons,List.map_cons]
    exact ⟨rfl,rfl⟩

def Tables (ss : List Decision.Source) :=
  ∀ s ∈ ss, s.copy.windows.length ≤ Std.Usize.max

theorem trace {old : ByteArray} (host : old.size ≤ Std.Usize.max)
    {ss : List Decision.Source} (small : Tables ss)
    (safe : Parallel.prepare old.size (ss.map Decision.Source.copy)) :
    Trace (Field.buffer old host) ss (ss.map (Decision.report (bytes old))) (Decision.select (bytes old) ss) := by
  have all := (Parallel.checked safe).1
  clear safe
  induction ss with
  | nil => exact .nil
  | cons s ss ih =>
    obtain ⟨size,sorted,oct⟩ := all s.copy (by simp)
    have tail := ih (fun x mem => small x (by simp [mem])) (fun c mem => all c (by simp [mem]))
    obtain ⟨p,n,ready,prior,src⟩ := realize host size sorted oct (small s (by simp))
    obtain ⟨answer,ran,effect⟩ := dispatch ready
    have step := Trace.call ready prior ran tail
    rw [prior,before] at effect
    subst s
    simp only [tag,writesOf,effect] at step
    exact step

theorem publication {last v r record old data notes cache side file raw flags out}
    (c : Publication last v r record .patch (.patch old data) notes cache side file)
    (made : Decision.run old raw flags data = .ok out) (host : old.size ≤ Std.Usize.max) :
    last = some old ∧ out = file ∧ ∃ ss fs,
      Decision.Verified old raw flags data file ss ∧ c.Fields fs ∧
      (Tables ss → ∃ ws fit,
        Trace (Field.buffer old host) ss (Relr.Store.read (bytes flags) 0 flags.size) ws ∧
        program data old.size = .ok ws ∧
        Field.Steps (Field.buffer old host) ws (Field.buffer file fit) ∧
        ∀ f ∈ fs, Supplies (bytes old) ws f) := by
  obtain ⟨prior,output,ss,fs,h,fields,writes,_⟩ := Decision.publication c made
  refine ⟨prior,output,ss,fs,h,fields,fun small => ?_⟩
  obtain ⟨_,_,_,room,_⟩ := program_exact h.validated
  obtain ⟨fit,ran⟩ := Field.execute h.wrote room host
  exact ⟨_,fit,h.decisions.symm ▸ trace host small h.whole.safe,h.validated,ran,writes⟩

end LinkPatch.Scan
#print axioms LinkPatch.Scan.Trace.determined
#print axioms LinkPatch.Scan.trace
#print axioms LinkPatch.Scan.publication
