import LinkPatchSelection
import LinkReferenceAgreement

/-! Prove the effect of a section program *before* running the writer.
Look up each physical byte of the new reference fields in the source
sections or the preceding ELF file. No candidate executable, emitted
stores or publication trace enters the compatibility check. -/
namespace LinkPatch.Selection
open Relr Relr.Elf Relr.Store LinkPlan LinkLayout LinkReference LinkObjects

def owns (p : Nat) (c : Copy) := decide (c.base ≤ p ∧ p < c.base + c.input.length)

def projected (f : File) (ops : List Copy) (p : Nat) : Nat :=
  match ops.find? (owns p) with
  | none => f p
  | some c =>
    let i := p - c.base
    if protectedAt c.windows i then f p else c.input[i]?.getD 0

theorem readback {ops : List Copy} {n} (safe : Parallel.prepare n ops) (f : File) :
    queue f (ops.flatMap Copy.writes) = projected f ops := by
  funext p
  unfold projected
  cases h : ops.find? (owns p) with
  | none =>
    apply Parallel.untouched safe
    intro c m
    have miss := List.find?_eq_none.mp h c m
    simp only [owns,decide_eq_true_eq] at miss
    omega
  | some c =>
    have mem := List.mem_of_find?_eq_some h
    have hit := List.find?_some h
    simp only [owns,decide_eq_true_eq] at hit
    have inRange : p-c.base < c.input.length := by omega
    have byte := Parallel.inside safe f mem _ inRange
    rw [Nat.add_sub_of_le hit.1] at byte
    simpa only [List.getElem?_eq_getElem inRange,Option.getD_some] using byte

def fields (j : Job) (l : Layout) := plan j.source l (oracle j.source.input)

def preflight (old : ByteArray) (bs : List Body) (j : Job) (l : Layout) : Bool :=
  ready old bs && LinkResolve.valid j.source.input && covered j.source l &&
  checkFields old.size (fields j l) &&
  (fields j l).all fun f => decide (Holds (projected (bytes old) (bs.map Body.copy)) f)

structure Repair (old : ByteArray) (bs : List Body) (j : Job) (l : Layout) (out : ByteArray) : Prop where
  wrote : ByteStore.batch old (requests (bytes old) bs) = some out
  size : out.size = old.size
  content : bytes out = projected (bytes old) (bs.map Body.copy)
  valid : ValidAt j.source l out
  schedule : ∀ stride (ws : List Write), ws.Perm (splitAll stride (requests (bytes old) bs)) →
    ByteStore.batch old ws = some out

variable {old : ByteArray} {bs : List Body} {j : Job} {l : Layout}

theorem repair (pass : preflight old bs j l) : ∃ out, Repair old bs j l out := by
  simp only [preflight,Bool.and_eq_true,LinkResolve.valid_exact,checkFields_iff,List.all_eq_true,
    decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨ok,valid⟩,placed⟩,allowed⟩,holds⟩ := pass
  obtain ⟨b,made,size,effect,schedule⟩ := execute ok
  have content := effect.trans (readback ((Bool.and_eq_true ..).mp ok).1 _)
  refine ⟨b,made,size,content,⟨valid,placed,⟨?_,?_⟩,rfl⟩,schedule⟩
  · change Allowed b.size (fields j l)
    rwa [size]
  · change ∀ f ∈ fields j l, Holds (bytes b) f
    rwa [content]

theorem agreement {req ref} (parsed : prepare req = .ok j) (linked : link req = .ok ref)
    (pass : preflight old bs j l) :
    ∃ out, Repair old bs j l out ∧
      Agree j.source (observed j.source l out) (observed j.source (layout j) ref) := by
  obtain ⟨k,h,cert⟩ := link_correct linked
  rw [parsed] at h
  cases h
  obtain ⟨out,ok⟩ := repair pass
  exact ⟨out,ok,agree ok.valid cert.2⟩

end LinkPatch.Selection
