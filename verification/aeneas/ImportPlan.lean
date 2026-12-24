import ImportNeeds
import SystemLinkScan

/-! The reference plans the same for a symbol that a shared library defines. -/
set_option linter.unusedSimpArgs false
open bald_reloc_scan_x86_64_imports.bald_layout_types (ImportKind)
open SystemLink SystemLink.Plan
namespace Imports

/-- What the reference plans for what Bald notes. A function has its address in its PLT entry, and data a copy, which one plan
needs only once. -/
inductive Meant (p : Plan) (k : Key) (fn : Bool) (word : Action) : List ImportKind → List Need → Prop
  | call : Meant p k fn word [.PltCall] [.resolver k,.call k]
  | word : Meant p k fn word [.AbsRef] [.resolver k,.field word]
  | function {ks} : ImportKind.Direct ∈ ks → fn = true → Meant p k fn word ks [.resolver k,.call k,.canonical k]
  | copy {ks ns} : ImportKind.Direct ∈ ks → fn = false → (ns = [] ∨ ∃ c, ns = [.copy c]) → Meant p k fn word ks (.resolver k :: ns)

/-- The types that Bald and the reference are compared for: those of a word, of a call and of a reference from the code. -/
def compared : List Nat := [1,2,4,10,11,12,13,14,15,24,25,31]

theorem same_plan (p : Plan) (atom : Nat) (a : Atom) (r : Reloc) (what : Unit → String) (k : Key) {l i : Nat} {fn : Bool} {rule : Rule} {ns : List Need}
    (machine : p.options.machine = .x86) (bound : p.dynamic k = true) (place : p.place k = .shared l i)
    (kind : fn = true ↔ p.link.source.libraries[l]!.symbols[i]!.kind = 2 ∨ p.link.source.libraries[l]!.symbols[i]!.kind = 10)
    (code : r.code ∈ compared) (is : X86.rule r.code = some rule) (plan : p.direct atom a r rule what k = .ok ns) :
    Meant p k fn ⟨.field atom r.offset,.pointer,some k,.constant r.addend⟩ (wants a.data.writes r.code) ns := by
  have eight : p.machine.word = 8 := by simp only [Plan.machine,machine]; rfl
  have fixed {ns} {ks} (w : ImportKind.Direct ∈ ks) (run : p.fix what k = .ok ns) :
      Meant p k fn ⟨.field atom r.offset,.pointer,some k,.constant r.addend⟩ ks (.resolver k :: ns) := by
    simp only [Plan.fix,place,CoreLink.bind_ok,CoreLink.require_ok] at run
    obtain ⟨_,_,run⟩ := run
    split at run
    · rename_i f
      obtain ⟨_,_,run⟩ := run
      cases run
      exact .function w (kind.mpr (by simpa using f))
    · rename_i f
      obtain ⟨_,_,run⟩ := run
      refine .copy w (by cases fn with | false => rfl | true => exact absurd (by simpa using kind.mp rfl) f) ?_
      simp only [needCopy] at run
      split at run
      · cases run; exact .inl rfl
      · simp only [CoreLink.bind_ok,CoreLink.require_ok] at run
        obtain ⟨_,_,_,_,_,_,run⟩ := run
        cases run
        exact .inr ⟨_,rfl⟩
  have word {ns} {ks} (w : ImportKind.Direct ∈ ks) {text} (run : (do require (!p.options.kind.pic) text; List.cons (Need.resolver k) <$> p.fix what k) = .ok ns) :
      Meant p k fn ⟨.field atom r.offset,.pointer,some k,.constant r.addend⟩ ks ns := by
    simp only [CoreLink.bind_ok,CoreLink.require_ok] at run
    obtain ⟨_,_,run⟩ := run
    cases f : p.fix what k with
    | error => rw [f] at run; cases run
    | ok => rw [f] at run; cases run; exact fixed w f
  simp only [compared,List.mem_cons,List.not_mem_nil,or_false] at code
  rcases code with c | c | c | c | c | c | c | c | c | c | c | c <;> rw [c] at is ⊢ <;>
    simp only [X86.rule,Rule.whole,Option.some.injEq] at is <;> subst is <;>
    simp [direct,bound,machine,Rule.pointer,eight,CoreLink.bind_ok,CoreLink.require_ok] at plan
  · split at plan
    · rename_i w
      cases plan
      rw [w]
      exact .word
    · rename_i w
      simp only [w]
      exact word (by simp [wants,slots,threads]) plan
  all_goals first
    | (cases plan; exact .call)
    | (obtain ⟨_,run,rfl⟩ := plan; exact fixed (by simp [wants,slots,threads]) run)
    | (obtain ⟨_,_,run,rfl⟩ := plan; exact fixed (by simp [wants,slots,threads]) run)

#print axioms same_plan
end Imports
