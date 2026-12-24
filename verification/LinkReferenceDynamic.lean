import LinkReferenceDynamicPieExports
import LinkReferenceDynamicProtection
import LinkReferenceDynamicInput
import LinkReferenceDynamicHash

/-! How loaded groups are checked here, and when a group binds everything at the start. -/
namespace LinkReference.Dynamic
open Relr.Elf

def policy : Relr.Dynamic.Lazy.Policy := {strict := true}

def ZeroTail (o : Relr.Dynamic.Dso) (a n : Nat) :=
  (∃ t ∈ o.dir.ss.indexed, t.2.kind = 1 ∧ t.2.vaddr+t.2.filesz ≤ a ∧
    a+n ≤ t.2.vaddr+t.2.memsz ∧ t.2.vaddr+t.2.memsz < 2^47 ∧
    number o.src.bytes (number o.src.bytes 32 8+56*t.1+4) 4 = 6) ∧
  ∀ r ∈ o.rs, r.site+8 ≤ a ∨ a+n ≤ r.site

def bindNow (os : List Relr.Dynamic.Dso) (o : Relr.Dynamic.Dso) :=
  Relr.Dynamic.applies (Relr.Dynamic.scopeOf os) o.mem o.rs

open Relr.Dynamic in
theorem rootInScope {src libs} (g : Lazy.Group src libs policy []) : g.main ∈ g.objects := by
  have h := (discover_sound g.discovery).rootFirst
  refine List.mem_flatMap.mpr ⟨g.main.node.soname,?_,?_⟩
  · exact List.mem_of_mem_head? h
  · exact List.mem_filter.mpr ⟨List.mem_cons_self,by simp⟩

end LinkReference.Dynamic
