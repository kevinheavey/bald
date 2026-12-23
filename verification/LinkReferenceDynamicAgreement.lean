import LinkReferenceDynamic
import DynTlsElf
import DynSearch
import LinkReferenceDynamicCompare

namespace LinkReference.Dynamic.Compare
open Relr.Dynamic

variable {b : ByteArray} {r : Reference} {v : Nat}

/-- The same instruction reads succeed with identical bytes in the
initial file mapping and after any sequence of loader writes. -/
theorem fetchObjectAfter {src : Source} {files : List Source} (g : Loaded src files) {o : Dso} (mem : o ∈ g.objects) (history : List Request) :
    fetch o (g.after o history).mem = fetch o o.mem := by
  have valid := (((Lazy.group_sound g).2.2 o mem).2.2.2.2 history).1
  funext p n
  unfold fetch
  by_cases away : ∀ r ∈ o.rs, r.site+8 ≤ p ∨ p+n ≤ r.site
  · have eq : Relr.Store.read (g.after o history).mem p n =
        Relr.Store.read o.mem p n := by
      apply List.map_congr_left
      intro i hi
      have lt := List.mem_range.mp hi
      apply valid.outside
      intro r hr
      have h := away r hr
      omega
    rw [eq]
  · simp only [dite_eq_right away]

end LinkReference.Dynamic.Compare
