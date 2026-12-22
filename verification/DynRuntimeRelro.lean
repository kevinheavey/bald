import DynRuntimeElf

/-! The runtime accepts a pending jump only outside protected pages.
Consequently all bytes on those pages, including relocated words and
ordinary data, are stable across arbitrary binding histories. -/
namespace Relr.Dynamic.Runtime
open Store Mapping Relr.Dynamic.Mixed

private theorem sameEvents (src : File) (h k : List Call) (p : Nat) (cs : List Cell)
    (off : ∀ c ∈ cs, deferred c → p < c.site ∨ c.site+8 ≤ p) :
    events p (cs.map (write src h)) = events p (cs.map (write src k)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hitEq : Store.hit p (write src h c) = Store.hit p (write src k c) := by
      cases c with
      | mk site a =>
        cases a with
        | data | copy => rfl
        | jump t r =>
          have miss (xs : List Call) : Store.hit p (write src xs ⟨site,.jump t r⟩) = none := by
            apply (Store.miss ..).mpr
            simpa [write,Cell.size] using off _ List.mem_cons_self rfl
          rw [miss,miss]
    have rest := ih (fun c hc => off c (List.mem_cons_of_mem _ hc))
    unfold events at *
    rw [List.map_cons,List.map_cons,List.filterMap_cons,List.filterMap_cons,hitEq,rest]

theorem relro {os : List Image} {cs : List Cell} {o : Image} {s : Segment}
    (safe : protects os cs) (image : o ∈ os) (mem : s ∈ o.dir.ss) (kind : s.kind = 0x6474e552)
    (m : File) (h k : List Call) :
    let (p,n) := Lazy.protectedPages o.src.bias s
    read (loaded m cs h) (o.src.bias+p) n = read (loaded m cs k) (o.src.bias+p) n := by
  generalize eq : Lazy.protectedPages o.src.bias s = r
  obtain ⟨p,n⟩ := r
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [read_at,read_at,loaded,loaded,last_byte,last_byte]
  rw [read_length] at hi
  have off (c : Cell) (cell : c ∈ cs) (jump : deferred c) :
      o.src.bias+p+i < c.site ∨ c.site+8 ≤ o.src.bias+p+i := by
    have gap := unprotected (jumpOutside safe image cell jump) mem kind
    rw [eq] at gap
    simp only at gap
    omega
  rw [sameEvents _ h k _ cs off]

end Relr.Dynamic.Runtime
