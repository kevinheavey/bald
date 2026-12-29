import DriverSerialCallerContents

/-! The accumulator must respect job order, retain discarded shares,
stop before an arbitrary suffix and distinguish Rust errors from traps. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionDeferred
open LinkRoutes (Stores)
namespace DriverSerialCaller
variable {σ L : Type} [Foreign σ] [ForeignCalls σ]
  {p q : Part σ L} {l k : L} {u v : Slice Std.U8}

theorem pair (notes : Stores)
    (one : p.execute = ok (.Ok true,l,u)) (two : q.execute = ok (.Ok false,k,v)) :
    execute notes [] [p,q] = ok (some ⟨emit p (LinkBytes.bytes u.val) ++
      emit q (LinkBytes.bytes v.val),notes⟩) := by
  simp only [step,propagate,one,two,bind_ok,List.nil_append]
  rfl

theorem abort (notes : Stores) (rest : List (Part σ L))
    (one : p.execute = ok (.Ok false,l,u)) (two : ∃ e, q.execute = ok (.Err e,k,v)) :
    execute notes [] (p :: q :: rest) = ok none := by
  obtain ⟨e,ran⟩ := two
  simp [step,propagate,one,ran]

theorem trap (notes : Stores) (rest : List (Part σ L)) (e : Error)
    (one : p.execute = ok (.Ok true,l,u)) (two : q.execute = .fail e) :
    execute notes [] (p :: q :: rest) = .fail e := by
  simp [step,propagate,one,two]

theorem diverges (notes : Stores) (rest : List (Part σ L)) (stuck : p.execute = .div) :
    execute notes [] (p :: rest) = .div := by
  simp [step,propagate,stuck]

#print axioms pair
#print axioms abort
#print axioms trap
#print axioms diverges
end DriverSerialCaller
