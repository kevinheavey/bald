import CliControlRun
import CliShipped
import CliStartupRefines

/-! Specialize both passes to Bald's generated grammar tables and the
same UTF-8 representation as the startup proofs. -/
open Aeneas Aeneas.Std Result CliControl CliStartup bald_driver_options
namespace CliShipped

local instance : CliWidths.Tables Release := released
local instance : scan.Arity Unit := CliWidths.implementation

/-- Arguments admitted by the startup string conversion. The selector
need only return the chosen driver when a late candidate actually exists. -/
theorem controls {D P : Type} (choose : core.ops.function.FnOnce D Unit Driver)
    (want : core.ops.function.Fn P Str Bool) (d : D) (p : P)
    (ws : List String) (fits : ws.length ≤ Std.Usize.max) (driver : Driver) (key : Str → Bool)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max)
    (selected : later key (argsOf ws fits) → choose.call_once d () = ok driver)
    (tested : ∀ x, ∀ h : x ∈ ws, want.call p (toStr x (bound x h)) = ok (key (toStr x (bound x h)))) :
    Yields choose want (argsOf ws fits) d p
      ((heads (width CliWidths.table driver) (key ∘ word) ws).map word) := by
  refine full choose want _ d p driver key selected ?_ word separator ws ?_ (width CliWidths.table) ?_
  · intro x mem
    simp only [argsOf, Slice.from_val, List.mem_map] at mem
    obtain ⟨y,h,rfl⟩ := mem
    rw [represents y (bound y h)]
    exact tested y h
  · simp [argsOf]
  · intro g x _ y _
    exact ⟨_, realizes g x y, rfl⟩

end CliShipped
