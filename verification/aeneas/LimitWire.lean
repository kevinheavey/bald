import LimitAccess
import WireMemory

/-! Both extracts include the same Rust PageSize, Growth and MemoryType.
Identify the two copies by their constructors and all four fields. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

def toWire (m : MemoryType) : wire.bald_wasm_memory_policy.MemoryType :=
  ⟨m.initial,
    match m.growth with
    | .Unbounded => .Unbounded
    | .Bounded n => .Bounded n
    | .Shared n => .Shared n,
    match m.page with | .Standard => .Standard | .Byte => .Byte,
    m.memory64⟩

def fieldBytes (lo : Nat) (hi : Option Nat) (p : PageSize) (wide shared : Bool) : Wire.Bytes :=
  let custom := match p with | .Standard => false | .Byte => true
  let flags := (if hi.isSome then 1 else 0) + (if shared then 2 else 0) +
    (if wide then 4 else 0) + (if custom then 8 else 0)
  Wire.leb flags ++ Wire.leb lo ++ (match hi with | none => [] | some n => Wire.leb n) ++
    (if custom then [0#u8] else [])

theorem sameFields (m : MemoryType) :
    Wire.memory (toWire m) = fieldBytes m.initial.val ((cap m.growth).map UScalar.val)
      m.page m.memory64 (match m.growth with | .Shared _ => true | _ => false) := by
  obtain ⟨n,g,p,w⟩ := m
  cases g <;> cases p <;> cases w <;> rfl

abbrev payload (x : LimitErrors) :=
  fieldBytes (initialPages x) (maxPages x) x.config.page x.memory64 x.shared

theorem encodedLayout (x : LimitErrors) (fit : Fits x) (v : Wire.Buffer)
    (room : v.val.length + (payload x).length ≤ Std.Usize.max) :
    ∃ m, MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic = ok (.Ok m) ∧
      Wire.Appends v (payload x) (wire.memory_type v (toWire m)) ∧ (payload x).length ≤ 22 := by
  rcases layout x with ⟨_,run,lo,hi,p,w,s⟩ | ⟨bad,_⟩
  · have h := sameFields (descriptor x)
    rw [lo,hi,p,w] at h
    have h : Wire.memory (toWire (descriptor x)) = payload x := h.trans
      (congrArg (fieldBytes (initialPages x) (maxPages x) x.config.page x.memory64) s)
    rw [← h] at room ⊢
    exact ⟨_,run,Wire.memoryType _ _ room,Wire.memoryBound _⟩
  · exact (bad fit).elim

#print axioms sameFields
#print axioms encodedLayout
end Wasm.Limits
