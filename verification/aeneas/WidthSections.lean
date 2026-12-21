import WidthMemory
import WidthCustom

/-! For a defined memory the scan only reads the count and first flags.
An unspecified target bypasses the entire scan, including invalid sections. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

theorem noTarget (known : Bool) (id : Std.U8) (s : Bytes) :
    MemberWidth.section ⟨none,known⟩ id s = ok (.Ok (),⟨none,known⟩) := by
  simp [MemberWidth.section,core.option.Option.is_some]

theorem zero (target : Option Bool) (known : Bool) (s : Bytes) :
    MemberWidth.section ⟨target,known⟩ 0#u8 s = ok (.Ok (),⟨target,known⟩) := by
  cases target <;> rfl

theorem fromImports (s : Bytes) (target : Bool) (known : Bool) (value : Bool)
    (run : imported_memory64 s = ok (.Ok value)) :
    MemberWidth.section ⟨some target,known⟩ 2#u8 s = ok (.Ok (),⟨some target,value⟩) := by
  simp [MemberWidth.section,core.option.Option.is_some,UScalar.ofNatCore,run,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem fromDefinition (s : Bytes) (target known : Bool) (count flags : Std.U8) (tail : Octets)
    (eq : s.val = count :: flags :: tail) (pos : 0 < count.val)
    (lo : count.val < 128) (short : flags.val < 128) :
    MemberWidth.section ⟨some target,known⟩ 5#u8 s =
      ok (.Ok (),⟨some target,wide flags⟩) := by
  have input := beginRead s
  rw [eq] at input
  obtain ⟨n,r,read,e,h⟩ := small ⟨s,0#usize⟩ count _ input lo
  obtain ⟨k,_,second,ek,_⟩ := small r flags tail h short
  have nonzero : (n != 0#u32) = true := by simp [e];omega
  have five : (5#u8 : Std.U8) = ⟨5#8⟩ := rfl
  simp only [MemberWidth.section,core.option.Option.is_some,Option.isSome_some,ite_true,five,
    Reader.new,bind_ok,uncurry,read,nonzero,core.result.Result.Insts.CoreOpsTry.branch,second,
    lift,test32 k flags ek]

#print axioms noTarget
#print axioms zero
#print axioms fromImports
#print axioms fromDefinition

end Wasm.Width
