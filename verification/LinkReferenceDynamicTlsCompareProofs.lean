import LinkReferenceDynamicIbt
import LinkReferenceDynamicTlsCompareCode
import LinkReferenceDynamicTlsRuntimeProofs

/-! Equality of TLS observations across linker layouts. Follow each
image's relocated displacement and independently installed words, even
when one linker has relaxed a GD or TLSDESC access to IE. -/
namespace LinkReference.Dynamic.TlsCompare
open Relr.Elf (peek)
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Record Config Call word)
open Relr.Dynamic.PltX86 (rip displacement)
open Relr.Dynamic.Tls (Block Binding lookup dtpoff)
open TlsUse (Use viaGot)

variable {b : ByteArray} {cfg : Config} {helper : Nat} {u : Use} {a : Access}

theorem placement {w : Binding} {bs : List Block} {block : Block}
    (layout : Relr.Dynamic.Tls.layout bs) (live : block ∈ bs)
    (id : block.id = w.id) (delta : block.delta = w.delta)
    {v : Nat} (value : v = w.value) (small : v < 2^64) (inside : v < block.init.length)
    (model : TlsUse.Model) (resolver : Nat) :
    TlsUse.address model bs block.tp resolver w = some (block.base+v) := by
  have off : dtpoff v 0 = v := Nat.mod_eq_of_lt small
  obtain ⟨gd,ie,desc⟩ := Relr.Dynamic.Tls.addresses layout live resolver v 0 (by rwa [off])
  rw [off] at gd ie desc
  unfold TlsUse.address
  rw [← id,← delta,← value]
  cases model
  · simpa only [off,Relr.Dynamic.Tls.dtpmod] using gd
  · exact congrArg some ie
  · exact desc

end LinkReference.Dynamic.TlsCompare
