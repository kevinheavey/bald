import WasmLinkRecordsProofs
import WasmLinkStages
import WasmLinkValidFill

/-! Where function bodies stand in a module, for whoever wrote it. -/
namespace WasmLink.Meaning
open CoreLink WasmLink.Tables

/-- A code section with these bodies reads as them. -/
theorem code_section {bodies : List ByteArray} (few : bodies.length < 2^32) (short : ∀ b ∈ bodies, b.size < 2^32) :
    codeSection.get (Codec.u32.put bodies.length ++ CoreLink.putAll Codec.blob.put bodies) = .ok bodies.toArray := by
  exact codeSection.exact bodies.toArray (by
    simpa [codeSection, Codec.block, Codec.vec, Codec.blob, few] using short)

/-- What `Code` asks of one function, from its own body in the module. `n` counts imported functions. -/
theorem func_placed {l : Link} {m : Module} {im : Image} {f i n : Nat} {o : ObjectFile} {g h : Function} {type : FuncType} {fixups : Array Fixup}
    (file : l.files[f]? = some o) (keep : l.keeps f (.func i) = true) (input : defined? o.module isFunc o.module.functions i = some g)
    (fields : defined? o.module isFunc o.code i = some fixups) (type_ : typeAt o.module g.type = some type)
    (output : defined? m isFunc m.functions n = some h) (same : typeAt m h.type = some type)
    (contents : l.Contents m im true f 0 g.body.toList fixups.toList h.body.toList) : l.Placed m im n (.func f i) :=
  ⟨o, g, type, fixups, n, h.body.toList, file, keep, input, fields, type_, .inl rfl, by simp [functionAt, output, same], contents⟩

end WasmLink.Meaning
