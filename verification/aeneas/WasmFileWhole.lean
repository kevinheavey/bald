import WasmSectionSteps
import WasmLinkWhole

/-! Stage `Encoded` for what Bald writes. -/
open Aeneas Aeneas.Std Result bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmFramed WasmTail WasmElementSection WasmSectionSteps
open WasmLink.Tables (Laid Frame Fits present customParts early encoded_whole)
namespace WasmFileWhole
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bytes of a section, if there is one. -/
def frame (id : UInt8) (c : Option ByteArray) : ByteArray := c.elim .empty fun x => (Frame.plain id x).bytes

/-- **The file is an encoding of the module.** `out` comes from the writer of the first sections (`WasmPrefixSteps.emit_laid`). The code and data
sections follow the count of data segments, then custom sections. The module has the globals, exports and elements that `emit` has chosen. -/
theorem file_encoded {x : Input} {out p o2 p2 o3 p3 : Buffer} {seen} (run : emit x out p = ok (.Ok seen,o2,p2))
    {n : Std.U32} {copies : Bool} (counted : write_data_count n copies o2 p2 = ok (o3,p3))
    (few : x.passive_elements.val.length+2 < 2^32 ∧ x.table_functions.val.length < 2^32 ∧
      x.imports.val.length+x.function_layout.function_count.val < 2^32) :
    ∃ exports1 bm runtime bs gs0 gs rows d a,
      core.mem.take (alloc.collections.btree.map.BTreeMap.instDefault String (Std.Usize × Std.Usize)) x.exports = ok (exports1,bm) ∧
      core.mem.take (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault bald_wasm_options.RuntimeExport) x.runtime_exports = ok (runtime,bs) ∧
      make_globals {x with exports := bm, runtime_exports := bs} (addresses x (UScalar.cast .U32 (alloc.vec.Vec.len x.global_imports))) = ok (.Ok gs0) ∧
      choose_exports {x with exports := bm, runtime_exports := bs} exports1 runtime (addresses x (UScalar.cast .U32 (alloc.vec.Vec.len x.global_imports))) gs0 =
        ok (.Ok rows,gs) ∧
      elements.declares_functions x.patcher = ok d ∧ Taken (segments x) (alloc.vec.Vec.deref x.global_imports) x.patcher a ∧
      ∀ {s : WasmLink.Settings} {l : WasmLink.Meaning.Link} {m : WasmLink.Module} {q : WasmLink.Meaning.Positions} {b : ByteArray}
        {code data : Option ByteArray} {before after : List WasmLink.Custom} {cs total},
        Laid (bytes out.val) (customParts before ++ early m) → List.Forall₂ (Copies x.patcher) x.passive_elements.val cs →
        ∀ es, es = cs ++ (a ++ if d = true then [declared (x.imports.val.length+x.function_layout.function_count.val)] else []) →
        Rows gs.val rows.val es total → out.val.length+total+40 ≤ Std.Usize.max → o2.val.length+11 ≤ Std.Usize.max →
        m.globals = moduleGlobals gs.val → m.exports = moduleExports rows.val → m.start = (start x.function_layout).map (·.val) → m.elements = es.toArray →
        (∀ c ∈ code, c.size < 2^32) → (∀ c ∈ data, c.size < 2^32) →
        (∀ parts, Laid (bytes o3.val ++ frame 10 code ++ frame 11 data) parts → Laid b (parts ++ customParts after)) →
        Fits m (if n.val ≠ 0 ∧ copies = true then some n.val else none) code data → m.customs.toList = before ++ after →
        q.imported = (WasmLink.Meaning.importsOf m WasmLink.Meaning.isFunc).size → q.parts = WasmLink.Meaning.partStarts (l.joins s.strip) →
        (m.functions.size = 0 ∨ ∃ c, code = some c ∧ q.bodies.size = m.functions.size ∧
          ∀ y ∈ q.bodies.toList.zip (m.functions.map (·.body)).toList, WasmLink.Stands c y.2 y.1) →
        WasmLink.Meaning.Encoded s l m q b := by
  obtain ⟨exports1,bm,runtime,bs,gs0,gs,rows,d,a,h1,h2,h3,h4,hd,ha,laid⟩ := emit_laid run few
  refine ⟨exports1,bm,runtime,bs,gs0,gs,rows,d,a,h1,h2,h3,h4,hd,ha,?_⟩
  intro s l m q b code data before after cs total begins copies_ es is fit room room2 globals exports_ start_ elements_ code_ data_ closes fits customs imported parts bodies
  have f1 := laid begins copies_ es is fit (by omega)
  have same_ : middle gs.val rows.val (start x.function_layout) es = WasmLink.Tables.middle m := by
    unfold middle WasmLink.Tables.middle
    rw [globals,exports_,start_,elements_]
  rw [same_] at f1
  have f2 := (count_laid f1 counted room2).given 10 code code_ |>.given 11 data data_
  exact encoded_whole fits customs (closes _ f2) imported parts bodies

#print axioms file_encoded
end WasmFileWhole
