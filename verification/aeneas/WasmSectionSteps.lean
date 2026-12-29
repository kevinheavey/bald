import WasmTail
import WasmElementSection

/-! The order of the sections from globals to elements. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmFramed WasmTail WasmElementSection
open WasmLink.Tables (Laid Frame present globalSection exportSection startSection countSection elementSection)
namespace WasmSectionSteps
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The function that runs first. -/
def start (l : bald_wasm_memory_types.FinalFunctions) : Option Std.U32 := (l.start_id.or (l.initializer.map (·.id))).or l.global_relocs_id

/-- These sections. -/
def middle (gs : List Global) (rows : List WasmExportRow.Row) (first : Option Std.U32) (es : List WasmLink.Element) : List WasmLink.Tables.Part :=
  present [(6,globalSection.part (moduleGlobals gs)),(7,exportSection.part (moduleExports rows)),(8,startSection.maybe (first.map (·.val))),
    (9,elementSection.part es.toArray)]

/-- The segments that fill tables. -/
def segments (x : Input) : elements.Elements :=
  ⟨alloc.vec.Vec.deref x.passive_elements,alloc.vec.Vec.deref x.table_functions,x.tables.indirect,x.memory64,x.table64⟩

/-- What the exports take from the module. -/
def addresses (x : Input) (imported : Std.U32) : exports.Addresses := ⟨imported,x.pointer_type,x.memory64,x.tls_base⟩

theorem emit_exact {x : Input} {out p out' p' : Buffer} {seen} (run : emit x out p = ok (.Ok seen,out',p')) :
    ∃ exports1 bm runtime bs gs0 gs rows total o1 p1 o2 p2 o3 p3,
      core.mem.take (alloc.collections.btree.map.BTreeMap.instDefault String (Std.Usize × Std.Usize)) x.exports = ok (exports1,bm) ∧
      core.mem.take (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault bald_wasm_options.RuntimeExport) x.runtime_exports = ok (runtime,bs) ∧
      make_globals {x with exports := bm, runtime_exports := bs} (addresses x (UScalar.cast .U32 (alloc.vec.Vec.len x.global_imports))) = ok (.Ok gs0) ∧
      choose_exports {x with exports := bm, runtime_exports := bs} exports1 runtime (addresses x (UScalar.cast .U32 (alloc.vec.Vec.len x.global_imports))) gs0 =
        ok (.Ok rows,gs) ∧
      (x.imports.val.length+x.function_layout.function_count.val < 2^32 → total.val = x.imports.val.length+x.function_layout.function_count.val) ∧
      write_globals (alloc.vec.Vec.deref gs) out p = ok (o1,p1) ∧ write_exports (alloc.vec.Vec.deref rows) o1 p1 = ok (o2,p2) ∧
      write_start x.function_layout o2 p2 = ok (o3,p3) ∧
      elements.Elements.write (segments x) (alloc.vec.Vec.deref x.global_imports) total x.patcher o3 p3 = ok (.Ok (),out',p') := by
  unfold emit at run
  obtain ⟨⟨exports1,bm⟩,h1,run⟩ := bind_ok.mp run
  obtain ⟨⟨runtime,bs⟩,h2,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same e
  obtain ⟨r,h3,run⟩ := bind_ok.mp run
  ask r as gs0 from run
  obtain ⟨⟨r,gs⟩,h4,run⟩ := bind_ok.mp run
  ask r as rows from run
  obtain ⟨c,-,run⟩ := bind_ok.mp run
  obtain ⟨r,-,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨⟨o1,p1⟩,w1,run⟩ := bind_ok.mp run
  obtain ⟨⟨o2,p2⟩,w2,run⟩ := bind_ok.mp run
  obtain ⟨⟨o3,p3⟩,w3,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same e
  obtain ⟨total,ht,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,o4,p4⟩,w4,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨n,-,run⟩ := bind_ok.mp run
  obtain ⟨m,-,run⟩ := bind_ok.mp run
  cases same run
  refine ⟨exports1,bm,runtime,bs,gs0,gs,rows,total,o1,p1,o2,p2,o3,p3,h1,h2,h3,h4,fun small => ?_,w1,w2,w3,w4⟩
  refine summed (by first | exact .inl ht | exact .inr ht) ?_ rfl small
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp; omega)

/-- What the sections have to be given: types that fit in a byte or a table of types, names that fit, and room. -/
structure Rows (gs : List Global) (rows : List WasmExportRow.Row) (es : List WasmLink.Element) (total : Nat) : Prop where
  packed : ∀ g ∈ gs, WasmValues.Packed g.1
  known : ∀ r ∈ rows, r.1.toByteArray.size < 2^32 ∧ r.2.1.val < 5
  few : gs.length < 2^32 ∧ rows.length < 2^32
  small : total < 2^32
  sizes : (globalSection.put (moduleGlobals gs)).size+(exportSection.put (moduleExports rows)).size+(elementSection.put es.toArray).size ≤ total

theorem start_step {l : bald_wasm_memory_types.FinalFunctions} {out p out' p' : Buffer} {parts} (h : Laid (bytes out.val) parts)
    (run : write_start l out p = ok (out',p')) (room : out.val.length+11 ≤ Std.Usize.max) :
    Laid (bytes out'.val) (parts ++ present [(8,startSection.maybe ((start l).map (·.val)))]) ∧ out'.val.length ≤ out.val.length+11 := by
  have w := write_start_exact run room
  change _ = _ ++ match start l with | none => _ | some n => _ at w
  cases e : start l with
  | none =>
    rw [e] at w
    have w : bytes out'.val = bytes out.val := by simpa using w
    exact ⟨by rw [w]; simpa [present,CoreLink.Block.maybe] using h,by have := congrArg ByteArray.size w; simp at this; omega⟩
  | some n =>
    rw [e] at w
    have five : (CoreLink.Codec.u32.put n.val).size ≤ 5 := unsigned_five (n := n.val) (by scalar_tac)
    have code : startSection.put n.val = CoreLink.Codec.u32.put n.val := rfl
    refine ⟨?_,?_⟩
    · rw [w]
      simpa [present,CoreLink.Block.maybe,Frame.part,Frame.plain,code] using h.frame (Frame.plain_good (id := 8) (contents := CoreLink.Codec.u32.put n.val) (by omega))
    · have := grew (e := false) (id := 8) (c := CoreLink.Codec.u32.put n.val) (by omega) (by simpa [filled] using w)
      omega

theorem join4 (parts : List WasmLink.Tables.Part) (a b c d : UInt8 × Option ByteArray) :
    parts ++ present [a,b,c,d] = parts ++ present [a] ++ present [b] ++ present [c] ++ present [d] := by
  have join (a b : List (UInt8 × Option ByteArray)) : present (a ++ b) = present a ++ present b := by simp [present]
  simp only [List.append_assoc,← join]
  rfl

theorem globals_step {out o : Buffer} {parts} {gs : List Global} (h : Laid (bytes out.val) parts) (small : (globalSection.put (moduleGlobals gs)).size < 2^32)
    (w : bytes o.val = bytes out.val ++ filled gs.isEmpty 6 (globalSection.put (moduleGlobals gs))) :
    Laid (bytes o.val) (parts ++ present [(6,globalSection.part (moduleGlobals gs))]) := by
  unfold moduleGlobals at *
  exact step h globalSection 6 _ (List.isEmpty_map ..).symm small w

theorem exports_step {out o : Buffer} {parts} {rows : List WasmExportRow.Row} (h : Laid (bytes out.val) parts)
    (small : (exportSection.put (moduleExports rows)).size < 2^32)
    (w : bytes o.val = bytes out.val ++ filled rows.isEmpty 7 (exportSection.put (moduleExports rows))) :
    Laid (bytes o.val) (parts ++ present [(7,exportSection.part (moduleExports rows))]) := by
  unfold moduleExports at *
  exact step h exportSection 7 _ (List.isEmpty_map ..).symm small w

theorem steps_laid {l : bald_wasm_memory_types.FinalFunctions} {gs : alloc.vec.Vec Global} {rows : alloc.vec.Vec WasmExportRow.Row}
    {out o1 o2 o3 o4 p p1 p2 p3 : Buffer} {parts total es} (w1 : write_globals (alloc.vec.Vec.deref gs) out p = ok (o1,p1))
    (w2 : write_exports (alloc.vec.Vec.deref rows) o1 p1 = ok (o2,p2)) (w3 : write_start l o2 p2 = ok (o3,p3))
    (w4 : (elementSection.put es.toArray).size < 2^32 → o3.val.length+(elementSection.put es.toArray).size+6 ≤ Std.Usize.max →
        bytes o4.val = bytes o3.val ++ filled es.isEmpty 9 (elementSection.put es.toArray))
    (laid : Laid (bytes out.val) parts) (ok_ : Rows gs.val rows.val es total) (room : out.val.length+total+29 ≤ Std.Usize.max) :
    Laid (bytes o4.val) (parts ++ middle gs.val rows.val (start l) es) := by
  obtain ⟨packed,known,⟨few1,few2⟩,small,sizes⟩ := ok_
  have r1 : (alloc.vec.Vec.deref gs).val = gs.val := by simp [alloc.vec.Vec.deref]
  have r2 : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  have w1 := write_globals_exact w1 (by rwa [r1]) (by rwa [r1]) (by rw [r1]; omega) (by rw [r1]; omega)
  rw [r1] at w1
  have l1 := grew (by omega) w1
  have f1 := globals_step laid (by omega) w1
  have w2 := write_exports_exact w2 (by rwa [r2]) (by rwa [r2]) (by rw [r2]; omega) (by rw [r2]; omega)
  rw [r2] at w2
  have l2 := grew (by omega) w2
  have f2 := exports_step f1 (by omega) w2
  obtain ⟨f3,l3⟩ := start_step f2 w3 (by omega)
  have w4 := w4 (by omega) (by omega)
  have f4 := step f3 elementSection 9 _ rfl (by omega) w4
  unfold middle
  rw [join4]
  exact f4

/-- **If a file has some sections, it has these behind them after `emit`.** The globals and exports are what `make_globals` and
`choose_exports` give. -/
theorem emit_laid {x : Input} {out p out' p' : Buffer} {seen} (run : emit x out p = ok (.Ok seen,out',p'))
    (few : x.passive_elements.val.length+2 < 2^32 ∧ x.table_functions.val.length < 2^32 ∧
      x.imports.val.length+x.function_layout.function_count.val < 2^32) :
    ∃ exports1 bm runtime bs gs0 gs rows d a,
      core.mem.take (alloc.collections.btree.map.BTreeMap.instDefault String (Std.Usize × Std.Usize)) x.exports = ok (exports1,bm) ∧
      core.mem.take (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault bald_wasm_options.RuntimeExport) x.runtime_exports = ok (runtime,bs) ∧
      make_globals {x with exports := bm, runtime_exports := bs} (addresses x (UScalar.cast .U32 (alloc.vec.Vec.len x.global_imports))) = ok (.Ok gs0) ∧
      choose_exports {x with exports := bm, runtime_exports := bs} exports1 runtime (addresses x (UScalar.cast .U32 (alloc.vec.Vec.len x.global_imports))) gs0 =
        ok (.Ok rows,gs) ∧
      elements.declares_functions x.patcher = ok d ∧ Taken (segments x) (alloc.vec.Vec.deref x.global_imports) x.patcher a ∧
      ∀ {parts cs total}, Laid (bytes out.val) parts → List.Forall₂ (Copies x.patcher) x.passive_elements.val cs →
        ∀ es, es = cs ++ (a ++ if d = true then [declared (x.imports.val.length+x.function_layout.function_count.val)] else []) →
        Rows gs.val rows.val es total → out.val.length+total+29 ≤ Std.Usize.max →
        Laid (bytes out'.val) (parts ++ middle gs.val rows.val (start x.function_layout) es) := by
  obtain ⟨exports1,bm,runtime,bs,gs0,gs,rows,all,o1,p1,o2,p2,o3,p3,h1,h2,h3,h4,ht,w1,w2,w3,w4⟩ := emit_exact run
  obtain ⟨d,a,hd,ha,w4⟩ := write_exact (by simpa [segments,alloc.vec.Vec.deref] using few.1) (by simpa [segments,alloc.vec.Vec.deref] using few.2.1) w4
  refine ⟨exports1,bm,runtime,bs,gs0,gs,rows,d,a,h1,h2,h3,h4,hd,ha,?_⟩
  rintro parts cs total laid copies es rfl ok_ room
  rw [← ht few.2.2] at ok_ ⊢
  exact steps_laid w1 w2 w3 (w4 cs (by simpa [segments,alloc.vec.Vec.deref] using copies) _ rfl) laid ok_ room

/-- The count of data segments goes behind them. -/
theorem count_laid {n : Std.U32} {copies : Bool} {out p out' p' : Buffer} {parts} (h : Laid (bytes out.val) parts)
    (run : write_data_count n copies out p = ok (out',p')) (room : out.val.length+11 ≤ Std.Usize.max) :
    Laid (bytes out'.val) (parts ++ present [(12,countSection.maybe (if n.val ≠ 0 ∧ copies = true then some n.val else none))]) := by
  have w := write_data_count_exact run room
  by_cases there : n.val ≠ 0 ∧ copies = true
  · rw [ite_eq_left there]
    have five : (CoreLink.Codec.u32.put n.val).size ≤ 5 := unsigned_five (n := n.val) (by scalar_tac)
    have code : countSection.put n.val = CoreLink.Codec.u32.put n.val := rfl
    rw [w]
    simpa [filled,there.1,there.2,present,CoreLink.Block.maybe,Frame.part,Frame.plain,code] using
      h.frame (Frame.plain_good (id := 12) (contents := CoreLink.Codec.u32.put n.val) (by omega))
  · rw [ite_eq_right there]
    have none_ : (!(decide (n.val ≠ 0) && copies)) = true := by
      cases copies <;> simp_all
    rw [none_] at w
    rw [w]
    simpa [filled,present,CoreLink.Block.maybe] using h

#print axioms count_laid
#print axioms emit_laid
end WasmSectionSteps
