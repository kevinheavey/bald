import WasmExportList
import WasmSections
import WasmFramed

/-! The sections with globals and exports, as the Lean linker's codecs write them. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmFramed
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (Frame globalSection exportSection)
namespace WasmTail
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The globals of a module, as the claim reads them. -/
def moduleGlobals (gs : List Global) : Array WasmLink.Global := (gs.map fun g => ⟨WasmValues.global g.1,bytes g.2.val⟩).toArray

/-- Its exports. The claim has names letter by letter, one for each byte. -/
def moduleExports (rows : List Row) : Array WasmLink.Export := (rows.map fun r => ⟨CoreLink.named r.1,WasmSections.space r.2.1,r.2.2.val⟩).toArray

theorem write_globals_exact {gs : Slice Global} {out p out' p' : alloc.vec.Vec Std.U8} (run : write_globals gs out p = ok (out',p'))
    (packed : ∀ g ∈ gs.val, WasmValues.Packed g.1) (few : gs.val.length < 2^32)
    (small : (globalSection.put (moduleGlobals gs.val)).size < 2^32)
    (room : out.val.length + (globalSection.put (moduleGlobals gs.val)).size + 6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled gs.val.isEmpty 6 (globalSection.put (moduleGlobals gs.val)) := by
  unfold write_globals at run
  obtain ⟨b,empty,run⟩ := bind_ok.mp run
  have eb : b = gs.val.isEmpty := by
    cases same empty
    cases h : gs.val <;> simp [Slice.length,h]
  subst eb
  unfold filled
  cases he : gs.val.isEmpty with
  | true => rw [he] at run; cases same run; simp
  | false =>
    rw [he] at run
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨n,count,run⟩ := bind_ok.mp run
    obtain ⟨i,iter_,run⟩ := bind_ok.mp run
    obtain ⟨m,map_,run⟩ := bind_ok.mp run
    obtain ⟨p2,rows,run⟩ := bind_ok.mp run
    obtain ⟨out2,sec,run⟩ := bind_ok.mp run
    cases same run
    cases same clear
    cases same count
    cases same iter_
    cases same map_
    have put := WasmSections.globals_put _ _ _
      (mapped write_globals.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairU32VecU8PairU32Shared4SliceU8 ()
        (fun g : Global => (g.1,alloc.vec.Vec.deref g.2)) (Iterator.Yields.ofSlice gs 0) (fun ⟨_,_⟩ _ => by
          simp [write_globals.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairU32VecU8PairU32Shared4SliceU8.call_mut,alloc.vec.Vec.as_slice])) (by
        intro x hx
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
        exact packed g (by simpa using hg)) (UScalar.cast .U32 (Slice.len gs)) (by
        simp only [UScalar.cast_val_eq,Slice.len_val,List.drop_zero,List.length_map]
        exact Nat.mod_eq_of_lt few) (alloc.vec.Vec.from [] (by simp))
    rw [show ((List.map (fun g : Global => (g.1,alloc.vec.Vec.deref g.2)) (List.drop 0 gs.val)).map
        fun x => (⟨WasmValues.global x.1,bytes x.2.val⟩ : WasmLink.Global)).toArray = moduleGlobals gs.val by
      simp [moduleGlobals,alloc.vec.Vec.deref]] at put
    obtain ⟨w,made,wrote⟩ := put (by simp; omega)
    cases same (made.symm.trans rows)
    exact finished (by simpa [bytes] using wrote) small room sec

theorem write_exports_exact {rs : Slice Row} {out p out' p' : alloc.vec.Vec Std.U8} (run : write_exports rs out p = ok (out',p'))
    (known : ∀ r ∈ rs.val, r.1.toByteArray.size < 2^32 ∧ r.2.1.val < 5) (few : rs.val.length < 2^32)
    (small : (exportSection.put (moduleExports rs.val)).size < 2^32)
    (room : out.val.length + (exportSection.put (moduleExports rs.val)).size + 6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled rs.val.isEmpty 7 (exportSection.put (moduleExports rs.val)) := by
  unfold write_exports at run
  obtain ⟨b,empty,run⟩ := bind_ok.mp run
  have eb : b = rs.val.isEmpty := by
    cases same empty
    cases h : rs.val <;> simp [Slice.length,h]
  subst eb
  unfold filled
  cases he : rs.val.isEmpty with
  | true => rw [he] at run; cases same run; simp
  | false =>
    rw [he] at run
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨i,iter_,run⟩ := bind_ok.mp run
    obtain ⟨m,map_,run⟩ := bind_ok.mp run
    obtain ⟨n,count,run⟩ := bind_ok.mp run
    obtain ⟨p2,rows,run⟩ := bind_ok.mp run
    obtain ⟨out2,sec,run⟩ := bind_ok.mp run
    cases same run
    cases same clear
    cases same count
    cases same iter_
    cases same map_
    let seen (r : Row) : Str × Std.U8 × Std.U32 := (letters r.1,r.2)
    have is (r) (hr : r ∈ rs.val) := letters_exact (known r hr).1
    have put := WasmSections.exports_put _ _ _
      (mapped write_exports.closure.Insts.CoreOpsFunctionFnMutTupleShared3TupleStringU8U32TupleShared4StrU8U32 ()
        seen (Iterator.Yields.ofSlice rs 0) (fun ⟨n,_,_⟩ hr => by
          have := (is _ (by simpa using hr)).1
          simp only at this
          simp [write_exports.closure.Insts.CoreOpsFunctionFnMutTupleShared3TupleStringU8U32TupleShared4StrU8U32.call_mut,alloc.string.String.as_str,seen,this])) (by
        intro x hx
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
        have hg : g ∈ rs.val := by simpa using hg
        have size := congrArg ByteArray.size (is g hg).2
        have := known g hg
        refine ⟨?_,this.2⟩
        rw [← size] at this
        have := this.1
        rw [Str.utf8,ByteArray.size,List.size_toArray,List.length_map] at this
        exact this) (UScalar.cast .U32 (Slice.len rs)) (by
        simp only [UScalar.cast_val_eq,Slice.len_val,List.drop_zero,List.length_map]
        exact Nat.mod_eq_of_lt few) (alloc.vec.Vec.from [] (by simp))
    rw [show ((List.map seen (List.drop 0 rs.val)).map
        fun x => (⟨WasmBytes.named x.1,WasmSections.space x.2.1,x.2.2.val⟩ : WasmLink.Export)).toArray = moduleExports rs.val by
      simp only [moduleExports,List.drop_zero,List.map_map]
      refine congrArg _ (List.map_congr_left fun r hr => ?_)
      simp only [Function.comp_apply,named_bytes,seen,(is r hr).2]
      rfl] at put
    obtain ⟨w,made,wrote⟩ := put (by simp; omega)
    cases same (made.symm.trans rows)
    exact finished (by simpa [bytes] using wrote) small room sec

theorem write_start_exact {layout : bald_wasm_memory_types.FinalFunctions} {out p out' p' : alloc.vec.Vec Std.U8}
    (run : write_start layout out p = ok (out',p')) (room : out.val.length + 11 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++
      match (layout.start_id.or (layout.initializer.map (·.id))).or layout.global_relocs_id with
      | none => .empty
      | some n => (Frame.plain 8 (CoreLink.Codec.u32.put n.val)).bytes := by
  unfold write_start at run
  obtain ⟨a,ha,run⟩ := bind_ok.mp run
  have ha : a = layout.initializer.map (·.id) := by
    unfold bald_wasm_memory_types.FinalFunctions.init_memory_id at ha
    cases h : layout.initializer <;> rw [h] at ha
    · exact (same ha).symm
    · obtain ⟨_,e,ha⟩ := bind_ok.mp ha
      cases same e
      exact (same ha).symm
  obtain ⟨b,hb,run⟩ := bind_ok.mp run
  obtain ⟨c,hc,run⟩ := bind_ok.mp run
  cases same hb
  cases same hc
  subst ha
  generalize (layout.start_id.or (layout.initializer.map (·.id))).or layout.global_relocs_id = o at run ⊢
  cases o with
  | none => cases same run; simp
  | some n =>
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨p2,rows,run⟩ := bind_ok.mp run
    obtain ⟨out2,sec,run⟩ := bind_ok.mp run
    cases same run
    cases same clear
    have five := unsigned_five (n := n.val) (by scalar_tac)
    have five : (CoreLink.Codec.u32.put n.val).size ≤ 5 := five
    obtain ⟨w,made,wrote⟩ := WasmBytes.uint_put (alloc.vec.Vec.from [] (by simp)) n (by simp; scalar_tac)
    cases same (made.symm.trans rows)
    exact finished (by simpa [bytes] using wrote) (by omega) (by omega) sec

/-- The number of data segments, if code asks for it and there are any. -/
theorem write_data_count_exact {count : Std.U32} {copies : Bool} {out p out' p' : alloc.vec.Vec Std.U8}
    (run : write_data_count count copies out p = ok (out',p')) (room : out.val.length + 11 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled (!(decide (count.val ≠ 0) && copies)) 12 (CoreLink.Codec.u32.put count.val) := by
  have zero : (count.val = 0) ↔ count = 0#u32 := ⟨fun h => UScalar.eq_of_val_eq h,fun h => by rw [h]; rfl⟩
  unfold write_data_count at run
  by_cases none_ : count = 0#u32
  · subst none_
    cases copies <;> (cases same run; simp [filled])
  · cases copies with
    | false =>
      simp [none_] at run
      cases run.1
      simp [filled]
    | true =>
      simp only [bne_iff_ne,ne_eq,none_,not_false_eq_true,ite_true] at run
      obtain ⟨p1,clear,run⟩ := bind_ok.mp run
      obtain ⟨p2,rows,run⟩ := bind_ok.mp run
      obtain ⟨out2,sec,run⟩ := bind_ok.mp run
      cases same run
      cases same clear
      have five : (CoreLink.Codec.u32.put count.val).size ≤ 5 := unsigned_five (n := count.val) (by scalar_tac)
      obtain ⟨w,made,wrote⟩ := WasmBytes.uint_put (alloc.vec.Vec.from [] (by simp)) count (by simp; scalar_tac)
      cases same (made.symm.trans rows)
      have := finished (by simpa [bytes] using wrote) (by omega) (by omega) sec
      rw [raw_ofNat _ 12 rfl] at this
      simpa [filled,zero,none_] using this

#print axioms write_globals_exact
#print axioms write_exports_exact
#print axioms write_start_exact
#print axioms write_data_count_exact
end WasmTail
