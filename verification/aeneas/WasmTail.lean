import WasmExportList
import WasmSections
import WasmTypeGroups
import WasmLinkFrames

/-! The sections with globals and exports, as the Lean linker's codecs write them. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (Frame globalSection exportSection)
namespace WasmTail
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bytes of a section, unless it would be empty. -/
def filled (none : Bool) (id : UInt8) (contents : ByteArray) : ByteArray :=
  if none then .empty else (Frame.plain id contents).bytes

/-- The globals of a module, as the claim reads them. -/
def moduleGlobals (gs : List Global) : Array WasmLink.Global := (gs.map fun g => ⟨WasmValues.global g.1,bytes g.2.val⟩).toArray

/-- Its exports. The claim has names letter by letter, one for each byte. -/
def moduleExports (rows : List Row) : Array WasmLink.Export := (rows.map fun r => ⟨CoreLink.named r.1,WasmSections.space r.2.1,r.2.2.val⟩).toArray

theorem mapped {I T U F : Type} {it : Iterator I T} (fn : core.ops.function.FnMut F T U) (f : F) (g : T → U)
    {i : I} {xs : List T} (h : it.Yields i xs)
    (same_ : ∀ x ∈ xs, fn.call_mut f x = ok (g x,f)) : (IteratorMap it fn).Yields ⟨i,f⟩ (xs.map g) := by
  induction h with
  | @nil s t stop => exact .nil (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,stop])
  | @cons s t x xs step _ ih =>
    refine .cons (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,step,same_ x (by simp)]) (ih fun y m => ?_)
    exact same_ y (List.mem_cons_of_mem _ m)

theorem section_plain (out : Buffer) (id : Std.U8) (s : Slice Std.U8) (small : s.val.length < 2^32) :
    Puts out (Frame.plain (raw id) (bytes s.val)).bytes (bald_wasm_binary.binary.section out id s) := by
  have := WasmBytes.section_put out id s small
  simpa [WasmLink.Tables.frames,CoreLink.Codec.all,CoreLink.Codec.pair,CoreLink.Codec.byte,Frame.plain,Frame.bytes,CoreLink.Codec.blob] using this

theorem unsigned_five {n : Nat} (h : n < 2^32) : (CoreLink.putUnsigned n).size ≤ 5 :=
  WasmTypeGroups.count_size n h

theorem finished {out p out' : Buffer} {id : Std.U8} {s : ByteArray} (wrote : bytes p.val = s) (small : s.size < 2^32)
    (room : out.val.length + s.size + 6 ≤ Std.Usize.max)
    (run : bald_wasm_binary.binary.section out id (alloc.vec.Vec.deref p) = ok out') :
    bytes out'.val = bytes out.val ++ (Frame.plain (raw id) s).bytes := by
  subst wrote
  have size : (bytes p.val).size = p.val.length := by simp
  obtain ⟨w,made,all⟩ := section_plain out id (alloc.vec.Vec.deref p) (by simpa [alloc.vec.Vec.deref] using small) (by
    have := unsigned_five (n := p.val.length) (by omega)
    simp [Frame.bytes,Frame.plain,alloc.vec.Vec.deref]
    omega)
  cases same (made.symm.trans run)
  simpa only [alloc.vec.Vec.deref,Slice.from_val] using all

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

theorem borrowed {s : String} {b : Str} (h : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow s = ok b) : b.utf8 = s.toByteArray := by
  have := alloc.string.String.bytes_of_borrow h
  rw [Str.utf8,← this,alloc.string.String.bytes,List.map_map]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  change UInt8.ofNat x.toNat = x
  simp

open Classical in
/-- The letters of a string that is not too long. -/
noncomputable def letters (s : String) : Str :=
  if h : ∃ b, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok b then h.choose else toStr ""

theorem letters_exact {s : String} (h : s.toByteArray.size < 2^32) :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok (letters s) ∧ (letters s).utf8 = s.toByteArray := by
  have there : ∃ b, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok b := by
    have : s.toByteArray.size ≤ Usize.max := by scalar_tac
    simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,alloc.string.String.Insts.CoreBorrowBorrowStr.borrow]
    simp only [String.size_toByteArray] at this
    simp [this]
    exact ⟨_,rfl⟩
  unfold letters
  rw [dite_eq_left there]
  exact ⟨there.choose_spec,borrowed there.choose_spec⟩

theorem named_bytes (s : Str) : WasmBytes.named s = CoreLink.spell s.utf8 := by
  unfold WasmBytes.named Str.utf8 bytes
  congr 1
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp
  exact fun x _ => raw_ofNat x _ rfl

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

#print axioms write_globals_exact
#print axioms write_exports_exact
#print axioms write_start_exact
end WasmTail
