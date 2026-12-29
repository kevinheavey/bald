import WasmPrefix

/-! The section `dylink.0`, which describes a module to a loader. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix LinkBytes ParseRun WasmFramed WasmPrefix
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (Frame frames present nameList exportFlags importFlags sizes)
open CoreLink (putAll)
namespace WasmPrefixLoader
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A part of the section, if it is there. -/
def piece (id : UInt8) (contents : Option ByteArray) : ByteArray := frames.put (present [(id,contents)]).toArray

theorem pieces (d : WasmLink.Dylink) : WasmLink.Tables.dylink.put d =
    piece 1 (some (sizes.block.put (WasmLink.Tables.dylinkSizes d))) ++ (piece 2 (nameList.part d.needed.toArray) ++
      (piece 3 (exportFlags.part d.exports.toArray) ++ (piece 4 (importFlags.part d.imports.toArray) ++ piece 5 (nameList.part d.runpaths.toArray)))) := by
  have split (a b : List WasmLink.Tables.Part) : frames.put (a ++ b).toArray = frames.put a.toArray ++ frames.put b.toArray := by
    simp [frames,CoreLink.Codec.all,WasmTypeGroups.putAll_append]
  have cut (l : List (UInt8 × Option ByteArray)) (a) : frames.put (present (a :: l)).toArray = piece a.1 a.2 ++ frames.put (present l).toArray := by
    rw [piece,← split]
    congr 2
    cases h : a.2 <;> simp [present,h]
  simp only [WasmLink.Tables.dylink,WasmLink.Tables.dylinkParts]
  rw [cut,cut,cut,cut]
  rfl

theorem piece_some {α : Type} (c : CoreLink.Block (Array α)) (id : UInt8) (xs : List α) (some_ : xs ≠ []) :
    frames.put #[(id,c.put xs.toArray)] = piece id (c.part xs.toArray) := by
  cases xs with
  | nil => exact absurd rfl some_
  | cons x xs => simp [piece,present,CoreLink.Block.part]

theorem piece_none {α : Type} (c : CoreLink.Block (Array α)) (id : UInt8) : piece id (c.part ([] : List α).toArray) = .empty := by
  simp [piece,present,CoreLink.Block.part,frames,CoreLink.Codec.all,putAll]

/-- A part that is left out if there is nothing to say. -/
theorem part_append {α : Type} {c : CoreLink.Block (Array α)} {id : UInt8} {xs : List α} {b : Bool} (empty : b = xs.isEmpty) {w : Buffer} {r : Result Buffer}
    (h : xs ≠ [] → Appends w (frames.put #[(id,c.put xs.toArray)]) r) : Appends w (piece id (c.part xs.toArray)) (if b = true then ok w else r) := by
  subst empty
  cases xs with
  | nil => rw [piece_none]; exact .done w
  | cons x xs => rw [← piece_some _ _ _ (by simp)]; exact h (by simp)

/-- What Bald knows about the module, as the Lean linker has it. -/
def meant (x : Prefix) (size align entries : Std.U32) (tls : List (Str × Std.U32)) (weak : List ((Str × Str) × (Std.U32 × Str))) : WasmLink.Dylink where
  memorySize := size.val
  memoryAlign := align.val
  tableSize := entries.val
  tableAlign := 0
  needed := x.libraries.val.map fun l => CoreLink.named l.name
  exports := tls.map fun e => (WasmBytes.named e.1,e.2.val)
  imports := weak.map fun i => (WasmBytes.named i.1.1,WasmBytes.named i.1.2,i.2.1.val)
  runpaths := x.opts.runtime_paths.val.map CoreLink.named

/-- Its parts fit in their fields. -/
structure Fits (d : WasmLink.Dylink) : Prop where
  needed : (nameList.put d.needed.toArray).size < 2^32
  exports : (exportFlags.put d.exports.toArray).size < 2^32
  imports : (importFlags.put d.imports.toArray).size < 2^32
  runpaths : (nameList.put d.runpaths.toArray).size < 2^32
  few : d.needed.length < 2^32 ∧ d.exports.length < 2^32 ∧ d.imports.length < 2^32

theorem copied_yields {I T : Type} {it : Iterator I T} (copy : core.marker.Copy T) {i : I} {xs : List T} (h : it.Yields i xs) :
    (IteratorCopied it copy).Yields ⟨i⟩ xs := by
  induction h with
  | @nil s t stop => exact .nil (t := ⟨t⟩) (by simp [core.iter.adapters.copied.IteratorCopied.next,stop])
  | @cons s t x xs step _ ih => exact .cons (t := ⟨t⟩) (by simp [core.iter.adapters.copied.IteratorCopied.next,step]) ih

theorem names_append {I : Type} {it : Iterator I Str} {rows : I} {xs : List Str} (yields : it.Yields rows xs) (short : ∀ x ∈ xs, x.val.length < 2^32)
    (id : Std.U8) {count : Std.U32} (size : count.val = xs.length) (small : (nameList.put (xs.map WasmBytes.named).toArray).size < 2^32) (w : Buffer) :
    Appends w (frames.put #[(raw id,nameList.put (xs.map WasmBytes.named).toArray)])
      (bald_wasm_image_prefix.bald_wasm_index_sections.dylink.names it w id count rows) :=
  .of ((WasmSections.dylink_names_put it rows xs yields short id count size small w).as rfl)

theorem named_letters {t : String} (h : t.toByteArray.size < 2^32) : WasmBytes.named (letters t) = CoreLink.named t := by
  rw [named_bytes,(letters_exact h).2]
  rfl

theorem letters_short {t : String} (h : t.toByteArray.size < 2^32) : (letters t).val.length < 2^32 := by
  have := congrArg ByteArray.size (letters_exact h).2
  rw [← this] at h
  rw [Str.utf8,ByteArray.size,List.size_toArray,List.length_map] at h
  exact h

theorem describe_exact {x : Prefix} {p p' : Buffer} (run : dylink.describe x p = ok (.Ok (),p')) :
    ∃ pic size align entries tls weak, bald_wasm_options.Options.pic x.opts = ok pic ∧ dylink.alignment x = ok align ∧
      dylink.tls_exports x = ok tls ∧ dylink.weak_imports x = ok weak ∧
      (if pic then size.val = x.data_end.val ∧ entries.val = x.table_size.val else
        size.val = 0 ∧ entries.val = x.table_size.val-x.opts.module.table_base.val) ∧
      ((∀ l ∈ x.libraries.val, l.name.toByteArray.size < 2^32) → (∀ e ∈ tls.val, e.1.val.length < 2^32) →
        (∀ i ∈ weak.val, i.1.1.val.length < 2^32 ∧ i.1.2.val.length < 2^32) → (∀ r ∈ x.opts.runtime_paths.val, r.toByteArray.size < 2^32) →
        Fits (meant x size align entries tls.val weak.val) →
        Appends p (CoreLink.Codec.name.put "dylink.0" ++ WasmLink.Tables.dylink.put (meant x size align entries tls.val weak.val)) (ok p')) := by
  unfold dylink.describe at run
  obtain ⟨pic,hpic,run⟩ := bind_ok.mp run
  obtain ⟨⟨big,rows⟩,hsizes,run⟩ := bind_ok.mp run
  obtain ⟨r,hr,run⟩ := bind_ok.mp run
  obtain ⟨r1,hr1,run⟩ := bind_ok.mp run
  ask r1 as ⟨size⟩ from run
  obtain ⟨p1,h1,run⟩ := bind_ok.mp run
  obtain ⟨align,halign,run⟩ := bind_ok.mp run
  obtain ⟨r2,hr2,run⟩ := bind_ok.mp run
  ask r2 as ⟨entries⟩ from run
  obtain ⟨p2,h2,run⟩ := bind_ok.mp run
  obtain ⟨b1,e1,run⟩ := bind_ok.mp run
  obtain ⟨p3,h3,run⟩ := bind_ok.mp run
  obtain ⟨tls,htls,run⟩ := bind_ok.mp run
  obtain ⟨b2,e2,run⟩ := bind_ok.mp run
  obtain ⟨p4,h4,run⟩ := bind_ok.mp run
  obtain ⟨weak,hweak,run⟩ := bind_ok.mp run
  obtain ⟨b3,e3,run⟩ := bind_ok.mp run
  obtain ⟨p5,h5,run⟩ := bind_ok.mp run
  obtain ⟨b4,e4,run⟩ := bind_ok.mp run
  refine ⟨pic,size,align,entries,tls,weak,hpic,halign,htls,hweak,?_,fun s1 s2 s3 s4 fits => ?_⟩
  · have a : size.val = big.val := by
      rcases to_u32 hr with ⟨y,rfl,is⟩ | rfl
      · cases same hr1; exact is
      · cases same hr1
    have b : entries.val = rows.val := by
      rcases to_u32 hr2 with ⟨y,e,is⟩ | e
      · cases e; exact is
      · cases e
    cases pic with
    | true => cases same hsizes; exact ⟨a,b⟩
    | false =>
      obtain ⟨_,sat,hsizes⟩ := bind_ok.mp hsizes
      cases same sat
      cases same hsizes
      refine ⟨by simpa using a,?_⟩
      rw [b]
      change (BitVec.ofNat 64 (max 0 (x.table_size.val-x.opts.module.table_base.val))).toNat = _
      rw [BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _)]
      exact Nat.mod_eq_of_lt (by scalar_tac)
  have libraries (w : Buffer) : Appends w (piece 2 (nameList.part (meant x size align entries tls.val weak.val).needed.toArray)) (if b1 = true then ok w else do
      let i2 ← lift (UScalar.cast .U32 (Slice.len x.libraries))
      let i3 ← core.slice.Slice.iter x.libraries
      let m ← Iterator.map.default (IteratorSliceIter bald_wasm_dso.dso.Library)
        dylink.describe.closure.Insts.CoreOpsFunctionFnMutTupleShared4LibraryShared5Str i3 ()
      bald_wasm_image_prefix.bald_wasm_index_sections.dylink.names (IteratorMap (IteratorSliceIter bald_wasm_dso.dso.Library)
        dylink.describe.closure.Insts.CoreOpsFunctionFnMutTupleShared4LibraryShared5Str) w 2#u8 i2 m) := by
    refine part_append (by
      rw [empty_exact e1]
      cases h : x.libraries.val <;> simp [meant,h]) fun _ => ?_
    have there := mapped dylink.describe.closure.Insts.CoreOpsFunctionFnMutTupleShared4LibraryShared5Str () (fun l => letters l.name)
      (Iterator.Yields.ofSlice x.libraries 0) (fun l hl => by
        have := (letters_exact (s1 l (by simpa using hl))).1
        exact bind_ok.mpr ⟨_,this,rfl⟩)
    have same_ : (((x.libraries.val.drop 0).map fun l => letters l.name).map WasmBytes.named) = (meant x size align entries tls.val weak.val).needed := by
      simp only [List.drop_zero,List.map_map,meant]
      exact List.map_congr_left fun l hl => named_letters (s1 l hl)
    have := names_append there (by
      intro s hs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
      exact letters_short (s1 l (by simpa using hl))) 2#u8 (count := UScalar.cast .U32 (Slice.len x.libraries)) (by
      rw [UScalar.cast_val_eq]
      simpa using Nat.mod_eq_of_lt (show x.libraries.val.length < 2^32 by simpa [meant] using fits.few.1)) (same_ ▸ fits.needed) w
    rw [same_] at this
    intro room z run
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    exact this room z run
  have exports_ (w : Buffer) : Appends w (piece 3 (exportFlags.part (meant x size align entries tls.val weak.val).exports.toArray)) (if b2 = true then ok w else do
      let i2 ← lift (UScalar.cast .U32 (alloc.vec.Vec.len tls))
      let i3 ← core.slice.Slice.iter (alloc.vec.Vec.deref tls)
      let c ← Iterator.copied.default (IteratorSliceIter (Str × Std.U32)) (BuiltinCopy (Str × Std.U32)) (IteratorSliceIter (Str × Std.U32)) i3
      bald_wasm_image_prefix.bald_wasm_index_sections.dylink.exports
        (IteratorCopied (IteratorSliceIter (Str × Std.U32)) (BuiltinCopy (Str × Std.U32))) w i2 c) := by
    refine part_append (by cases same e2; cases h : tls.val <;> simp [meant,h]) fun _ => ?_
    have there := copied_yields (BuiltinCopy (Str × Std.U32)) (Iterator.Yields.ofSlice (alloc.vec.Vec.deref tls) 0)
    have same_ : (alloc.vec.Vec.deref tls).val.drop 0 = tls.val := by simp [alloc.vec.Vec.deref]
    rw [same_] at there
    have := (WasmSections.dylink_exports_put _ _ _ there s2 (UScalar.cast .U32 (alloc.vec.Vec.len tls)) (by
      rw [UScalar.cast_val_eq]
      simpa using Nat.mod_eq_of_lt (show tls.val.length < 2^32 by simpa [meant] using fits.few.2.1)) fits.exports w)
    intro room z run
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    exact Appends.of (this.as (q := bald_wasm_image_prefix.bald_wasm_index_sections.dylink.exports _ w _ _) rfl) room z run
  have imports_ (w : Buffer) : Appends w (piece 4 (importFlags.part (meant x size align entries tls.val weak.val).imports.toArray)) (if b3 = true then ok w else do
      let i1 ← core.slice.Slice.iter (alloc.vec.Vec.deref weak)
      let rows ← Iterator.map.default (IteratorSliceIter ((Str × Str) × (Std.U32 × Str)))
        dylink.describe.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PairPairShared5StrShared6StrPairU32Shared7StrTupleShared8StrShared9StrU32 i1 ()
      let i3 ← lift (UScalar.cast .U32 (alloc.vec.Vec.len weak))
      bald_wasm_image_prefix.bald_wasm_index_sections.dylink.imports (IteratorMap (IteratorSliceIter ((Str × Str) × (Std.U32 × Str)))
        dylink.describe.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PairPairShared5StrShared6StrPairU32Shared7StrTupleShared8StrShared9StrU32) w i3 rows) := by
    refine part_append (by cases same e3; cases h : weak.val <;> simp [meant,h]) fun _ => ?_
    have there := mapped dylink.describe.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PairPairShared5StrShared6StrPairU32Shared7StrTupleShared8StrShared9StrU32 ()
      (fun i => (i.1.1,i.1.2,i.2.1)) (Iterator.Yields.ofSlice (alloc.vec.Vec.deref weak) 0) (fun ⟨⟨_,_⟩,_,_⟩ _ => rfl)
    have same_ : (alloc.vec.Vec.deref weak).val.drop 0 = weak.val := by simp [alloc.vec.Vec.deref]
    rw [same_] at there
    have rows_ : ((weak.val.map fun i => (i.1.1,i.1.2,i.2.1)).map fun x => (WasmBytes.named x.1,WasmBytes.named x.2.1,x.2.2.val)) =
        (meant x size align entries tls.val weak.val).imports := by simp [meant]
    have := (WasmSections.dylink_imports_put _ _ _ there (by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact s3 i hi) (UScalar.cast .U32 (alloc.vec.Vec.len weak)) (by
      rw [UScalar.cast_val_eq]
      simpa using Nat.mod_eq_of_lt (show weak.val.length < 2^32 by simpa [meant] using fits.few.2.2)) (rows_ ▸ fits.imports) w)
    rw [rows_] at this
    intro room z run
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    exact Appends.of (this.as (q := bald_wasm_image_prefix.bald_wasm_index_sections.dylink.imports _ w _ _) rfl) room z run
  have runpaths_ : Appends p5 (piece 5 (nameList.part (meant x size align entries tls.val weak.val).runpaths.toArray)) (ok p') := by
    have eb : b4 = (meant x size align entries tls.val weak.val).runpaths.isEmpty := by
      have empty : b4 = x.opts.runtime_paths.val.isEmpty := by
        generalize x.opts.runtime_paths = v at e4
        cases same e4
        cases h : v.val <;> simp [h]
      rw [empty,meant,List.isEmpty_map]
    have : (ok p' : Result Buffer) = if b4 = true then ok p5 else ok p' := by
      cases b4 with
      | true => cases same run; rfl
      | false => rfl
    rw [this]
    refine part_append eb fun some_ => ?_
    have : b4 = false := by
      rw [eb]
      cases h : (meant x size align entries tls.val weak.val).runpaths with
      | nil => exact absurd h some_
      | cons => rfl
    subst this
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨r3,hr3,run⟩ := bind_ok.mp run
    ask r3 as ⟨count⟩ from run
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases same e
    obtain ⟨p6,h6,run⟩ := bind_ok.mp run
    cases same run
    have count_ : count.val = x.opts.runtime_paths.val.length := by
      obtain ⟨r,go,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (alloc.vec.Vec.len x.opts.runtime_paths))
      cases same (go.symm.trans hr3)
      by_cases small : (alloc.vec.Vec.len x.opts.runtime_paths).val ≤ U32.max
      · obtain ⟨y,e,is⟩ := yes small
        cases e
        simpa using is
      · cases no (by omega)
    have there := mapped P.Insts.CoreOpsFunctionFnMutTupleShared0StringShared0Str alloc.string.String.as_str letters
      (Iterator.Yields.ofSlice (alloc.vec.Vec.deref x.opts.runtime_paths) 0) (fun r hr => by
        have := (letters_exact (s4 r (by simpa [alloc.vec.Vec.deref] using hr))).1
        exact bind_ok.mpr ⟨_,this,rfl⟩)
    have list_ : (alloc.vec.Vec.deref x.opts.runtime_paths).val.drop 0 = x.opts.runtime_paths.val := by simp [alloc.vec.Vec.deref]
    rw [list_] at there
    have same_ : (x.opts.runtime_paths.val.map letters).map WasmBytes.named = (meant x size align entries tls.val weak.val).runpaths := by
      simp only [List.map_map,meant]
      exact List.map_congr_left fun r hr => named_letters (s4 r hr)
    have := names_append there (by
      intro s hs
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      exact letters_short (s4 r hr)) 5#u8 (count := count) (by simpa using count_) (same_ ▸ fits.runpaths) p5
    rw [same_] at this
    intro room z e
    cases same e
    exact this room _ h6
  have title : Appends p (CoreLink.Codec.name.put "dylink.0") (ok p1) := by
    rw [← h1]
    have := Appends.of (WasmBytes.name_put p (toStr "dylink.0") (by decide +kernel))
    rw [show WasmBytes.named (toStr "dylink.0") = "dylink.0" by decide +kernel] at this
    exact this
  have first := Appends.of ((WasmSections.dylink_sizes_put p1 size align entries).as (q := bald_wasm_image_prefix.bald_wasm_index_sections.dylink.sizes p1 size align entries) rfl)
  rw [h2] at first
  have a := libraries p2
  have b := exports_ p3
  have c := imports_ p4
  rw [show _ = ok p3 from h3] at a
  rw [show _ = ok p4 from h4] at b
  rw [show _ = ok p5 from h5] at c
  rw [pieces]
  exact title.next (first.next (a.next (b.next (c.next runpaths_))))

#print axioms describe_exact
end WasmPrefixLoader
