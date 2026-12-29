import WasmPrefix

/-! The sections that say the types of functions and tags. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix LinkBytes ParseRun WasmFramed WasmPrefix
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (Frame functionSection tagSection)
open CoreLink (putAll)
namespace WasmPrefixFunctions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The number in this module of the type of function `r` of the inputs. -/
def typeOf (objects : List bald_wasm_object.object.Object) (types : List (alloc.vec.Vec Std.U32)) (r : Std.Usize × Std.Usize) : Option Nat := do
  let row ← types[r.1.val]?
  let old ← (← objects[r.1.val]?).functions.val[r.2.val]?
  return (← row.val[old.val]?).val

/-- Functions are written by their types. -/
def written (types : List (Option Nat)) : ByteArray := putAll (fun t => (t.map CoreLink.Codec.u32.put).getD .empty) types

theorem number_append (n : Std.U32) (w : Buffer) : Appends w (CoreLink.Codec.u32.put n.val) (bald_wasm_image_prefix.bald_wasm_binary.binary.uint w n) :=
  .of (WasmBytes.uint_put w n)

omit [Calls σ] in
theorem own_append {fs : Slice (Std.Usize × Std.Usize)} {x : Functions} (p : Buffer) :
    Appends p (written (fs.val.map (typeOf x.objects.val x.type_maps.val))) (Functions.write_own x fs p) := by
  obtain ⟨layout,own,weak,wrappers,tls_type,void_type,objects,types⟩ := x
  have := slice_append fs (Functions.write_own_loop.body objects types)
    (fun r w => do
      let v ← Slice.index_usize types r.1
      let o ← Slice.index_usize objects r.1
      let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) o.functions r.2
      let i ← lift (UScalar.cast .Usize old)
      let new ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
      bald_wasm_image_prefix.bald_wasm_binary.binary.uint w new)
    (fun r => ((typeOf objects.val types.val r).map CoreLink.Codec.u32.put).getD .empty)
    (fun i j w e => by simp [Functions.write_own_loop.body,e]) (fun i j ⟨_,_⟩ w e => by simp [Functions.write_own_loop.body,e])
    (fun r _ w room z run => by
      obtain ⟨v,hv,run⟩ := bind_ok.mp run
      obtain ⟨o,h1,run⟩ := bind_ok.mp run
      obtain ⟨old,h2,run⟩ := bind_ok.mp run
      obtain ⟨_,e,run⟩ := bind_ok.mp run
      cases same e
      obtain ⟨new,h3,run⟩ := bind_ok.mp run
      have h3 := at_vec h3
      rw [widened] at h3
      have is : typeOf objects.val types.val r = some new.val := by simp [typeOf,at_slice hv,at_slice h1,at_vec h2,h3]
      rw [is] at room ⊢
      exact number_append new w room z run) p
  rw [show putAll (fun r => ((typeOf objects.val types.val r).map CoreLink.Codec.u32.put).getD .empty) fs.val = _ from
    WasmSections.putAll_map (fun t : Option Nat => (t.map CoreLink.Codec.u32.put).getD .empty) (typeOf objects.val types.val) fs.val] at this
  exact .started this

/-- The types of the functions that the module defines, in their order. -/
def types (x : Functions) : List (Option Nat) :=
  let layout := x.layout
  let own := x.own.val.map (typeOf x.objects.val x.type_maps.val)
  let void := some x.void_type.val
  layout.ctors_id.toList.map (fun _ => void) ++ (layout.tls_id.toList.map (fun _ => some x.tls_type.val) ++
    (own.take layout.signature_prefix.val ++ (x.weak.val.map (fun s => some s.ty.val) ++
      ((layout.data_relocs_id.toList ++ layout.initializer.toList.map (·.id) ++ layout.global_relocs_id.toList ++ layout.start_id.toList).map (fun _ => void) ++
        (own.drop layout.signature_prefix.val ++ x.wrappers.val.map fun w => some w.1.val)))))

theorem written_append (a b : List (Option Nat)) : written (a ++ b) = written a ++ written b := WasmTypeGroups.putAll_append _ a b

theorem written_some (ns : List Nat) : written (ns.map some) = putAll CoreLink.Codec.u32.put ns := by
  unfold written
  rw [← WasmSections.putAll_map]
  rfl

theorem written_map {T : Type} (f : T → Nat) (l : List T) : written (l.map fun t => some (f t)) = putAll (fun t => CoreLink.Codec.u32.put (f t)) l :=
  (WasmSections.putAll_map (fun t : Option Nat => (t.map CoreLink.Codec.u32.put).getD .empty) (fun t => some (f t)) l).symm

theorem putAll_const {T U : Type} (c : ByteArray) : ∀ {l : List T} {m : List U}, l.length = m.length → putAll (fun _ => c) l = putAll (fun _ => c) m
  | [],[],_ => rfl
  | _ :: l,_ :: m,h => by rw [CoreLink.putAll_cons,CoreLink.putAll_cons,putAll_const c (l := l) (m := m) (by simpa using h)]

theorem optional_append {T : Type} (o : Option T) (n : Std.U32) (w : Buffer) :
    Appends w (written (o.toList.map fun _ => some n.val))
      (if core.option.Option.is_some o = true then bald_wasm_image_prefix.bald_wasm_binary.binary.uint w n else ok w) := by
  cases o with
  | none => exact .done w
  | some _ => simpa [written,putAll,core.option.Option.is_some] using number_append n w

theorem weak_append (stubs : Slice bald_wasm_object.object.Stub) (w : Buffer) :
    Appends w (written (stubs.val.map fun s => some s.ty.val)) (Functions.write_loop0 ⟨stubs,0⟩ w) := by
  have := slice_append stubs Functions.write_loop0.body (fun s w => bald_wasm_image_prefix.bald_wasm_binary.binary.uint w s.ty)
    (fun s => CoreLink.Codec.u32.put s.ty.val) (fun i j w e => by simp [Functions.write_loop0.body,e])
    (fun i j x w e => by simp [Functions.write_loop0.body,e]) (fun s _ w => number_append s.ty w) w
  rw [written_map]
  exact this

theorem wrappers_append (ws : Slice (Std.U32 × alloc.vec.Vec Std.U8)) (w : Buffer) :
    Appends w (written (ws.val.map fun s => some s.1.val)) (Functions.write_loop2 ⟨ws,0⟩ w) := by
  have := slice_append ws Functions.write_loop2.body (fun s w => bald_wasm_image_prefix.bald_wasm_binary.binary.uint w s.1)
    (fun s => CoreLink.Codec.u32.put s.1.val) (fun i j w e => by simp [Functions.write_loop2.body,e])
    (fun i j ⟨_,_⟩ w e => by simp [Functions.write_loop2.body,e]) (fun s _ w => number_append s.1 w) w
  rw [written_map]
  exact this

theorem void_append (n i : Std.U32) {T : Type} (ids : List T) (count : i.val = ids.length) (w : Buffer) :
    Appends w (written (ids.map fun _ => some n.val)) (Functions.write_loop1 ⟨0#u32,i⟩ n w) := by
  obtain ⟨xs,yields,values⟩ := WasmSections.range_yields 0#u32 i ids.length (by simpa using count)
  have length : xs.length = ids.length := by simpa using congrArg List.length values
  have := rows_append (IteratorRange core.iter.range.StepU32) (Functions.write_loop1.body n)
    (fun _ w => bald_wasm_image_prefix.bald_wasm_binary.binary.uint w n) (fun _ => CoreLink.Codec.u32.put n.val)
    (fun i j w e => by
      have e : core.iter.range.IteratorRange.next core.iter.range.StepU32 i = _ := e
      simp [Functions.write_loop1.body,e])
    (fun i j x w e => by
      have e : core.iter.range.IteratorRange.next core.iter.range.StepU32 i = _ := e
      simp [Functions.write_loop1.body,e]) xs (fun _ _ w => number_append n w) _ yields w
  rw [written_map (fun _ => n.val),putAll_const _ length.symm]
  exact this

omit [Calls σ] in
theorem write_functions_exact {x : Functions} {out p out' p' : Buffer} (run : Functions.write x out p = ok (out',p'))
    (small : (CoreLink.Codec.u32.put x.layout.function_count.val ++ written (types x)).size < 2^32)
    (room : out.val.length+(CoreLink.Codec.u32.put x.layout.function_count.val ++ written (types x)).size+6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled (x.layout.function_count.val = 0) 3
      (CoreLink.Codec.u32.put x.layout.function_count.val ++ written (types x)) := by
  unfold Functions.write at run
  split at run
  · rename_i zero
    cases same run
    simp [filled,zero]
  rename_i nonzero
  obtain ⟨p1,clear,run⟩ := bind_ok.mp run
  cases same clear
  obtain ⟨p2,h2,run⟩ := bind_ok.mp run
  obtain ⟨p3,h3,run⟩ := bind_ok.mp run
  obtain ⟨p4,h4,run⟩ := bind_ok.mp run
  obtain ⟨⟨before,after⟩,cut,run⟩ := bind_ok.mp run
  obtain ⟨p5,h5,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same e
  obtain ⟨p6,h6,run⟩ := bind_ok.mp run
  obtain ⟨voids,hvoids,run⟩ := bind_ok.mp run
  obtain ⟨p7,h7,run⟩ := bind_ok.mp run
  obtain ⟨p8,h8,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same e
  obtain ⟨p9,h9,run⟩ := bind_ok.mp run
  obtain ⟨out2,sec,run⟩ := bind_ok.mp run
  cases same run
  have count : voids.val = (x.layout.data_relocs_id.toList ++ x.layout.initializer.toList.map (·.id) ++
      x.layout.global_relocs_id.toList ++ x.layout.start_id.toList).length := by
    unfold bald_wasm_memory_types.FinalFunctions.runtime_void_count at hvoids
    obtain ⟨_,e,hvoids⟩ := bind_ok.mp hvoids; cases same e
    obtain ⟨_,e,hvoids⟩ := bind_ok.mp hvoids; cases same e
    obtain ⟨_,a,hvoids⟩ := bind_ok.mp hvoids
    obtain ⟨_,e,hvoids⟩ := bind_ok.mp hvoids; cases same e
    obtain ⟨_,b,hvoids⟩ := bind_ok.mp hvoids
    obtain ⟨_,e,hvoids⟩ := bind_ok.mp hvoids; cases same e
    have one {T : Type} (o : Option T) : o.toList.length ≤ 1 := by cases o <;> simp
    have := one x.layout.data_relocs_id
    have := one x.layout.initializer
    have := one x.layout.global_relocs_id
    have := one x.layout.start_id
    have a := summed (by first | exact .inl a | exact .inr a) (bit _) (bit _) (by omega)
    have b := summed (by first | exact .inl b | exact .inr b) a (bit _) (by omega)
    have c := summed (by first | exact .inl hvoids | exact .inr hvoids) b (bit _) (by omega)
    simp only [List.length_append,List.length_map]
    exact c
  have split_ : before.val = x.own.val.take x.layout.signature_prefix.val ∧
      after.val = x.own.val.drop x.layout.signature_prefix.val := by
    unfold core.slice.Slice.split_at at cut
    split at cut
    · cases same cut; simp
    · simp at cut
  have all := (number_append x.layout.function_count (alloc.vec.Vec.from [] (by simp))).bind fun w =>
    (optional_append x.layout.ctors_id x.void_type w).bind fun w => (optional_append x.layout.tls_id x.tls_type w).bind fun w =>
      (own_append (fs := before) (x := x) w).bind fun w => (weak_append x.weak w).bind fun w => (void_append x.void_type voids _ count w).bind fun w =>
        (own_append (fs := after) (x := x) w).bind fun w => wrappers_append x.wrappers w
  simp only [← written_append] at all
  rw [split_.1,split_.2,List.map_take,List.map_drop] at all
  change Appends _ (_ ++ written (types x)) _ at all
  have wrote := all (by simp at room ⊢; omega) p'
    (bind_ok.mpr ⟨_,h2,bind_ok.mpr ⟨_,h3,bind_ok.mpr ⟨_,h4,bind_ok.mpr ⟨_,h5,bind_ok.mpr ⟨_,h6,bind_ok.mpr ⟨_,h7,bind_ok.mpr ⟨_,h8,h9⟩⟩⟩⟩⟩⟩⟩)
  have positive : x.layout.function_count.val ≠ 0 := fun h => nonzero (UScalar.eq_of_val_eq (by simpa using h))
  simp only [filled,positive,decide_false,Bool.false_eq_true,ite_false]
  exact finished (by simpa [bytes] using wrote) small room sec

/-! ### Tags -/

/-- The number in this module of the type of tag `r` of the inputs. -/
def tagType (objects : List bald_wasm_object.object.Object) (types : List (alloc.vec.Vec Std.U32)) (r : Std.Usize × Std.Usize) : Option Std.U32 := do
  let row ← types[r.1.val]?
  let old ← (← objects[r.1.val]?).tags.val[r.2.val]?
  row.val[old.val]?

omit [Calls σ] in
theorem write_tags_exact {tags : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) alloc.alloc.Global} {objects maps}
    {out p out' p' : Buffer} (run : write_tags tags objects maps out p = ok (out',p')) {ns : List Std.U32}
    (found : tags.entries.map (fun t => tagType objects.val maps.val t.1) = ns.map some) (few : tags.entries.length < 2^32)
    (small : (tagSection.put (ns.map (·.val)).toArray).size < 2^32)
    (room : out.val.length+(tagSection.put (ns.map (·.val)).toArray).size+6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled ns.isEmpty 13 (tagSection.put (ns.map (·.val)).toArray) := by
  have size : tags.entries.length = ns.length := by simpa using congrArg List.length found
  unfold write_tags at run
  obtain ⟨b,empty,run⟩ := bind_ok.mp run
  cases same empty
  unfold filled
  rw [show ns.isEmpty = tags.entries.isEmpty by cases h : tags.entries <;> cases g : ns <;> simp_all]
  cases he : tags.entries.isEmpty with
  | true => rw [he] at run; cases same run; simp
  | false =>
    rw [he] at run
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨i,iter_,run⟩ := bind_ok.mp run
    obtain ⟨m,map_,run⟩ := bind_ok.mp run
    obtain ⟨n,count,run⟩ := bind_ok.mp run
    obtain ⟨k,cast_,run⟩ := bind_ok.mp run
    obtain ⟨p2,rows,run⟩ := bind_ok.mp run
    obtain ⟨out2,sec,run⟩ := bind_ok.mp run
    cases same run
    cases same clear
    cases same iter_
    cases same map_
    cases same cast_
    have count : n.val = tags.entries.length := by
      unfold alloc.collections.btree.set.BTreeSet.len alloc.collections.btree.map.BTreeMap.len at count
      split at count
      · cases same count; rfl
      · simp at count
    have items : ∀ l : List ((Std.Usize × Std.Usize) × Unit),
        (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (Std.Usize × Std.Usize)).Yields l (l.map (·.1)) := by
      intro l
      induction l with
      | nil => exact .nil (t := []) rfl
      | cons x l ih => exact .cons (t := l) rfl ih
    have there := mapped write_tags.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeU32 (maps,objects)
      (fun r => (tagType objects.val maps.val r).getD 0#u32) (items tags.entries) (fun r hr => by
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        have mem := List.mem_map_of_mem (f := fun t : (Std.Usize × Std.Usize) × Unit => tagType objects.val maps.val t.1) ht
        rw [found] at mem
        obtain ⟨n,_,is⟩ := List.mem_map.mp mem
        rw [← is]
        obtain ⟨⟨a,b⟩,_⟩ := t
        simp only [tagType,Option.bind_eq_bind,eq_comm (a := some n),Option.bind_eq_some_iff] at is
        obtain ⟨row,h1,o,h2,old,h3,h4⟩ := is
        have wide : (UScalar.cast .Usize old : Std.Usize).val = old.val := widened _
        have a1 := index_slice h1
        have a2 := index_slice h2
        have a3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) o.tags b = ok old := index_vec h3
        have a4 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) row (UScalar.cast .Usize old) = ok n :=
          index_vec (by rw [wide]; exact h4)
        exact bind_ok.mpr ⟨_,a1,bind_ok.mpr ⟨_,a2,bind_ok.mpr ⟨_,a3,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,a4,rfl⟩⟩⟩⟩⟩)
    have put := WasmSections.tags_put _ _ _ there (UScalar.cast .U32 n) (by
      rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by rw [count]; exact few),count]; simp) (alloc.vec.Vec.from [] (by simp))
    have back : (tags.entries.map (·.1)).map (fun r => (tagType objects.val maps.val r).getD 0#u32) = ns := by
      have := congrArg (List.map fun o : Option Std.U32 => o.getD 0#u32) found
      simpa [Function.comp_def] using this
    rw [back] at put
    exact closes put rows small room sec

#print axioms write_functions_exact
#print axioms write_tags_exact
end WasmPrefixFunctions
