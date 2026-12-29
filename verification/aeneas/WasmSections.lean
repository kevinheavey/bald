import WasmTypeWriters
import WasmIndexSections
import WasmLinkTables
import WasmLinkTablesCustom

/-! The sections that number a module's types, imports, functions, tables,
memories, tags, globals and exports, and the parts of `dylink.0`. An iterator
gives the rows, and `Yields` says which ones. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_index_sections LinkBytes
open CoreLink (Codec putAll)
open Aeneas.Std.core.iter.traits.iterator (Iterator)
open WasmLink.Tables (Placement.flags)
namespace WasmSections

/-! ### Loops that write one row at a time -/

theorem assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind x f) g = Std.bind x fun x => Std.bind (f x) g := by simp

theorem rows_put {I T : Type} (it : Iterator I T) (body : I → Buffer → Result (ControlFlow (I × Buffer) Buffer))
    (write : T → Buffer → Result Buffer) (code : T → ByteArray)
    (stop : ∀ i j w, it.next i = ok (none,j) → body i w = ok (done w))
    (next : ∀ i j x w, it.next i = ok (some x,j) → body i w = Std.bind (write x w) fun w => ok (cont (j,w)))
    (xs : List T) (puts : ∀ x ∈ xs, ∀ w, Puts w (code x) (write x w)) (i : I) (run : it.Yields i xs) (out : Buffer) :
    Puts out (putAll code xs) (loop (fun (i,w) => body i w) (i,out)) := by
  induction xs generalizing i out with
  | nil =>
    cases run with | nil step =>
    refine (Puts.done out).as ?_
    rw [loop.eq_def]
    simp only [stop _ _ _ step,bind_ok]
  | cons x xs ih =>
    cases run with | @cons _ j _ _ step rest =>
    simp only [List.mem_cons,forall_eq_or_imp] at puts
    rw [CoreLink.putAll_cons]
    refine Puts.as ((puts.1 out).bind fun w => ih puts.2 j rest w) ?_
    rw [loop.eq_def]
    change Std.bind (body i out) _ = _
    rw [next _ _ _ _ step]
    refine (assoc _ _ _).trans ?_
    simp only [bind_ok]

theorem putAll_map {α β : Type} (code : β → ByteArray) (f : α → β) (xs : List α) :
    putAll (fun x => code (f x)) xs = putAll code (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,CoreLink.putAll_cons,ih]

theorem uint_same : @bald_wasm_index_sections.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl

private theorem name_same : @bald_wasm_index_sections.bald_wasm_binary.binary.name = @_root_.bald_wasm_binary.binary.name := rfl

private theorem section_same : @bald_wasm_index_sections.bald_wasm_binary.binary.section = @_root_.bald_wasm_binary.binary.section := rfl

private theorem global_same : @bald_wasm_index_sections.bald_wasm_value_types.write_global = @_root_.bald_wasm_value_types.write_global := rfl

/-- A counted list, once its rows are written. -/
theorem counted_put {α β : Type} (codec : Codec β) (f : α → β) (xs : List α) (count : Std.U32) (size : count.val = xs.length)
    (out : Buffer) (rest : Buffer → Result Buffer) (puts : ∀ w, Puts w (putAll (fun x => codec.put (f x)) xs) (rest w)) :
    Puts out (codec.vec.put (xs.map f).toArray)
      (Std.bind (bald_wasm_index_sections.bald_wasm_binary.binary.uint out count) rest) := by
  have first := WasmBytes.uint_put out count
  rw [← uint_same,size] at first
  have := first.bind puts
  rw [putAll_map] at this
  simpa [Codec.vec,Codec.u32,Codec.unsigned] using this

theorem raws : raw 0#u8 = 0 ∧ raw 1#u8 = 1 ∧ raw 2#u8 = 2 ∧ raw 3#u8 = 3 ∧ raw 4#u8 = 4 := by decide

/-! ### Rows -/

def table (t : bald_wasm_index_sections.bald_wasm_types.table_type.TableType) : _root_.bald_wasm_types.table_type.TableType :=
  ⟨t.element,t.wide,t.minimum,t.maximum⟩

def growth : bald_wasm_index_sections.bald_wasm_memory_policy.Growth → _root_.bald_wasm_binary.bald_wasm_memory_policy.Growth
  | .Unbounded => .Unbounded
  | .Bounded n => .Bounded n
  | .Shared n => .Shared n

def page : bald_wasm_index_sections.bald_wasm_memory_policy.PageSize → _root_.bald_wasm_binary.bald_wasm_memory_policy.PageSize
  | .Byte => .Byte
  | .Standard => .Standard

def memory (m : bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType) : _root_.bald_wasm_binary.bald_wasm_memory_policy.MemoryType :=
  ⟨m.initial,growth m.growth,page m.page,m.memory64⟩

theorem table_put (out : Buffer) (t : bald_wasm_index_sections.bald_wasm_types.table_type.TableType)
    (packed : WasmValues.Packed t.element) :
    Puts out (WasmLink.Tables.tableType.put (WasmTypeWriters.table (table t)))
      (bald_wasm_index_sections.bald_wasm_types.table_type.TableType.write t out) :=
  (WasmTypeWriters.table_type_put out (table t) packed).as rfl

private theorem byte_page (a : bald_wasm_index_sections.bald_wasm_memory_policy.PageSize) :
    bald_wasm_index_sections.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq a .Byte =
      _root_.bald_wasm_binary.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq (page a) .Byte := by
  cases a <;> simp [page,WasmBytes.byte_page,bald_wasm_index_sections.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq,
    Discriminant.read_discriminant,bald_wasm_index_sections.bald_wasm_memory_policy.PageSize.read_discriminant]

theorem limits_put (out : Buffer) (m : bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType) :
    Puts out (WasmLink.Tables.limits.put (WasmBytes.limits (memory m)))
      (bald_wasm_index_sections.bald_wasm_binary.binary.memory_type out m) := by
  refine (WasmBytes.memory_type_put out (memory m)).as ?_
  unfold bald_wasm_index_sections.bald_wasm_binary.binary.memory_type _root_.bald_wasm_binary.binary.memory_type
  have := byte_page m.page
  obtain ⟨min,growth,custom,wide⟩ := m
  simp only [bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType.impl.page,
    _root_.bald_wasm_binary.bald_wasm_memory_policy.MemoryType.impl.page,memory,bind_ok] at this ⊢
  rw [this]
  cases growth <;> rfl

private theorem tag_put (out : Buffer) (ty : Std.U32) : Puts out (WasmLink.Tables.tagType.put ty.val) (tag out ty) := by
  have := (Puts.push out 0#u8).bind fun w => WasmBytes.uint_put w ty
  simpa [WasmLink.Tables.tagType,Codec.choice,Codec.byte,tag,uint_same,raws] using this

/-- The reference's form of an import. -/
def item : Item → WasmLink.External
  | .Function ty => .func ty.val
  | .Table ty => .table (WasmTypeWriters.table (table ty))
  | .Memory ty => .memory (WasmBytes.limits (memory ty))
  | .Global ty => .global (WasmValues.global ty)
  | .Tag ty => .tag ty.val

def row (i : Import) : WasmLink.Import := ⟨WasmBytes.named i.module,WasmBytes.named i.name,item i.item⟩

/-- Lengths fit in 32 bits, and packed types are ones that Bald makes. -/
def Fits (i : Import) : Prop :=
  i.module.val.length < 2 ^ 32 ∧ i.name.val.length < 2 ^ 32 ∧ match i.item with
    | .Table ty => WasmValues.Packed ty.element
    | .Global ty => WasmValues.Packed ty
    | _ => True

theorem import_put (out : Buffer) (i : Import) (fits : Fits i) :
    Puts out (WasmLink.Tables.importEntry.put (row i)) (Import.write i out) := by
  obtain ⟨module,label,it⟩ := i
  obtain ⟨a,b,c⟩ := fits
  change Puts out (Codec.name.put (WasmBytes.named module) ++ (Codec.name.put (WasmBytes.named label) ++
    WasmLink.Tables.external.put (item it))) _
  unfold Import.write
  rw [name_same,uint_same,global_same]
  refine (WasmBytes.name_put out module a).bind fun w => (WasmBytes.name_put w label b).bind fun w => ?_
  cases it with
  | Function ty => simpa [WasmLink.Tables.external,Codec.choice,Codec.byte,Codec.form,WasmLink.Tables.External.tag,item,raws]
      using (Puts.push w 0#u8).bind fun w => WasmBytes.uint_put w ty
  | Table ty => simpa [WasmLink.Tables.external,Codec.choice,Codec.byte,Codec.form,WasmLink.Tables.External.tag,item,raws]
      using (Puts.push w 1#u8).bind fun w => table_put w ty c
  | Memory ty => simpa [WasmLink.Tables.external,Codec.choice,Codec.byte,Codec.form,WasmLink.Tables.External.tag,item,raws]
      using (Puts.push w 2#u8).bind fun w => limits_put w ty
  | Global ty => simpa [WasmLink.Tables.external,Codec.choice,Codec.byte,Codec.form,WasmLink.Tables.External.tag,item,raws]
      using (Puts.push w 3#u8).bind fun w => WasmValues.write_global_put w ty c
  | Tag ty => simpa [WasmLink.Tables.external,Codec.choice,Codec.byte,Codec.form,WasmLink.Tables.External.tag,item,raws]
      using (Puts.push w 4#u8).bind fun w => tag_put w ty

/-! ### Sections -/

theorem imports_put {I : Type} (it : Iterator I Import) (rows : I) (xs : List Import) (run : it.Yields rows xs)
    (fits : ∀ x ∈ xs, Fits x) (count : Std.U32) (size : count.val = xs.length) (out : Buffer) :
    Puts out (WasmLink.Tables.importSection.put (xs.map row).toArray) (imports it out count rows) := by
  refine counted_put WasmLink.Tables.importEntry row xs count size out _ fun w => ?_
  exact rows_put it (imports_loop.body it) Import.write _ (fun i j w e => by simp [imports_loop.body,e])
    (fun i j x w e => by simp [imports_loop.body,e]) xs (fun x m w => import_put w x (fits x m)) rows run w

/-- The function section, and the functions in an element segment. -/
theorem indices_put {I : Type} (it : Iterator I Std.U32) (rows : I) (xs : List Std.U32) (run : it.Yields rows xs)
    (count : Std.U32) (size : count.val = xs.length) (out : Buffer) :
    Puts out (WasmLink.Tables.functionSection.put (xs.map (·.val)).toArray) (indices it out count rows) := by
  refine counted_put Codec.u32 (·.val) xs count size out _ fun w => ?_
  exact rows_put it (indices_loop.body it) (fun x w => bald_wasm_index_sections.bald_wasm_binary.binary.uint w x) _
    (fun i j w e => by simp [indices_loop.body,e]) (fun i j x w e => by simp [indices_loop.body,e]) xs
    (fun x _ w => WasmBytes.uint_put w x) rows run w

theorem tags_put {I : Type} (it : Iterator I Std.U32) (rows : I) (xs : List Std.U32) (run : it.Yields rows xs)
    (count : Std.U32) (size : count.val = xs.length) (out : Buffer) :
    Puts out (WasmLink.Tables.tagSection.put (xs.map (·.val)).toArray) (tags it out count rows) := by
  refine counted_put WasmLink.Tables.tagType (·.val) xs count size out _ fun w => ?_
  exact rows_put it (tags_loop.body it) (fun x w => tag w x) _ (fun i j w e => by simp [tags_loop.body,e])
    (fun i j x w e => by simp [tags_loop.body,e]) xs (fun x _ w => tag_put w x) rows run w

/-- The rows of a slice, whose length is the count. -/
private theorem slice_put {α β : Type} (codec : Codec β) (f : α → β) (rows : Slice α) (small : rows.val.length < 2 ^ 32)
    (body : core.slice.iter.Iter α → Buffer → Result (ControlFlow (core.slice.iter.Iter α × Buffer) Buffer))
    (write : α → Buffer → Result Buffer)
    (stop : ∀ i j w, core.slice.iter.IteratorSliceIter.next i = ok (none,j) → body i w = ok (done w))
    (next : ∀ i j x w, core.slice.iter.IteratorSliceIter.next i = ok (some x,j) →
      body i w = Std.bind (write x w) fun w => ok (cont (j,w)))
    (puts : ∀ x ∈ rows.val, ∀ w, Puts w (codec.put (f x)) (write x w)) (out : Buffer) :
    Puts out (codec.vec.put (rows.val.map f).toArray)
      (Std.bind (bald_wasm_index_sections.bald_wasm_binary.binary.uint out (UScalar.cast .U32 (Slice.len rows))) fun out =>
        Std.bind (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rows) fun iter =>
          loop (fun (i,w) => body i w) (iter,out)) := by
  refine counted_put codec f rows.val _ ?_ out _ fun w => ?_
  · rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  · obtain ⟨i,each,yields⟩ : ∃ i, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rows = ok i ∧
        (core.iter.traits.iterator.IteratorSliceIter α).Yields i rows.val := ⟨_,rfl,by simpa using Iterator.Yields.ofSlice rows 0⟩
    simp only [each,bind_ok]
    exact rows_put _ body write _ stop next rows.val puts i yields w

theorem tables_put (rows : Slice bald_wasm_index_sections.bald_wasm_types.table_type.TableType) (small : rows.val.length < 2 ^ 32)
    (packed : ∀ x ∈ rows.val, WasmValues.Packed x.element) (out : Buffer) :
    Puts out (WasmLink.Tables.tableSection.put (rows.val.map fun t => WasmTypeWriters.table (table t)).toArray) (tables out rows) := by
  refine Puts.as (s := WasmLink.Tables.tableType.vec.put _) (slice_put WasmLink.Tables.tableType _ rows small tables_loop.body
    bald_wasm_index_sections.bald_wasm_types.table_type.TableType.write (fun i j w e => by simp [tables_loop.body,e])
    (fun i j x w e => by simp [tables_loop.body,e]) (fun x m w => table_put w x (packed x m)) out) ?_
  simp only [tables,lift,bind_ok]
  rfl

/-- Encoded groups are written as the types that they encode. -/
theorem types_put (groups : Slice (alloc.vec.Vec Std.U8)) (small : groups.val.length < 2 ^ 32) (ts : List WasmLink.FuncType)
    (same : groups.val.map (fun g => bytes g.val) = ts.map WasmLink.Tables.funcType.put) (out : Buffer) :
    Puts out (WasmLink.Tables.typeSection.put ts.toArray) (types out groups) := by
  have size : groups.val.length = ts.length := by simpa using congrArg List.length same
  have rows : putAll WasmLink.Tables.funcType.put ts = putAll (fun g : alloc.vec.Vec Std.U8 => bytes g.val) groups.val := by
    have (l : List ByteArray) : putAll id l = l.foldr (· ++ ·) .empty := by
      induction l with
      | nil => rfl
      | cons x xs ih => rw [CoreLink.putAll_cons,ih]; rfl
    rw [show WasmLink.Tables.funcType.put = fun t => id (WasmLink.Tables.funcType.put t) from rfl,putAll_map,← same,← putAll_map]
    rfl
  obtain ⟨i,each,yields⟩ : ∃ i, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter groups = ok i ∧
      (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U8)).Yields i groups.val :=
    ⟨_,rfl,by simpa using Iterator.Yields.ofSlice groups 0⟩
  have first := WasmBytes.uint_put out (UScalar.cast .U32 (Slice.len groups))
  have count : (UScalar.cast .U32 (Slice.len groups)).val = ts.length := by
    rw [UScalar.cast_val_eq,← size]; exact Nat.mod_eq_of_lt small
  rw [count] at first
  have := first.bind fun w => rows_put (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U8)) types_loop.body
    (fun g w => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w (alloc.vec.Vec.deref g)) (fun g => bytes g.val)
    (fun i j w e => by
      have e : core.slice.iter.IteratorSliceIter.next i = _ := e
      simp [types_loop.body,e])
    (fun i j x w e => by
      have e : core.slice.iter.IteratorSliceIter.next i = _ := e
      simp [types_loop.body,e]) groups.val (fun g _ w => by
      rw [← WasmTypeMerge.deref_val g]; exact Puts.extend w (alloc.vec.Vec.deref g)) i yields w
  rw [← rows] at this
  refine Puts.as (s := WasmLink.Tables.typeSection.put ts.toArray)
    (by simpa [WasmLink.Tables.typeSection,Codec.block,Codec.vec,Codec.u32,Codec.unsigned] using this) ?_
  simp only [types,lift,bind_ok,each,uint_same]
  rfl

theorem memory_put (out : Buffer) (m : bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType) :
    Puts out (WasmLink.Tables.memorySection.put #[WasmBytes.limits (memory m)]) (bald_wasm_index_sections.memory out m) := by
  have := ((WasmBytes.uint_put out 1#u32).bind fun w => limits_put w m).as (q := bald_wasm_index_sections.memory out m) rfl
  simpa [WasmLink.Tables.memorySection,Codec.block,Codec.vec,Codec.u32,Codec.unsigned] using this

/-- The bytes that take an operand's place. -/
def operand (r : Operand) : ByteArray :=
  if r.signed then (Codec.signed 33).put r.index.val else Codec.u32.put r.index.val

/-- An initializer with its operands replaced, from byte `k` on, if they are in order. -/
def spliced (v : List Std.U8) : List Operand → Nat → Option ByteArray
  | [], k => if k ≤ v.length then some (bytes (v.drop k)) else none
  | r :: rs, k =>
    if k ≤ r.start.val ∧ r.start.val ≤ v.length then
      (spliced v rs r.end.val).map (bytes ((v.take r.start.val).drop k) ++ operand r ++ ·)
    else none

private theorem signed_same :
    @bald_wasm_index_sections.bald_binary_write.write_sleb128 = @_root_.bald_binary_write.write_sleb128 := rfl

private theorem spliced_put {I : Type} (it : Iterator I Operand) (source : Slice Std.U8) (rs : List Operand) (i : I)
    (run : it.Yields i rs) (k : Std.Usize) (code : ByteArray) (h : spliced source.val rs k.val = some code) (out : Buffer) :
    Puts out code (do
      let (w,copied) ← initializer_loop it i out source k
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) source ⟨copied⟩
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w s) := by
  induction rs generalizing i k code out with
  | nil =>
    cases run with | @nil _ j step =>
    simp only [spliced,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨inside,rfl⟩ := h
    obtain ⟨part,cut,same,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨k⟩ source inside)
    have same : part.val = source.val.drop k.val := same
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) source ⟨k⟩ = ok part := cut
    rw [← same]
    refine (Puts.extend out part).as ?_
    unfold initializer_loop
    rw [loop.eq_def]
    simp only [initializer_loop.body,step,bind_ok,uncurry,cut]
  | cons r rs ih =>
    cases run with | @cons _ j _ _ step rest =>
    simp only [spliced,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at h
    obtain ⟨⟨low,high⟩,later,others,rfl⟩ := h
    obtain ⟨part,cut,same,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨k,r.start⟩ source low high)
    have same : part.val = (source.val.take r.start.val).drop k.val := same.trans List.drop_take.symm
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) source ⟨k,r.start⟩ = ok part := cut
    have number (w : Buffer) : Puts w (operand r) (if r.signed then
        bald_wasm_index_sections.bald_binary_write.write_sleb128 w (core.convert.num.FromI64U32.from r.index)
        else bald_wasm_index_sections.bald_wasm_binary.binary.uint w r.index) := by
      unfold operand
      by_cases signed : r.signed
      · rw [ite_eq_left signed,ite_eq_left signed,signed_same]
        have := LebPut.write_sleb128_put w (core.convert.num.FromI64U32.from r.index)
        rwa [show (core.convert.num.FromI64U32.from r.index).val = r.index.val by simp [core.convert.num.FromI64U32.from]] at this
      · rw [ite_eq_right signed,ite_eq_right signed]
        exact WasmBytes.uint_put w r.index
    rw [← same]
    intro room
    simp only [ByteArray.size_append] at room
    obtain ⟨a,copy,wa⟩ := Puts.extend out part (by omega)
    have ga := grown wa
    obtain ⟨b,put,wb⟩ := number a (by omega)
    have gb := grown wb
    obtain ⟨c,go,wc⟩ := ih j rest r.end later others b (by omega)
    refine ⟨c,?_,by rw [wc,wb,wa]; simp only [ByteArray.append_assoc]⟩
    have body : initializer_loop.body it source i out k = ok (.cont (j,b,r.end)) := by
      cases signed : r.signed <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false] at put <;>
        simp only [initializer_loop.body,step,bind_ok,uncurry,cut,copy,lift,signed,Bool.false_eq_true,ite_true,ite_false,put]
    have turn : initializer_loop it i out source k = initializer_loop it j b source r.end := by
      unfold initializer_loop
      conv => lhs; rw [loop.eq_def]
      exact Straight.pass body _
    rw [turn]
    exact go

/-- The bytes between the operands stay as they are. -/
theorem initializer_put {I : Type} (it : Iterator I Operand) (rows : I) (rs : List Operand) (run : it.Yields rows rs)
    (source : Slice Std.U8) (code : ByteArray) (h : spliced source.val rs 0 = some code) (out : Buffer) :
    Puts out code (initializer it out source rows) :=
  spliced_put it source rs rows run 0#usize code h out

theorem global_value_put (out : Buffer) (index : Std.U32) :
    Puts out (WasmLink.Tables.expression [.global index.val]) (global_value out index) := by
  refine Puts.as ?_ rfl
  have : WasmLink.Tables.expression [.global index.val] =
      CoreLink.single (raw 35#u8) ++ (Codec.u32.put index.val ++ CoreLink.single (raw 11#u8)) := by
    simp [WasmLink.Tables.expression,WasmLink.Tables.constants,WasmLink.Tables.constant,Codec.choice,
      WasmLink.Tables.Constant.tag,WasmLink.Tables.constantArm,Codec.form,Codec.byte,ByteArray.append_assoc]
    rfl
  rw [this]
  exact (Puts.push out 35#u8).bind fun w => (WasmBytes.uint_put w index).bind fun w => Puts.push w 11#u8

/-- The reference keeps an expression as its bytes. -/
theorem global_put (out : Buffer) (ty : Std.U32) (packed : WasmValues.Packed ty) (init : Slice Std.U8) :
    Puts out (WasmLink.Tables.globalEntry.put ⟨WasmValues.global ty,bytes init.val⟩) (global out ty init) :=
  (WasmValues.write_global_put out ty packed).bind fun w => Puts.extend w init

theorem globals_put {I : Type} (it : Iterator I (Std.U32 × Slice Std.U8)) (rows : I) (xs : List (Std.U32 × Slice Std.U8))
    (run : it.Yields rows xs) (packed : ∀ x ∈ xs, WasmValues.Packed x.1) (count : Std.U32) (size : count.val = xs.length)
    (out : Buffer) :
    Puts out (WasmLink.Tables.globalSection.put (xs.map fun x => ⟨WasmValues.global x.1,bytes x.2.val⟩).toArray)
      (globals it out count rows) := by
  refine counted_put WasmLink.Tables.globalEntry (fun x : Std.U32 × Slice Std.U8 => ⟨WasmValues.global x.1,bytes x.2.val⟩)
    xs count size out _ fun w => ?_
  exact rows_put it (globals_loop.body it) (fun x w => global w x.1 x.2) _ (fun i j w e => by simp [globals_loop.body,e])
    (fun i j ⟨_,_⟩ w e => by simp [globals_loop.body,e]) xs (fun x m w => global_put w x.1 (packed x m) x.2) rows run w

/-- The space whose number an export holds. -/
def space (k : Std.U8) : WasmLink.Space :=
  if k.val = 0 then .func else if k.val = 1 then .table else if k.val = 2 then .memory else if k.val = 3 then .global else .tag

private theorem space_put (k : Std.U8) (known : k.val < 5) : WasmLink.Tables.space.put (space k) = CoreLink.single (raw k) := by
  rw [raw_ofNat k k.val rfl]
  unfold space
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
  rcases this with h | h | h | h | h <;> rw [h] <;> rfl

theorem exports_put {I : Type} (it : Iterator I (Str × Std.U8 × Std.U32)) (rows : I) (xs : List (Str × Std.U8 × Std.U32))
    (run : it.Yields rows xs) (known : ∀ x ∈ xs, x.1.val.length < 2 ^ 32 ∧ x.2.1.val < 5) (count : Std.U32)
    (size : count.val = xs.length) (out : Buffer) :
    Puts out (WasmLink.Tables.exportSection.put (xs.map fun x => ⟨WasmBytes.named x.1,space x.2.1,x.2.2.val⟩).toArray)
      (exports it out count rows) := by
  refine counted_put WasmLink.Tables.exportEntry (fun x : Str × Std.U8 × Std.U32 => ⟨WasmBytes.named x.1,space x.2.1,x.2.2.val⟩)
    xs count size out _ fun w => ?_
  refine rows_put it (exports_loop.body it) (fun x w =>
      Std.bind (bald_wasm_index_sections.bald_wasm_binary.binary.name w x.1) fun w => Std.bind (alloc.vec.Vec.push w x.2.1) fun w =>
        bald_wasm_index_sections.bald_wasm_binary.binary.uint w x.2.2) _ (fun i j w e => by simp [exports_loop.body,e])
    (fun i j ⟨_,_,_⟩ w e => by simp [exports_loop.body,e]) xs (fun x m w => ?_) rows run w
  obtain ⟨short,k⟩ := known x m
  change Puts w (Codec.name.put _ ++ (WasmLink.Tables.space.put _ ++ Codec.u32.put _)) _
  rw [space_put _ k]
  exact (WasmBytes.name_put w x.1 short).bind fun w => (Puts.push w x.2.1).bind fun w => WasmBytes.uint_put w x.2.2

/-! ### Element segments of functions -/

theorem function_found (n : Nat) (h : n < 2 ^ 32) :
    WasmLink.Tables.functionOf (WasmLink.Tables.functionRef n) = some n := by
  have ok : WasmLink.Tables.constants.ok [.refFunc n] := by
    simpa [WasmLink.Tables.constants,WasmLink.Tables.constant,Codec.choice,WasmLink.Tables.Constant.tag,
      WasmLink.Tables.constantArm,Codec.form,Codec.u32,Codec.unsigned,Codec.byte] using h
  have := WasmLink.Tables.constants.exact _ ok (WasmLink.Tables.functionRef n) 0 (.whole _)
  unfold WasmLink.Tables.functionOf
  rw [this]
  exact ite_eq_left rfl

private theorem functions_code (ns : List Nat) (small : ∀ n ∈ ns, n < 2 ^ 32) :
    putAll (Codec.u32.form WasmLink.Tables.functionRef WasmLink.Tables.functionOf WasmLink.Tables.functionOf_eq).put
      (ns.map WasmLink.Tables.functionRef) = putAll Codec.u32.put ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at small
    rw [List.map_cons,CoreLink.putAll_cons,CoreLink.putAll_cons,ih small.2]
    simp only [Codec.form,function_found n small.1]
    rfl

/-- A segment of functions is written with their bare indices. -/
theorem segment_code (p : WasmLink.Placement) (ns : List Nat) (small : ∀ n ∈ ns, n < 2 ^ 32) :
    WasmLink.Tables.elementEntry.put ⟨p,WasmLink.Tables.functionType,(ns.map WasmLink.Tables.functionRef).toArray⟩ =
      Codec.u32.put (Placement.flags p) ++ ((WasmLink.Tables.placement (Placement.flags p)).put p ++
        ((WasmLink.Tables.elementType (Placement.flags p)).put WasmLink.Tables.functionType ++ Codec.u32.vec.put ns.toArray)) := by
  have flags : WasmLink.Tables.Element.flags ⟨p,WasmLink.Tables.functionType,(ns.map WasmLink.Tables.functionRef).toArray⟩ = (Placement.flags p) := by
    refine ite_eq_left ⟨rfl,?_⟩
    simp only [List.all_toArray,List.all_eq_true]
    intro e m
    obtain ⟨n,k,rfl⟩ := List.mem_map.mp m
    rw [function_found n (small n k)]
    rfl
  have few : (Placement.flags p) < 4 := by unfold WasmLink.Tables.Placement.flags; split <;> decide
  simp only [WasmLink.Tables.elementEntry,Codec.choice,flags,ite_eq_left (show (Placement.flags p) < 8 by omega),ite_eq_left few,Codec.map,
    Codec.pair,Codec.vec,functions_code ns small,List.size_toArray,List.length_map]

theorem table_functions_put {I : Type} (it : Iterator I Std.U32) (rows : I) (xs : List Std.U32) (run : it.Yields rows xs)
    (count : Std.U32) (size : count.val = xs.length) (table : Std.U32) (offset : Slice Std.U8) (out : Buffer) :
    Puts out (WasmLink.Tables.elementEntry.put ⟨.active table.val (bytes offset.val),WasmLink.Tables.functionType,
        (xs.map fun x => WasmLink.Tables.functionRef x.val).toArray⟩)
      (table_functions it out table offset count rows) := by
  have small : ∀ n ∈ xs.map (·.val), n < 2 ^ 32 := by
    intro n m
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp m
    scalar_tac
  have := segment_code (.active table.val (bytes offset.val)) (xs.map (·.val)) small
  rw [List.map_map] at this
  refine this ▸ ?_
  have rest (w : Buffer) := indices_put it rows xs run count size w
  unfold table_functions
  by_cases zero : table = 0#u32
  · subst zero
    simpa [WasmLink.Tables.Placement.flags,WasmLink.Tables.placement,WasmLink.Tables.elementType,Codec.form,Codec.const,
      WasmLink.Tables.expr,WasmLink.Tables.functionSection,Codec.block,uint_same] using
      (WasmBytes.uint_put out 0#u32).bind fun w => (Puts.extend w offset).bind rest
  · have other : table.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    have flags : WasmLink.Tables.Placement.flags (.active table.val (bytes offset.val)) = 2 := by
      unfold WasmLink.Tables.Placement.flags
      split <;> simp_all
    rw [flags]
    have zero_byte : (WasmLink.Tables.elementType 2).put WasmLink.Tables.functionType = CoreLink.single (raw 0#u8) := rfl
    rw [zero_byte]
    simpa [zero,WasmLink.Tables.placement,Codec.form,Codec.pair,WasmLink.Tables.expr,WasmLink.Tables.functionSection,Codec.block,
      uint_same,ByteArray.append_assoc] using (WasmBytes.uint_put out 2#u32).bind fun w => (WasmBytes.uint_put w table).bind fun w =>
        (Puts.extend w offset).bind fun w => (Puts.push w 0#u8).bind rest

/-- The numbers of a range, in order. -/
theorem range_yields (lo hi : Std.U32) (n : Nat) (size : hi.val - lo.val = n) :
    ∃ xs, (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32).Yields ⟨lo,hi⟩ xs ∧ xs.map (·.val) = List.range' lo.val n := by
  induction n generalizing lo with
  | zero =>
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_U32_none_spec ⟨lo,hi⟩ (by dsimp; omega))
    exact ⟨[],.nil run,rfl⟩
  | succ n ih =>
    obtain ⟨⟨_,j,last⟩,step,rfl,val,rfl⟩ :=
      Straight.result (core.iter.range.IteratorRange.next_U32_some_spec ⟨lo,hi⟩ (by dsimp; omega))
    change j.val = lo.val + 1 at val
    obtain ⟨ys,run,values⟩ := ih j (by omega)
    exact ⟨lo :: ys,.cons step run,by simp [List.range',values,val]⟩

/-- The segment has a reference to each of the first functions. -/
theorem declared_functions_put (count : Std.U32) (out : Buffer) :
    Puts out (WasmLink.Tables.elementEntry.put ⟨.declared,WasmLink.Tables.functionType,
        ((List.range count.val).map WasmLink.Tables.functionRef).toArray⟩) (declared_functions out count) := by
  obtain ⟨xs,run,values⟩ := range_yields 0#u32 count count.val rfl
  have values : xs.map (·.val) = List.range count.val := by rw [values,List.range_eq_range']; rfl
  have small : ∀ n ∈ xs.map (·.val), n < 2 ^ 32 := by
    intro n m
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp m
    scalar_tac
  have length : count.val = xs.length := by simpa using (congrArg List.length values).symm
  have := segment_code .declared (xs.map (·.val)) small
  rw [values] at this
  rw [this,← values]
  exact (WasmBytes.uint_put out 3#u32).bind fun w => (Puts.push w 0#u8).bind fun w => indices_put _ _ xs run count length w

/-! ### Parts of `dylink.0` -/

/-- Contents that are collected first, then written as one part. -/
private theorem part_put (id : Std.U8) (s : ByteArray) (small : s.size < 2 ^ 32) (r : Result Buffer)
    (puts : Puts (alloc.vec.Vec.new Std.U8) s r) (out : Buffer) :
    Puts out (WasmLink.Tables.frames.put #[(raw id,s)])
      (Std.bind r fun p => bald_wasm_index_sections.bald_wasm_binary.binary.section out id (alloc.vec.Vec.deref p)) := by
  have cap := WasmTypeMerge.room32
  obtain ⟨p,run,wrote⟩ := puts (by change 0 + _ ≤ _; omega)
  have wrote : bytes p.val = s := wrote.trans ByteArray.empty_append
  subst wrote
  rw [run,bind_ok,section_same]
  have := WasmBytes.section_put out id (alloc.vec.Vec.deref p) (by rw [WasmTypeMerge.deref_val]; simpa using small)
  rwa [WasmTypeMerge.deref_val] at this

theorem dylink_sizes_put (out : Buffer) (memory alignment table : Std.U32) :
    Puts out (WasmLink.Tables.frames.put #[(1,WasmLink.Tables.sizes.block.put (memory.val,alignment.val,table.val,0))])
      (dylink.sizes out memory alignment table) := by
  have := (WasmBytes.uint_put (alloc.vec.Vec.new Std.U8) memory).bind fun w => (WasmBytes.uint_put w alignment).bind fun w =>
    (WasmBytes.uint_put w table).bind fun w => WasmBytes.uint_put w 0#u32
  have short (n : Std.U32) : (Codec.u32.put n.val).size ≤ 5 := by
    have := WasmTypeGroups.count_size n.val (by have := n.hBounds; scalar_tac)
    omega
  rw [← raws.2.1]
  refine (part_put 1#u8 (Codec.u32.put memory.val ++ (Codec.u32.put alignment.val ++ (Codec.u32.put table.val ++ Codec.u32.put 0)))
    ?_ _ this out).as ?_
  · simp only [ByteArray.size_append]
    have a := short memory; have b := short alignment; have c := short table; have d : (Codec.u32.put 0).size ≤ 5 := short 0#u32
    omega
  · simp only [dylink.sizes,uint_same,assoc]

theorem dylink_names_put {I : Type} (it : Iterator I Str) (rows : I) (xs : List Str) (run : it.Yields rows xs)
    (short : ∀ x ∈ xs, x.val.length < 2 ^ 32) (id : Std.U8) (count : Std.U32) (size : count.val = xs.length)
    (small : (WasmLink.Tables.nameList.put (xs.map WasmBytes.named).toArray).size < 2 ^ 32) (out : Buffer) :
    Puts out (WasmLink.Tables.frames.put #[(raw id,WasmLink.Tables.nameList.put (xs.map WasmBytes.named).toArray)])
      (dylink.names it out id count rows) := by
  refine (part_put id _ small _ (counted_put Codec.name WasmBytes.named xs count size _ (dylink.names_loop it rows) fun w => ?_)
    out).as (by simp only [dylink.names,assoc])
  exact rows_put it (dylink.names_loop.body it) (fun x w => bald_wasm_index_sections.bald_wasm_binary.binary.name w x) _
    (fun i j w e => by simp [dylink.names_loop.body,e]) (fun i j x w e => by simp [dylink.names_loop.body,e]) xs
    (fun x m w => WasmBytes.name_put w x (short x m)) rows run w

theorem dylink_exports_put {I : Type} (it : Iterator I (Str × Std.U32)) (rows : I) (xs : List (Str × Std.U32))
    (run : it.Yields rows xs) (short : ∀ x ∈ xs, x.1.val.length < 2 ^ 32) (count : Std.U32) (size : count.val = xs.length)
    (small : (WasmLink.Tables.exportFlags.put (xs.map fun x => (WasmBytes.named x.1,x.2.val)).toArray).size < 2 ^ 32) (out : Buffer) :
    Puts out (WasmLink.Tables.frames.put
        #[(3,WasmLink.Tables.exportFlags.put (xs.map fun x => (WasmBytes.named x.1,x.2.val)).toArray)])
      (dylink.exports it out count rows) := by
  rw [← raws.2.2.2.1]
  refine (part_put 3#u8 _ small _ (counted_put (Codec.name.pair .u32) (fun x : Str × Std.U32 => (WasmBytes.named x.1,x.2.val)) xs
    count size _ (dylink.exports_loop it rows) fun w => ?_) out).as (by simp only [dylink.exports,assoc])
  exact rows_put it (dylink.exports_loop.body it) (fun x w =>
      Std.bind (bald_wasm_index_sections.bald_wasm_binary.binary.name w x.1) fun w =>
        bald_wasm_index_sections.bald_wasm_binary.binary.uint w x.2) _
    (fun i j w e => by simp [dylink.exports_loop.body,e]) (fun i j ⟨_,_⟩ w e => by simp [dylink.exports_loop.body,e]) xs
    (fun x m w => (WasmBytes.name_put w x.1 (short x m)).bind fun w => WasmBytes.uint_put w x.2) rows run w

theorem dylink_imports_put {I : Type} (it : Iterator I (Str × Str × Std.U32)) (rows : I) (xs : List (Str × Str × Std.U32))
    (run : it.Yields rows xs) (short : ∀ x ∈ xs, x.1.val.length < 2 ^ 32 ∧ x.2.1.val.length < 2 ^ 32) (count : Std.U32)
    (size : count.val = xs.length)
    (small : (WasmLink.Tables.importFlags.put
      (xs.map fun x => (WasmBytes.named x.1,WasmBytes.named x.2.1,x.2.2.val)).toArray).size < 2 ^ 32) (out : Buffer) :
    Puts out (WasmLink.Tables.frames.put
        #[(4,WasmLink.Tables.importFlags.put (xs.map fun x => (WasmBytes.named x.1,WasmBytes.named x.2.1,x.2.2.val)).toArray)])
      (dylink.imports it out count rows) := by
  rw [← raws.2.2.2.2]
  refine (part_put 4#u8 _ small _ (counted_put (Codec.name.pair (Codec.name.pair .u32))
    (fun x : Str × Str × Std.U32 => (WasmBytes.named x.1,WasmBytes.named x.2.1,x.2.2.val)) xs
    count size _ (dylink.imports_loop it rows) fun w => ?_) out).as (by simp only [dylink.imports,assoc])
  exact rows_put it (dylink.imports_loop.body it) (fun x w =>
      Std.bind (bald_wasm_index_sections.bald_wasm_binary.binary.name w x.1) fun w =>
        Std.bind (bald_wasm_index_sections.bald_wasm_binary.binary.name w x.2.1) fun w =>
          bald_wasm_index_sections.bald_wasm_binary.binary.uint w x.2.2) _
    (fun i j w e => by simp [dylink.imports_loop.body,e]) (fun i j ⟨_,_,_⟩ w e => by simp [dylink.imports_loop.body,e]) xs
    (fun x m w => (WasmBytes.name_put w x.1 (short x m).1).bind fun w => (WasmBytes.name_put w x.2.1 (short x m).2).bind fun w =>
      WasmBytes.uint_put w x.2.2) rows run w

#print axioms import_put
#print axioms types_put
#print axioms imports_put
#print axioms indices_put
#print axioms tables_put
#print axioms memory_put
#print axioms tags_put
#print axioms initializer_put
#print axioms global_value_put
#print axioms global_put
#print axioms globals_put
#print axioms exports_put
#print axioms table_functions_put
#print axioms declared_functions_put
#print axioms dylink_sizes_put
#print axioms dylink_names_put
#print axioms dylink_exports_put
#print axioms dylink_imports_put

end WasmSections
