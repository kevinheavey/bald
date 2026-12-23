import SnapshotCursor
import IteratorStream

/-! Rows of ordered PE contributions, such as TLS data and CRT initializers, that an incremental link saves. What the writer stores is what
the reader accepts, and the reader accepts nothing else. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_incr_ordered_state
open SnapshotCursor
namespace OrderedRows
set_option linter.unusedSimpArgs false

abbrev Entry := Row OrderedDefinitions
abbrev Definition := Std.U128 × Std.U32

/-- A length as a 64-bit word. -/
def lengthBytes (n : Nat) : List Std.U8 := le64 ⟨BitVec.ofNat 64 n⟩

/-- Bytes after their number. -/
def blob (l : List Std.U8) : List Std.U8 := lengthBytes l.length ++ l

def definitionBytes (d : Definition) : List Std.U8 := le128 d.1 ++ le32 d.2

/-- The bytes of a row. -/
def rowBytes (r : Entry) : List Std.U8 :=
  le32 r.owner ++ (le32 r.ordinal ++ (le32 r.output ++ (le32 r.alignment ++ (le64 r.offset ++ (le64 r.len ++ (blob r.key.val ++ (blob r.name.val ++
    (lengthBytes r.definitions.val.length ++ r.definitions.val.flatMap definitionBytes))))))))

/-- The kind of an ordered section: TLS data, or anything else with a `$` in its name. -/
def kind (text : List Std.U8) : Option OrderedGroup :=
  if text = [46#u8,116#u8,108#u8,115#u8] ∨ [46#u8,116#u8,108#u8,115#u8,36#u8] <+: text then some .Tls
  else if 36#u8 ∈ text then some .Callbacks else none

/-- What a row must be: owned, in a possible output section, aligned to at most 8 KiB, inside the address space, with a key, of the kind asked
for, and with its definitions in the order of their names, none twice. -/
def Valid (id : OrderedGroup) (r : Entry) : Prop :=
  r.owner.val ≠ 2^32 - 1 ∧ r.output.val < 2^31 ∧ r.alignment.val.isPowerOfTwo ∧ r.alignment.val ≤ 8192 ∧ r.offset.val + r.len.val < 2^64 ∧
    r.key.val ≠ [] ∧ kind r.name.val = some id ∧ r.definitions.val.Pairwise fun a b => a.1.val < b.1.val

theorem lengthBytes_length (n : Nat) : (lengthBytes n).length = 8 := le64_length _
theorem definitionBytes_length (d : Definition) : (definitionBytes d).length = 20 := by simp [definitionBytes,le128_length,le32_length]

theorem lengthBytes_value {n : Nat} (h : n ≤ Std.Usize.max) : Stub.unsigned (lengthBytes n) = n := by
  unfold lengthBytes le64
  rw [LeFields.value64]
  have : n < 2^64 := by
    have b : (Std.Usize.ofNatCore n (by scalar_tac)).val < 2 ^ System.Platform.numBits := (Std.Usize.ofNatCore n (by scalar_tac)).bv.isLt
    rw [Usize.ofNatCore_val_eq] at b
    rcases System.Platform.numBits_eq with e | e <;> rw [e] at b <;> omega
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt this]

private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- Appending bytes. -/
private theorem append_run (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (l : List Std.U8) (is : s.val = l) (room : v.val.length + l.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ l := by
  subst is
  obtain ⟨w,run,are⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)
  exact ⟨w,run,are⟩

private theorem length_run (v : alloc.vec.Vec Std.U8) (n : Std.Usize) (room : v.val.length + 8 ≤ Std.Usize.max) :
    ∃ w, bald_cache_codec.write_usize v n = ok w ∧ w.val = v.val ++ lengthBytes n.val := by
  have same : (UScalar.cast .U64 n : Std.U64) = ⟨BitVec.ofNat 64 n.val⟩ := UScalar.eq_of_val_eq (by
    change (n.bv.setWidth 64).toNat = (BitVec.ofNat 64 n.val).toNat
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]; rfl)
  obtain ⟨w,run,are⟩ := append_run v (Array.to_slice (core.num.U64.to_le_bytes (UScalar.cast .U64 n))) (lengthBytes n.val) (by rw [same]; simp [lengthBytes,le64,Array.to_slice]) (by rw [lengthBytes_length]; exact room)
  exact ⟨w,by simp only [bald_cache_codec.write_usize,bald_cache_codec.write_u64,lift,bind_ok,bind_tc_ok,run],are⟩

private theorem blob_write (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + (blob s.val).length ≤ Std.Usize.max) :
    ∃ w, bald_cache_codec.write_blob v s = ok w ∧ w.val = v.val ++ blob s.val := by
  simp only [blob,List.length_append,lengthBytes_length] at room
  obtain ⟨a,ra,av⟩ := length_run v (Slice.len s) (by omega)
  obtain ⟨b,rb,bv⟩ := append_run a s s.val rfl (by rw [av]; simp only [List.length_append,lengthBytes_length]; omega)
  exact ⟨b,by simp only [bald_cache_codec.write_blob,ra,rb,bind_ok,bind_tc_ok],by rw [bv,av,List.append_assoc]; rfl⟩

private theorem words_run (l : List Std.U32) : ∀ v : alloc.vec.Vec Std.U8, v.val.length + 4 * l.length ≤ Std.Usize.max →
    ∃ w, encode_row_loop0 ⟨l⟩ v = ok w ∧ w.val = v.val ++ l.flatMap le32 := by
  induction l with
  | nil =>
    intro v _
    refine ⟨v,?_,by simp⟩
    unfold encode_row_loop0
    rw [loop.eq_def]
    simp only [encode_row_loop0.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry]
  | cons x l ih =>
    intro v room
    rw [List.length_cons] at room
    obtain ⟨a,ra,av⟩ := append_run v (Array.to_slice (core.num.U32.to_le_bytes x)) (le32 x) (by simp [le32,Array.to_slice]) (by rw [le32_length]; omega)
    obtain ⟨w,rw_,wv⟩ := ih a (by rw [av]; simp only [List.length_append,le32_length]; omega)
    refine ⟨w,?_,by rw [wv,av]; simp⟩
    have step : encode_row_loop0.body ⟨x::l⟩ v = ok (cont (⟨l⟩,a)) := by
      simp only [encode_row_loop0.body,core.array.iter.IntoIter.next,lift,ra,bind_ok,bind_tc_ok,uncurry]
    unfold encode_row_loop0 at rw_ ⊢
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact rw_

private theorem definitions_write (s : Slice Definition) (n : Nat) : ∀ (i : Nat) (v : alloc.vec.Vec Std.U8), s.val.length - i = n → v.val.length + 20 * n ≤ Std.Usize.max →
    ∃ w, encode_row_loop1 ⟨s,i⟩ v = ok w ∧ w.val = v.val ++ (s.val.drop i).flatMap definitionBytes := by
  induction n with
  | zero =>
    intro i v left _
    refine ⟨v,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    unfold encode_row_loop1
    rw [loop.eq_def]
    simp [encode_row_loop1.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < s.val.length by omega]
  | succ n ih =>
    intro i v left room
    have lt : i < s.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      rfl
    obtain ⟨a,ra,av⟩ := append_run v (Array.to_slice (core.num.U128.to_le_bytes s.val[i].1)) (le128 s.val[i].1) (by simp [le128,Array.to_slice]) (by rw [le128_length]; omega)
    obtain ⟨b,rb,bv⟩ := append_run a (Array.to_slice (core.num.U32.to_le_bytes s.val[i].2)) (le32 s.val[i].2) (by simp [le32,Array.to_slice])
      (by rw [av]; simp only [List.length_append,le128_length,le32_length]; omega)
    obtain ⟨w,rw_,wv⟩ := ih (i+1) b (by omega) (by rw [bv,av]; simp only [List.length_append,le128_length,le32_length]; omega)
    refine ⟨w,?_,by rw [wv,bv,av,List.drop_eq_getElem_cons lt,List.flatMap_cons]; simp only [definitionBytes,List.append_assoc]⟩
    have step : encode_row_loop1.body ⟨s,i⟩ v = ok (cont (⟨s,i+1⟩,b)) := by
      simp only [encode_row_loop1.body,next,lift,ra,rb,bind_ok,bind_tc_ok,uncurry]
    unfold encode_row_loop1 at rw_ ⊢
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact rw_

theorem flat_length (l : List Definition) : (l.flatMap definitionBytes).length = 20 * l.length := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.flatMap_cons,List.length_append,ih,definitionBytes_length,List.length_cons]; omega

/-- The writer appends exactly the row's bytes. -/
theorem encode_exact (row : Entry) (v : alloc.vec.Vec Std.U8) (room : v.val.length + (rowBytes row).length ≤ Std.Usize.max) :
    ∃ w, encode_row row v = ok w ∧ w.val = v.val ++ rowBytes row := by
  simp only [rowBytes,List.length_append,le32_length,le64_length,lengthBytes_length,flat_length] at room
  obtain ⟨a,ra,av⟩ := words_run [row.owner,row.ordinal,row.output,row.alignment] v (by simp only [List.length_cons,List.length_nil]; omega)
  have la : a.val.length = v.val.length + 16 := by rw [av]; simp [le32_length]
  obtain ⟨b,rb,bv⟩ := append_run a (Array.to_slice (core.num.U64.to_le_bytes row.offset)) (le64 row.offset) (by simp [le64,Array.to_slice]) (by rw [le64_length]; omega)
  have lb : b.val.length = a.val.length + 8 := by rw [bv,List.length_append,le64_length]
  obtain ⟨c,rc,cv⟩ := append_run b (Array.to_slice (core.num.U64.to_le_bytes row.len)) (le64 row.len) (by simp [le64,Array.to_slice]) (by rw [le64_length]; omega)
  have lc : c.val.length = b.val.length + 8 := by rw [cv,List.length_append,le64_length]
  obtain ⟨d,rd,dv⟩ := blob_write c (alloc.vec.Vec.deref row.key) (by rw [deref_val]; omega)
  rw [deref_val] at dv
  have ld : d.val.length = c.val.length + (blob row.key.val).length := by rw [dv,List.length_append]
  obtain ⟨e,re,ev⟩ := blob_write d (alloc.vec.Vec.deref row.name) (by rw [deref_val]; omega)
  rw [deref_val] at ev
  have le : e.val.length = d.val.length + (blob row.name.val).length := by rw [ev,List.length_append]
  obtain ⟨f,rf,fv⟩ := length_run e (Slice.len (alloc.vec.Vec.deref row.definitions)) (by omega)
  have count : (Slice.len (alloc.vec.Vec.deref row.definitions)).val = row.definitions.val.length := by change (alloc.vec.Vec.deref row.definitions).val.length = _; rw [deref_val]
  rw [count] at fv
  have lf : f.val.length = e.val.length + 8 := by rw [fv,List.length_append,lengthBytes_length]
  obtain ⟨g,rg,gv⟩ := definitions_write (alloc.vec.Vec.deref row.definitions) _ 0 f rfl (by rw [deref_val]; omega)
  rw [deref_val,List.drop_zero] at gv
  refine ⟨g,?_,by rw [gv,fv,ev,dv,cv,bv,av]; simp [rowBytes]⟩
  have ra : encode_row_loop0 ⟨(Array.make 4#usize [row.owner,row.ordinal,row.output,row.alignment]).val⟩ v = ok a := ra
  simp only [encode_row,core.array.iter.IntoIter.into_iter,OrderedDefinitions.Insts.CoreOpsDerefDerefSlicePairU128U32.deref,core.slice.Slice.iter,lift,bind_ok,bind_tc_ok,ra,rb,rc,rd,re,rf,rg]

private theorem bytes_equal (l m : List Std.U8) : (l.map UScalar.val == m.map UScalar.val) = decide (l = m) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

private theorem prefix_run (s p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p = ok (decide (p.val <+: s.val)) := by
  unfold core.slice.Slice.starts_with
  by_cases short : p.length ≤ s.length
  · rw [ite_eq_left short,core.slice.cmp.PartialEqSlice.eq_u8,bytes_equal]
    congr 1
    refine decide_eq_decide.mpr ?_
    rw [List.prefix_iff_eq_take]; simp [Slice.length]
  · rw [ite_eq_right short,decide_eq_false (fun h => short h.length_le)]

private theorem array_equal {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  have all : ∀ xs ys : List Std.U8, xs.length = ys.length → List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
    intro xs
    induction xs with
    | nil => intro ys h; simp at h; subst ys; rfl
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        simp at h
        simp [ih ys h]
        split <;> simp_all; rfl
  unfold core.array.equality.SliceArray.eq
  split
  · exact all _ _ (by assumption)
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

private theorem has_run (l : List Std.U8) (x : Std.U8) : List.anyM (core.cmp.PartialEqU8.eq x) l = ok (decide (x ∈ l)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp [List.anyM,ih]
    split <;> simp_all
    rfl

theorem group_run (s : Slice Std.U8) : group s = ok (kind s.val) := by
  have tls : bald_coff_types.section_family.is_tls s = ok (decide (s.val = [46#u8,116#u8,108#u8,115#u8] ∨ [46#u8,116#u8,108#u8,115#u8,36#u8] <+: s.val)) := by
    unfold bald_coff_types.section_family.is_tls
    simp only [array_equal,bind_ok,bind_tc_ok,lift,prefix_run]
    by_cases h : s.val = [46#u8,116#u8,108#u8,115#u8]
    · simp [h,Array.make]
    · simp [h,Array.make,Array.to_slice]
  have crt : bald_coff_types.section_family.is_crt_table s = ok (decide ([46#u8,67#u8,82#u8,84#u8,36#u8,88#u8] <+: s.val)) := by
    unfold bald_coff_types.section_family.is_crt_table
    simp only [bind_ok,bind_tc_ok,lift,prefix_run]
    simp [Array.make,Array.to_slice]
  have dollar : [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8] <+: s.val → 36#u8 ∈ s.val := fun h => h.subset (by simp)
  have dollars : List.anyM (liftFun2 core.cmp.impls.PartialEqU8.eq 36#u8) s.val = ok (decide (36#u8 ∈ s.val)) := has_run s.val 36#u8
  unfold group kind
  simp only [tls,crt,core.slice.Slice.contains,dollars,bind_ok,bind_tc_ok,decide_eq_true_eq,TLS,CALLBACKS]
  split_ifs <;> simp_all

/-- The neighbours in a list. -/
private def pairs : List Definition → List (List Definition)
  | a :: b :: rest => [a,b] :: pairs (b :: rest)
  | _ => []

private theorem windows_read (l : List Definition) : ∀ (s : Slice Definition) (pos : 0 < (2#usize : Std.Usize).val), s.val = l →
    ∃ ws, IteratorStream.Reads (core.iter.traits.iterator.IteratorWindows Definition).next ⟨s,2#usize,pos⟩ ws ∧ ws.map (·.val) = pairs l := by
  have two : (2#usize : Std.Usize).val = 2 := rfl
  induction l with
  | nil => intro s pos is; exact ⟨[],.nil (by simp only [core.slice.iter.IteratorWindows.next,is]; rfl),rfl⟩
  | cons a l ih =>
    intro s pos is
    cases l with
    | nil => exact ⟨[],.nil (by simp only [core.slice.iter.IteratorWindows.next,is]; rfl),rfl⟩
    | cons b l =>
      obtain ⟨ws,yields,maps⟩ := ih (.from (s.val.drop 1) (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property)) pos (by simp [is])
      refine ⟨_ :: ws,.cons (by
        change core.slice.iter.IteratorWindows.next _ = _
        unfold core.slice.iter.IteratorWindows.next
        exact ite_eq_left (by simp only [is,two,List.length_cons]; omega)) yields,?_⟩
      simp [maps,pairs,is,two]

private def ordered (w : List Definition) : Bool := match w with
  | [a,b] => decide (a.1.val < b.1.val)
  | _ => true

private theorem ordered_pairs (l : List Definition) : (∀ w ∈ pairs l, ordered w = true) ↔ l.Pairwise fun a b => a.1.val < b.1.val := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pairs]
    | cons b l =>
      rw [pairs,List.forall_mem_cons,ih,List.pairwise_cons (a := a)]
      simp only [ordered,decide_eq_true_eq]
      constructor
      · rintro ⟨h,rest⟩
        refine ⟨fun c m => ?_,rest⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact h
        · exact h.trans ((List.pairwise_cons.mp rest).1 c m)
      · rintro ⟨h,rest⟩
        exact ⟨h b (List.mem_cons_self ..),rest⟩

/-- Neighbours in order are all in order. -/
theorem checked_run (d : alloc.vec.Vec Definition) :
    OrderedDefinitions.checked d = ok (if d.val.Pairwise fun a b => a.1.val < b.1.val then some d else none) := by
  have pos : 0 < (2#usize : Std.Usize).val := by decide
  obtain ⟨ws,reads,maps⟩ := windows_read d.val (alloc.vec.Vec.deref d) pos (deref_val d)
  have two : ∀ (l : List Definition), ∀ w ∈ pairs l, ∃ a b, w = [a,b] := by
    intro l
    induction l with
    | nil => simp [pairs]
    | cons a l ih =>
      cases l with
      | nil => simp [pairs]
      | cons b l =>
        intro w m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨a,b,rfl⟩
        · exact ih w m
  let test := OrderedDefinitions.checked.closure.Insts.CoreOpsFunctionFnMutTupleShared0SlicePairU128U32Bool
  obtain ⟨j,find⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorWindows Definition) test.negate () (fun w => !ordered w.val) reads (by
    intro w m
    obtain ⟨a,b,is⟩ := two d.val w.val (maps ▸ List.mem_map_of_mem m)
    have zero : Slice.index_usize w 0#usize = ok a := by simp [Slice.index_usize,is]
    have one : Slice.index_usize w 1#usize = ok b := by simp [Slice.index_usize,is]
    simp only [test,core.ops.function.FnMut.negate,OrderedDefinitions.checked.closure.Insts.CoreOpsFunctionFnMutTupleShared0SlicePairU128U32Bool.call_mut,
      zero,one,bind_ok,bind_tc_ok,uncurry,is,ordered]
    rfl)
  have all : core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorWindows Definition) test ⟨alloc.vec.Vec.deref d,2#usize,pos⟩ () =
      ok (decide (d.val.Pairwise fun a b => a.1.val < b.1.val),j) := by
    simp only [core.iter.traits.iterator.Iterator.all.default,find,bind_ok,bind_tc_ok,uncurry]
    congr 2
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,← ordered_pairs,← maps]
    simp [List.find?_eq_none]
  have cut : core.slice.Slice.windows (alloc.vec.Vec.deref d) 2#usize = ok ⟨alloc.vec.Vec.deref d,2#usize,pos⟩ := rfl
  simp only [test] at all
  unfold OrderedDefinitions.checked
  simp only [cut,all,bind_ok,bind_tc_ok,uncurry,core.bool.Bool.then_some,decide_eq_true_eq]

#print axioms encode_exact
#print axioms checked_run

end OrderedRows
