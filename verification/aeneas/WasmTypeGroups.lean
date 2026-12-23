import WasmBytes
import WasmTypeKeys
import WasmTypes
import WasmValues

/-! A function type, written with new indices for the types it refers to. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result bald_wasm_types LinkBytes WasmTypeKeys
open WasmValues (value Packed)
open CoreLink (Codec putAll)
open Aeneas.Std.core.iter.traits.iterator (Iterator.Yields.ofSlice)
namespace WasmTypeGroups

private theorem concrete_same : @bald_wasm_types.bald_wasm_value_types.concrete = @_root_.bald_wasm_value_types.concrete := rfl

private theorem write_value_same : @bald_wasm_types.bald_wasm_value_types.write_value = @_root_.bald_wasm_value_types.write_value := rfl

private theorem signed_same : @bald_wasm_types.bald_binary_write.write_sleb128 = @_root_.bald_binary_write.write_sleb128 := rfl

theorem uint_same : @bald_wasm_types.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl

theorem blob_same : @bald_wasm_types.bald_wasm_binary.binary.blob = @_root_.bald_wasm_binary.binary.blob := rfl

/-- `R`, asked for the numbers `is` in turn, answers with `js`. -/
def Names {T : Type} (R : bald_wasm_rec_types.Remap T) : T → List Nat → List Nat → T → Prop
  | t, [], [], t' => t = t'
  | t, i :: is, j :: js, t' => ∃ (m : T) (y : Std.U32), y.val = j ∧
      (∀ x : Std.U32, x.val = i → R.remap t x = ok (.Ok y,m)) ∧ Names R m is js t'
  | _, _, _, _ => False

theorem Names.length {T : Type} {R : bald_wasm_rec_types.Remap T} {t t' : T} {is js : List Nat}
    (h : Names R t is js t') : js.length = is.length := by
  induction is generalizing t js with
  | nil => cases js <;> [rfl; cases h]
  | cons i is ih =>
    cases js with
    | nil => cases h
    | cons j js => obtain ⟨_,_,_,_,h⟩ := h; simp [ih h]

theorem Names.split {T : Type} {R : bald_wasm_rec_types.Remap T} {t t' : T} {a b js : List Nat}
    (h : Names R t (a ++ b) js t') : ∃ m, Names R t a (js.take a.length) m ∧ Names R m b (js.drop a.length) t' := by
  induction a generalizing t js with
  | nil => exact ⟨t,rfl,h⟩
  | cons i a ih =>
    cases js with
    | nil => cases h
    | cons j js =>
      obtain ⟨m,y,v,step,h⟩ := h
      obtain ⟨n,first,rest⟩ := ih h
      exact ⟨n,⟨m,y,v,step,first⟩,rest⟩

/-- If there is room, the writer succeeds, appends `s` and leaves `t`. -/
def Wrote {T : Type} (out : Buffer) (s : ByteArray) (t : T)
    (r : Result ((core.result.Result Unit anyhow.Error) × Buffer × T)) : Prop :=
  out.val.length + s.size ≤ Std.Usize.max → ∃ w, r = ok (.Ok (),w,t) ∧ bytes w.val = bytes out.val ++ s

private theorem abstract (v : Std.U32) (h : WasmValues.refers v = none) (js : List Nat) :
    refs [value v] = [] ∧ fill [value v] js = [value v] := by
  unfold WasmValues.refers at h
  split at h
  · next n k e =>
    have : k < 0 := by by_contra c; rw [ite_eq_right c] at h; cases h
    rw [e]
    simp [refs,fill,this]
  · next k =>
    cases e : value v with
    | ref n h => exact absurd e (k n h)
    | _ => exact ⟨rfl,rfl⟩

private theorem concrete (v : Std.U32) (packed : Packed v) (i : Nat) (h : WasmValues.refers v = some i) :
    ∃ n, value v = .ref n i ∧ ∀ j : Nat, WasmLink.Tables.valType.put (.ref n j) =
      CoreLink.single (.ofNat (v.val % 256)) ++ CoreLink.putSigned j := by
  unfold WasmValues.refers at h
  split at h
  · next n k e =>
    split at h
    · cases h
    next pos =>
    cases h
    refine ⟨n,by rw [e]; congr 1; omega,fun j => ?_⟩
    unfold value at e
    have tag : WasmLink.Tables.ValType.tag (.ref true j) = 0x63 := by
      simp only [WasmLink.Tables.ValType.tag]
      rw [ite_eq_right (by omega)]
    split at e <;> try (first | cases e | skip)
    · next op => rw [op]; simp only [WasmLink.Tables.valType,CoreLink.Codec.choice,CoreLink.Codec.byte,tag]; rfl
    · next op => rw [op]; rfl
    · unfold Packed at packed; omega
  · cases h

theorem putAll_append {α : Type} (put : α → ByteArray) (a b : List α) : putAll put (a ++ b) = putAll put a ++ putAll put b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,ByteArray.append_assoc]

theorem value_put {T : Type} (R : bald_wasm_rec_types.Remap T) (out : Buffer) (v : Std.U32) (packed : Packed v)
    (t t' : T) (js : List Nat) (names : Names R t (refs [value v]) js t') :
    Wrote out (putAll WasmLink.Tables.valType.put (fill [value v] js)) t' (bald_wasm_rec_types.value R out v t) := by
  obtain ⟨o,run,own⟩ := WasmValues.concrete_refers v packed
  intro room
  unfold bald_wasm_rec_types.value
  rw [concrete_same,run,bind_ok]
  cases o with
  | none =>
    obtain ⟨no,same⟩ := abstract v own.symm js
    rw [no] at names
    cases js <;> [skip; cases names]
    cases names
    simp only [same,CoreLink.putAll_cons,CoreLink.putAll_nil,ByteArray.append_empty] at room ⊢
    obtain ⟨w,put,wrote⟩ := WasmValues.write_value_put out v packed room
    exact ⟨w,by simp only [write_value_same,put,bind_ok],wrote⟩
  | some i =>
    obtain ⟨n,is,code⟩ := concrete v packed i.val own.symm
    have pos : ¬(i.val : Int) < 0 := by omega
    simp only [is,refs,pos,ite_false,Int.toNat_natCast] at names
    match js, names with
    | [j], ⟨m,y,yj,step,done⟩ =>
      cases done
      simp only [is,fill,pos,ite_false,CoreLink.putAll_cons,CoreLink.putAll_nil,ByteArray.append_empty,code] at room ⊢
      have first := Puts.push out (UScalar.cast .U8 v)
      rw [raw_ofNat _ _ (WasmValues.low v)] at first
      have more (w : Buffer) := LebPut.write_sleb128_put w (core.convert.num.FromI64U32.from y)
      have wide : (core.convert.num.FromI64U32.from y).val = (j : Int) := by
        rw [← yj]; simp [core.convert.num.FromI64U32.from]
      rw [wide] at more
      rw [ByteArray.size_append] at room
      obtain ⟨w,a,b⟩ := first (by omega)
      obtain ⟨z,c,d⟩ := more w (by have := grown b; omega)
      refine ⟨z,?_,by rw [d,b,ByteArray.append_assoc]⟩
      simp only [lift,bind_ok,a,step i rfl,core.result.Result.Insts.CoreOpsTry.branch,signed_same,c,uncurry]

private theorem loop_put {T : Type} (R : bald_wasm_rec_types.Remap T) (vs : List Std.U32) (packed : ∀ v ∈ vs, Packed v)
    (iter : core.slice.iter.Iter Std.U32) (run : (core.iter.traits.iterator.IteratorSliceIter Std.U32).Yields iter vs)
    (out : Buffer) (t t' : T) (js : List Nat) (names : Names R t (refs (vs.map value)) js t') :
    Wrote out (putAll WasmLink.Tables.valType.put (fill (vs.map value) js)) t' (bald_wasm_rec_types.values_loop R iter out t) := by
  induction vs generalizing iter out t js with
  | nil =>
    intro _
    cases run with | nil stop =>
    cases js <;> [skip; cases names]
    cases names
    refine ⟨out,?_,by simp [fill]⟩
    unfold bald_wasm_rec_types.values_loop
    rw [loop.eq_def]
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    simp only [bald_wasm_rec_types.values_loop.body,stop,bind_ok,uncurry]
  | cons v vs ih =>
    intro room
    cases run with | cons step rest =>
    rw [List.map_cons,← List.singleton_append,refs_append] at names
    obtain ⟨m,here,after⟩ := names.split
    have size := names.length
    rw [List.length_append] at size
    rw [List.map_cons,← List.singleton_append,fill_append _ _ _ (by omega),putAll_append] at room ⊢
    rw [ByteArray.size_append] at room
    have front : fill [value v] js = fill [value v] (js.take (refs [value v]).length) := by
      have := fill_take [value v] (js.take (refs [value v]).length) (js.drop (refs [value v]).length)
        (by rw [List.length_take]; omega)
      rwa [List.take_append_drop] at this
    rw [front] at room ⊢
    obtain ⟨w,a,b⟩ := value_put R out v (packed v (by simp)) t m _ here (by omega)
    obtain ⟨z,c,d⟩ := ih (fun x h => packed x (by simp [h])) _ rest w m _ after (by have := grown b; omega)
    refine ⟨z,?_,by rw [d,b,ByteArray.append_assoc]⟩
    unfold bald_wasm_rec_types.values_loop at c ⊢
    rw [loop.eq_def]
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    simp only [bald_wasm_rec_types.values_loop.body,step,bind_ok,a,core.result.Result.Insts.CoreOpsTry.branch,uncurry]
    exact c

/-! ### Sizes -/

private theorem signed_size (k : Nat) (n : Int) (h : -(64 * 128 ^ k) ≤ n ∧ n < 64 * 128 ^ k) :
    (CoreLink.putSigned n).size ≤ k + 1 := by
  induction k generalizing n with
  | zero => rw [CoreLink.putSigned,ite_eq_left (by omega)]; simp
  | succ k ih =>
    rw [CoreLink.putSigned]
    split
    · simp
    · have := ih (n / 128) (by rw [Int.pow_succ] at h; omega)
      rw [ByteArray.size_append,CoreLink.size_single]
      omega

private theorem unsigned_size (k n : Nat) (h : n < 128 ^ (k + 1)) : (CoreLink.putUnsigned n).size ≤ k + 1 := by
  induction k generalizing n with
  | zero => rw [CoreLink.putUnsigned,ite_eq_left (by omega)]; simp
  | succ k ih =>
    rw [CoreLink.putUnsigned]
    split
    · simp
    · have := ih (n / 128) (by rw [Nat.pow_succ] at h; omega)
      rw [ByteArray.size_append,CoreLink.size_single]
      omega

theorem count_size (n : Nat) (h : n < 2 ^ 32) : (Codec.u32.put n).size ≤ 5 := unsigned_size 4 n (by omega)

private theorem value_size (v : WasmLink.ValType) (h : WasmLink.Tables.valType.ok v) :
    (WasmLink.Tables.valType.put v).size ≤ 6 := by
  cases v with
  | ref n k =>
    have bound : -2 ^ 32 ≤ k ∧ k < 2 ^ 32 ∨ -23 ≤ k ∧ k ≤ -12 := by
      by_cases s : -23 ≤ k ∧ k ≤ -12
      · exact .inr s
      · left
        cases n
        · simpa [WasmLink.Tables.valType,Codec.choice,Codec.byte,WasmLink.Tables.ValType.tag,Codec.form,WasmLink.Tables.ValType.heap?,
            WasmLink.Tables.heap,Codec.filter,Codec.signed] using (show _ ∧ _ from by
              simpa [WasmLink.Tables.valType,Codec.choice,Codec.byte,WasmLink.Tables.ValType.tag,Codec.form,WasmLink.Tables.ValType.heap?,
                WasmLink.Tables.heap,Codec.filter,Codec.signed] using h).1
        · simp [WasmLink.Tables.valType,Codec.choice,Codec.byte,WasmLink.Tables.ValType.tag,s,Codec.form,WasmLink.Tables.ValType.heap?,
            WasmLink.Tables.heap,Codec.filter,Codec.signed] at h
          omega
    have := signed_size 4 k (by omega)
    cases n
    · change (CoreLink.single _ ++ CoreLink.putSigned k).size ≤ 6
      rw [ByteArray.size_append,CoreLink.size_single]; omega
    · by_cases s : -23 ≤ k ∧ k ≤ -12
      · obtain ⟨lo,hi⟩ := s
        interval_cases k <;> decide
      · simp only [WasmLink.Tables.valType,Codec.choice,Codec.byte,WasmLink.Tables.ValType.tag,ite_eq_right s]
        change (CoreLink.single _ ++ CoreLink.putSigned k).size ≤ 6
        rw [ByteArray.size_append,CoreLink.size_single]; omega
  | _ => decide

private theorem ref_heap (n : Bool) (k : Int) (s : ¬(-23 ≤ k ∧ k ≤ -12)) :
    WasmLink.Tables.valType.ok (.ref n k) = WasmLink.Tables.heap.ok k := by
  cases n
  · rfl
  · simp only [WasmLink.Tables.valType,Codec.choice,Codec.byte,WasmLink.Tables.ValType.tag,ite_eq_right s]
    rfl

private theorem heap_ok (k : Int) : WasmLink.Tables.heap.ok k = true ↔ (-2 ^ 32 ≤ k ∧ k < 2 ^ 32) ∧ (0 ≤ k ∨ -23 ≤ k ∧ k ≤ -12) := by
  simp [WasmLink.Tables.heap,Codec.filter,Codec.signed]

theorem ref_ok (n : Bool) (j : Nat) (h : j < 2 ^ 32) : WasmLink.Tables.valType.ok (.ref n j) := by
  rw [ref_heap n j (by omega),heap_ok]
  exact ⟨⟨by omega,by exact_mod_cast h⟩,.inl (by omega)⟩

theorem value_ok (v : Std.U32) (packed : Packed v) : WasmLink.Tables.valType.ok (value v) := by
  have top := WasmValues.heap_bound v
  unfold Packed at packed
  unfold value
  generalize v.val % 256 = op at packed
  rcases packed with h | h | h | h
  · obtain ⟨lo,hi⟩ := h
    interval_cases op <;> rfl
  · obtain ⟨lo,hi⟩ := h
    interval_cases op <;> rfl
  · rw [h.1]
    obtain ⟨n,e⟩ := Int.eq_ofNat_of_zero_le h.2
    simp only [e]
    exact ref_ok true n (by omega)
  · rw [h.1]
    simp only
    rcases h.2 with pos | ⟨lo,hi⟩
    · obtain ⟨n,e⟩ := Int.eq_ofNat_of_zero_le pos
      rw [e]
      exact ref_ok false n (by omega)
    · generalize WasmValues.heap v = k at lo hi
      interval_cases k <;> rfl

/-- What Bald's reader allows: at most a thousand parameters and results. -/
def Small (t : WasmLink.FuncType) : Prop :=
  t.params.length ≤ 1000 ∧ t.results.length ≤ 1000 ∧ ∀ v ∈ all t, WasmLink.Tables.valType.ok v

private theorem list_size (vs : List WasmLink.ValType) (h : ∀ v ∈ vs, WasmLink.Tables.valType.ok v) :
    (putAll WasmLink.Tables.valType.put vs).size ≤ 6 * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := value_size v (h v (by simp))
    have := ih fun x m => h x (by simp [m])
    simp only [CoreLink.putAll_cons,ByteArray.size_append,List.length_cons]
    omega

theorem put_parts (t : WasmLink.FuncType) : WasmLink.Tables.funcType.put t =
    CoreLink.single 0x60 ++ ((Codec.u32.put t.params.length ++ putAll WasmLink.Tables.valType.put t.params) ++
      (Codec.u32.put t.results.length ++ putAll WasmLink.Tables.valType.put t.results)) := by
  change CoreLink.single 0x60 ++ (_ ++ _) = _
  simp [Codec.map,Codec.list,Codec.vec,Codec.pair,Codec.u32,Codec.unsigned]

theorem put_size (t : WasmLink.FuncType) (h : Small t) : (WasmLink.Tables.funcType.put t).size ≤ 13000 := by
  obtain ⟨p,r,all⟩ := h
  have a := list_size t.params fun v m => all v (by simp [WasmTypeKeys.all,m])
  have b := list_size t.results fun v m => all v (by simp [WasmTypeKeys.all,m])
  have c := count_size t.params.length (by omega)
  have d := count_size t.results.length (by omega)
  simp only [put_parts,ByteArray.size_append,CoreLink.size_single]
  omega

theorem fill_ok (vs : List WasmLink.ValType) (js : List Nat) (h : ∀ v ∈ vs, WasmLink.Tables.valType.ok v)
    (k : ∀ j ∈ js, j < 2 ^ 32) : ∀ v ∈ fill vs js, WasmLink.Tables.valType.ok v := by
  induction vs generalizing js with
  | nil => simp [fill]
  | cons v vs ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    have rest := ih js h.2 k
    unfold fill
    split
    · next e => cases e
    · next n x us js e =>
      cases e
      split
      · simpa only [List.mem_cons,forall_eq_or_imp] using ⟨h.1,rest⟩
      · split
        · simpa only [List.mem_cons,forall_eq_or_imp] using ⟨h.1,rest⟩
        · next j js =>
          simp only [List.mem_cons,forall_eq_or_imp] at k ⊢
          exact ⟨ref_ok _ j k.1,ih js h.2 k.2⟩
    · next e =>
      cases e
      simpa only [List.mem_cons,forall_eq_or_imp] using ⟨h.1,rest⟩

theorem Small.shape {t : WasmLink.FuncType} (h : Small t) (js : List Nat) (k : ∀ j ∈ js, j < 2 ^ 32) : Small (shape t js) := by
  obtain ⟨p,r,ok⟩ := h
  refine ⟨by simpa [WasmTypeKeys.shape,fill_length] using p,by simpa [WasmTypeKeys.shape,fill_length] using r,fun v m => ?_⟩
  simp only [all,WasmTypeKeys.shape,List.mem_append] at m
  rcases m with m | m
  · exact fill_ok _ _ (fun x h => ok x (by simp [all,h])) k v m
  · exact fill_ok _ _ (fun x h => ok x (by simp [all,h])) (fun j h => k j (List.mem_of_mem_drop h)) v m

theorem refs_small (vs : List WasmLink.ValType) (h : ∀ v ∈ vs, WasmLink.Tables.valType.ok v) :
    (refs vs).length ≤ vs.length ∧ ∀ r ∈ refs vs, r < 2 ^ 32 := by
  induction vs with
  | nil => simp [refs]
  | cons v vs ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    obtain ⟨n,small⟩ := ih h.2
    cases v with
    | ref nullable k =>
      simp only [refs]
      split
      · exact ⟨by simp; omega,small⟩
      · next pos =>
        refine ⟨by simpa using n,?_⟩
        simp only [List.mem_cons,forall_eq_or_imp]
        refine ⟨?_,small⟩
        have := h.1
        have s : ¬(-23 ≤ k ∧ k ≤ -12) := by omega
        rw [ref_heap _ _ s,heap_ok] at this
        omega
    | _ => exact ⟨by simp only [refs,List.length_cons]; omega,small⟩

theorem Small.put_ok {t : WasmLink.FuncType} (h : Small t) : WasmLink.Tables.funcType.ok t := by
  obtain ⟨p,r,ok⟩ := h
  change (true && (_ && _)) = true
  simp only [Bool.true_and,Bool.and_eq_true]
  constructor <;> simp only [Codec.list,Codec.map,Codec.vec,Bool.and_eq_true,decide_eq_true_eq,List.size_toArray]
  · exact ⟨by omega,Array.all_eq_true_iff_forall_mem.mpr fun v m => ok v (by simp [all,List.mem_toArray.mp m])⟩
  · exact ⟨by omega,Array.all_eq_true_iff_forall_mem.mpr fun v m => ok v (by simp [all,List.mem_toArray.mp m])⟩

theorem Small.fits {t : WasmLink.FuncType} (h : Small t) : Fits t := by
  have few := refs_small _ h.2.2
  have length : (all t).length ≤ 2000 := by have := h.1; have := h.2.1; simp only [all,List.length_append]; omega
  have outlined : Small (outline t) := h.shape _ fun j m => by have := List.mem_range.mp m; omega
  exact ⟨outlined.put_ok,by have := put_size _ outlined; omega,few.2⟩

/-! ### Function types -/

/-- The reference's type for one of Bald's. -/
def func (f : bald_wasm_rec_types.FuncType) : WasmLink.FuncType :=
  ⟨(f.values.val.take f.params.val).map value,(f.values.val.drop f.params.val).map value⟩

/-- What the reader makes. -/
def Good (f : bald_wasm_rec_types.FuncType) : Prop :=
  f.params.val ≤ 1000 ∧ f.params.val ≤ f.values.val.length ∧ f.values.val.length ≤ f.params.val + 1000 ∧
    ∀ v ∈ f.values.val, Packed v

theorem Good.small {f : bald_wasm_rec_types.FuncType} (h : Good f) : Small (func f) := by
  obtain ⟨p,q,r,ok⟩ := h
  refine ⟨by simp [func]; omega,by simp [func]; omega,fun v m => ?_⟩
  rw [all,func,← List.map_append,List.take_append_drop,List.mem_map] at m
  obtain ⟨x,m,rfl⟩ := m
  exact value_ok x (ok x m)

theorem values_put {T : Type} (R : bald_wasm_rec_types.Remap T) (out : Buffer) (vs : Slice Std.U32)
    (few : vs.val.length ≤ 1000) (packed : ∀ v ∈ vs.val, Packed v) (t t' : T) (js : List Nat)
    (names : Names R t (refs (vs.val.map value)) js t') :
    Wrote out (Codec.u32.put (fill (vs.val.map value) js).length ++ putAll WasmLink.Tables.valType.put (fill (vs.val.map value) js)) t'
      (bald_wasm_rec_types.values R out vs t) := by
  intro room
  rw [ByteArray.size_append] at room
  have cast : (UScalar.cast .U32 (Slice.len vs)).val = (fill (vs.val.map value) js).length := by
    rw [UScalar.cast_val_eq,fill_length,List.length_map]
    exact Nat.mod_eq_of_lt (by change vs.val.length < 2 ^ 32; omega)
  rw [← cast] at room ⊢
  obtain ⟨w,a,b⟩ := WasmBytes.uint_put out (UScalar.cast .U32 (Slice.len vs)) (by omega)
  obtain ⟨z,c,d⟩ := loop_put R vs.val packed ⟨vs,0⟩ (by simpa using Iterator.Yields.ofSlice vs 0) w t t' js names
    (by have := grown b; omega)
  refine ⟨z,?_,by rw [d,b,ByteArray.append_assoc]⟩
  simp only [bald_wasm_rec_types.values,lift,bind_ok,uint_same,a]
  exact (Straight.pass rfl _).trans c

theorem composite_put {T : Type} (R : bald_wasm_rec_types.Remap T) (out : Buffer) (f : bald_wasm_rec_types.FuncType)
    (good : Good f) (t t' : T) (js : List Nat) (names : Names R t (refs (all (func f))) js t') :
    Wrote out (WasmLink.Tables.funcType.put (shape (func f) js)) t' (bald_wasm_rec_types.composite R out (.Func f) t) := by
  obtain ⟨p,q,r,fine⟩ := good
  rw [all,refs_append] at names
  obtain ⟨m,here,after⟩ := names.split
  have size := names.length
  rw [List.length_append] at size
  have front : fill (func f).params js = fill (func f).params (js.take (refs (func f).params).length) := by
    have := fill_take (func f).params (js.take (refs (func f).params).length) (js.drop (refs (func f).params).length)
      (by rw [List.length_take]; omega)
    rwa [List.take_append_drop] at this
  rw [put_parts,WasmTypeKeys.shape,front]
  intro room
  simp only [ByteArray.size_append] at room
  obtain ⟨ps,cut,pv⟩ : ∃ ps, bald_wasm_rec_types.FuncType.impl.params f = ok ps ∧ ps.val = f.values.val.take f.params.val := by
    refine ⟨_,ite_eq_left q,?_⟩
    simp [List.slice]
  obtain ⟨rs,rest,rv⟩ : ∃ rs, bald_wasm_rec_types.FuncType.results f = ok rs ∧ rs.val = f.values.val.drop f.params.val := by
    exact ⟨_,ite_eq_left q,by simp⟩
  have pe : (func f).params = ps.val.map value := by rw [pv]; rfl
  have re : (func f).results = rs.val.map value := by rw [rv]; rfl
  rw [pe] at here after room ⊢
  rw [re] at after room ⊢
  obtain ⟨w,a,b⟩ := Puts.push out 96#u8 (by simp only [CoreLink.size_single] at room ⊢; omega)
  have b : bytes w.val = bytes out.val ++ CoreLink.single 0x60 := b
  obtain ⟨x,c,d⟩ := values_put R w ps (by rw [pv,List.length_take]; omega) (fun v h => fine v (List.mem_of_mem_take (pv ▸ h))) t m _ here
    (by have := grown b; simp only [ByteArray.size_append] at this ⊢; omega)
  obtain ⟨z,e,g⟩ := values_put R x rs (by rw [rv,List.length_drop]; omega) (fun v h => fine v (List.mem_of_mem_drop (rv ▸ h))) m t' _ after
    (by have := grown b; have := grown d; simp only [ByteArray.size_append] at this ⊢; omega)
  refine ⟨z,?_,by simp only [g,d,b,ByteArray.append_assoc]⟩
  simp only [bald_wasm_rec_types.composite,a,cut,rest,bind_ok,c,uncurry,core.result.Result.Insts.CoreOpsTry.branch,e]

/-- A group of one final function type, as every module without recursive types has. -/
def alone (f : bald_wasm_rec_types.FuncType) : bald_wasm_rec_types.SubType := ⟨true,none,.Func f⟩

theorem encode_group_put {T : Type} (R : bald_wasm_rec_types.Remap T) (g : Slice bald_wasm_rec_types.SubType)
    (f : bald_wasm_rec_types.FuncType) (one : g.val = [alone f]) (good : Good f) (t t' : T) (js : List Nat)
    (names : Names R t (refs (all (func f))) js t') (few : ∀ j ∈ js, j < 2 ^ 32) :
    ∃ w, bald_wasm_rec_types.encode_group R g t = ok (.Ok w,t') ∧
      bytes w.val = WasmLink.Tables.funcType.put (shape (func f) js) := by
  have size := put_size _ (good.small.shape js few)
  obtain ⟨w,run,wrote⟩ := composite_put R (alloc.vec.Vec.new Std.U8) f good t t' js names (by
    have : 2 ^ 32 - 1 ≤ Std.Usize.max := by scalar_tac
    change 0 + _ ≤ _
    omega)
  refine ⟨w,?_,by rw [wrote]; exact ByteArray.empty_append⟩
  have first : core.slice.iter.IteratorSliceIter.next ⟨g,0⟩ = ok (some (alone f),⟨g,1⟩) := by
    have at_ : g.val[0]? = some (alone f) := by rw [one]; rfl
    obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp at_
    simp only [core.slice.iter.IteratorSliceIter.next]
    refine (dite_eq_left inside).trans ?_
    exact congrArg (fun x => ok (some x,(⟨g,1⟩ : core.slice.iter.Iter _))) at_
  have last : core.slice.iter.IteratorSliceIter.next ⟨g,1⟩ = ok (none,⟨g,1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,one]
  have single : ¬(Slice.len g != 1#usize) = true := by
    have : Slice.len g = 1#usize := UScalar.eq_of_val_eq (by change g.val.length = 1; rw [one]; rfl)
    simp [this]
  unfold bald_wasm_rec_types.encode_group
  simp only [ite_eq_right single,bind_ok]
  refine (Straight.pass (show _ = ok (⟨g,0⟩ : core.slice.iter.Iter _) from rfl) _).trans ?_
  unfold bald_wasm_rec_types.encode_group_loop
  rw [loop.eq_def]
  simp only [bald_wasm_rec_types.encode_group_loop.body,first,bind_ok,uncurry]
  have header : bald_wasm_rec_types.subtype_header R (alloc.vec.Vec.new Std.U8) ⟨true,none,.Func f⟩ t = ok (.Ok (),alloc.vec.Vec.new Std.U8,t) := by
    simp [bald_wasm_rec_types.subtype_header,core.option.Option.is_some]
  simp only [alone,header,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,run,uncurry]
  rw [loop.eq_def]
  simp only [last,bind_ok,uncurry]

#print axioms value_put
#print axioms encode_group_put

end WasmTypeGroups
