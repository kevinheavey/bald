import WasmLinkTablesTypes

/-! A function type with the types it refers to taken out. Bald identifies a
type by its shape, where each reference is numbered by its place in the type,
and the list of what the references are. -/
open CoreLink (Codec)
namespace WasmTypeKeys
open WasmLink (ValType FuncType)

/-- The types of the module that a value type refers to. -/
def refs : List ValType → List Nat
  | [] => []
  | .ref _ heap :: vs => if heap < 0 then refs vs else heap.toNat :: refs vs
  | _ :: vs => refs vs

/-- Refer to `js` in turn instead. -/
def fill : List ValType → List Nat → List ValType
  | [], _ => []
  | .ref nullable heap :: vs, js =>
    if heap < 0 then .ref nullable heap :: fill vs js
    else match js with
      | [] => .ref nullable heap :: fill vs []
      | j :: js => .ref nullable j :: fill vs js
  | v :: vs, js => v :: fill vs js

theorem fill_length (vs : List ValType) (js : List Nat) : (fill vs js).length = vs.length := by
  induction vs generalizing js with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp only [fill,List.length_cons,ih]
    split
    · simp [ih]
    · split <;> simp [ih]

theorem refs_fill (vs : List ValType) (js : List Nat) (h : js.length = (refs vs).length) : refs (fill vs js) = js := by
  induction vs generalizing js with
  | nil => exact (List.length_eq_zero_iff.mp h).symm
  | cons v vs ih =>
    cases v with
    | ref n heap =>
      by_cases neg : heap < 0
      · simp only [refs,fill,neg,ite_true] at h ⊢
        exact ih js h
      · simp only [refs,neg,ite_false] at h
        cases js with
        | nil => cases h
        | cons j js =>
          simp only [fill,neg,ite_false,refs]
          rw [ite_eq_right (by omega),ih js (by simpa using h)]
          rfl
    | _ => exact ih js h

theorem fill_fill (vs : List ValType) (js ks : List Nat) (h : js.length = (refs vs).length) (k : ks.length = (refs vs).length) :
    fill (fill vs js) ks = fill vs ks := by
  induction vs generalizing js ks with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | ref n heap =>
      by_cases neg : heap < 0
      · simp only [refs,fill,neg,ite_true] at h k ⊢
        rw [ih js ks h k]
      · simp only [refs,neg,ite_false] at h k
        cases js with
        | nil => cases h
        | cons j js =>
          cases ks with
          | nil => cases k
          | cons k' ks =>
            simp only [fill,neg,ite_false,show ¬(j : Int) < 0 by omega,ih js ks (by simpa using h) (by simpa using k)]
    | _ => simp only [fill,ih js ks h k]

theorem fill_self (vs : List ValType) : fill vs (refs vs) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | ref n heap =>
      by_cases neg : heap < 0
      · simp only [refs,fill,neg,ite_true,ih]
      · simp only [refs,fill,neg,ite_false,ih,Int.toNat_of_nonneg (Int.not_lt.mp neg)]
    | _ => simp only [refs,fill,ih]

theorem refs_append (a b : List ValType) : refs (a ++ b) = refs a ++ refs b := by
  induction a with
  | nil => rfl
  | cons v a ih => cases v <;> simp only [List.cons_append,refs,ih]; split <;> rfl

theorem fill_append (a b : List ValType) (js : List Nat) (h : (refs a).length ≤ js.length) :
    fill (a ++ b) js = fill a js ++ fill b (js.drop (refs a).length) := by
  induction a generalizing js with
  | nil => rfl
  | cons v a ih =>
    cases v with
    | ref n heap =>
      by_cases neg : heap < 0
      · simp only [refs,neg,ite_true] at h
        simp only [List.cons_append,refs,fill,neg,ite_true,ih js h]
      · simp only [refs,neg,ite_false] at h
        cases js with
        | nil => simp at h
        | cons j js =>
          simp only [List.cons_append,refs,fill,neg,ite_false,ih js (by simpa using h),List.length_cons,List.drop_succ_cons]
    | _ => simp only [List.cons_append,refs,fill,ih js h]

theorem renameValue_fill (places : Array Nat) (vs ws : List ValType)
    (h : vs.mapM (WasmLink.Tables.renameValue places) = .ok ws) :
    ∃ js, (refs vs).map (places[·]?) = js.map some ∧ ws = fill vs js := by
  induction vs generalizing ws with
  | nil => cases h; exact ⟨[],rfl,rfl⟩
  | cons v vs ih =>
    simp only [List.mapM_cons,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    split at h
    · cases h
    next w first =>
    split at h
    · cases h
    next rest others =>
    cases h
    obtain ⟨js,found,rfl⟩ := ih rest others
    cases v with
    | ref n heap =>
      by_cases neg : heap < 0
      · simp only [WasmLink.Tables.renameValue,neg,ite_true] at first
        cases first
        exact ⟨js,by simpa only [refs,neg,ite_true] using found,by simp only [fill,neg,ite_true]⟩
      · simp only [WasmLink.Tables.renameValue,neg,ite_false] at first
        split at first
        next j at_ =>
          cases first
          exact ⟨j :: js,by simp only [refs,neg,ite_false,List.map_cons,found,at_],by simp only [fill,neg,ite_false]⟩
        next => cases first
    | _ => cases first; exact ⟨js,found,rfl⟩

/-- The values of a function type, parameters first. -/
def all (t : FuncType) : List ValType := t.params ++ t.results

def shape (t : FuncType) (js : List Nat) : FuncType :=
  ⟨fill t.params js,fill t.results (js.drop (refs t.params).length)⟩

theorem all_shape (t : FuncType) (js : List Nat) (h : js.length = (refs (all t)).length) :
    all (shape t js) = fill (all t) js := by
  rw [all,refs_append,List.length_append] at h
  exact (fill_append _ _ _ (by omega)).symm

theorem refs_shape (t : FuncType) (js : List Nat) (h : js.length = (refs (all t)).length) :
    refs (all (shape t js)) = js := by
  rw [all_shape t js h,refs_fill _ _ h]

/-- Types with as many parameters are equal if their values are. -/
theorem of_all {t u : FuncType} (n : t.params.length = u.params.length) (h : all t = all u) : t = u := by
  obtain ⟨a,b⟩ := List.append_inj h n
  cases t; cases u; cases a; cases b; rfl

theorem shape_shape (t : FuncType) (js ks : List Nat) (h : js.length = (refs (all t)).length)
    (k : ks.length = (refs (all t)).length) : shape (shape t js) ks = shape t ks := by
  refine of_all (by simp [shape,fill_length]) ?_
  rw [all_shape _ _ (by rw [refs_shape t js h,k,h]),all_shape t js h,all_shape t ks k,fill_fill _ _ _ h k]

theorem shape_self (t : FuncType) : shape t (refs (all t)) = t := by
  refine of_all (by simp [shape,fill_length]) ?_
  rw [all_shape _ _ rfl,fill_self]

/-- Only as many numbers matter as there are references. -/
theorem fill_take (vs : List ValType) (as bs : List Nat) (h : as.length = (refs vs).length) :
    fill vs (as ++ bs) = fill vs as := by
  induction vs generalizing as with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | ref n heap =>
      by_cases neg : heap < 0
      · simp only [refs,neg,ite_true] at h
        simp only [fill,neg,ite_true,ih as h]
      · simp only [refs,neg,ite_false] at h
        cases as with
        | nil => cases h
        | cons a as => simp only [List.cons_append,fill,neg,ite_false,ih as (by simpa using h)]
    | _ => simp only [fill,ih as h]

theorem rename_shape (places : Array Nat) (t u : FuncType) (h : WasmLink.Tables.rename places t = .ok u) :
    ∃ js, (refs (all t)).map (places[·]?) = js.map some ∧ u = shape t js := by
  simp only [WasmLink.Tables.rename,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  split at h
  · cases h
  next params first =>
  split at h
  · cases h
  next results second =>
  cases h
  obtain ⟨js,found,rfl⟩ := renameValue_fill _ _ _ first
  obtain ⟨ks,more,rfl⟩ := renameValue_fill _ _ _ second
  have n := congrArg List.length found
  simp only [List.length_map] at n
  refine ⟨js ++ ks,by rw [all,refs_append,List.map_append,List.map_append,found,more],?_⟩
  rw [shape,n,List.drop_left]
  congr 1
  exact (fill_take _ _ _ n.symm).symm

/-- The type with its references numbered in turn. -/
def outline (t : FuncType) : FuncType := shape t (List.range (refs (all t)).length)

/-- What stands for a type in the table of the types found so far. -/
def key (t : FuncType) : ByteArray :=
  Codec.blob.put (WasmLink.Tables.funcType.put (outline t)) ++ Codec.u32.all.put (refs (all t)).toArray

theorem outline_shape (t : FuncType) (js : List Nat) (h : js.length = (refs (all t)).length) :
    outline (shape t js) = outline t := by
  rw [outline,refs_shape t js h,h,shape_shape t js _ h (by simp),outline]

theorem key_shape (t : FuncType) (js : List Nat) (h : js.length = (refs (all t)).length) :
    key (shape t js) = Codec.blob.put (WasmLink.Tables.funcType.put (outline t)) ++ Codec.u32.all.put js.toArray := by
  rw [key,outline_shape t js h,refs_shape t js h]

/-- Two bytes strings that begin with codes of values agree in the values and in the rest. -/
theorem put_inj (c : Codec α) {v w : α} {s t : ByteArray} (hv : c.ok v) (hw : c.ok w)
    (h : c.put v ++ s = c.put w ++ t) : v = w ∧ s = t := by
  have a := c.exact v hv _ 0 (CoreLink.At.whole (c.put v ++ s)).left
  have b := c.exact w hw _ 0 (CoreLink.At.whole (c.put w ++ t)).left
  rw [h,b] at a
  cases a
  exact ⟨rfl,ByteArray.append_right_inj _ |>.mp h⟩

/-- Whether a type and the numbers in it fit the format. -/
def Fits (t : FuncType) : Prop :=
  WasmLink.Tables.funcType.ok (outline t) ∧ (WasmLink.Tables.funcType.put (outline t)).size < 2 ^ 32 ∧
    ∀ r ∈ refs (all t), r < 2 ^ 32

/-- The key identifies the type. -/
theorem key_inj {t u : FuncType} (ht : Fits t) (hu : Fits u) (h : key t = key u) : t = u := by
  obtain ⟨a,b⟩ := put_inj Codec.blob (by simpa [Codec.blob] using ht.2.1) (by simpa [Codec.blob] using hu.2.1) h
  have sized (v : FuncType) (hv : Fits v) : Codec.u32.all.ok (refs (all v)).toArray := by
    simp only [Codec.all,Array.all_eq_true_iff_forall_mem,Bool.and_eq_true,decide_eq_true_eq]
    refine fun n m => ⟨decide_eq_true (hv.2.2 n (by simpa using m)),?_⟩
    change 0 < (CoreLink.putUnsigned n).size
    unfold CoreLink.putUnsigned
    split <;> simp
    omega
  have c := Codec.u32.all.exact _ (sized t ht)
  rw [b,Codec.u32.all.exact _ (sized u hu)] at c
  have c : refs (all u) = refs (all t) := by simpa using c
  have d := (put_inj WasmLink.Tables.funcType (s := .empty) (t := .empty) ht.1 hu.1 (by rw [a])).1
  have back (v : FuncType) : shape (outline v) (refs (all v)) = v := by
    rw [outline,shape_shape _ _ _ (by simp) rfl,shape_self]
  rw [← back t,← back u,d,c]

#print axioms key_inj

end WasmTypeKeys
