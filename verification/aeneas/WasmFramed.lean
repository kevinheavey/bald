import ParseRun
import WasmTypeGroups
import WasmLinkAssembled

/-! Sections that writers of several crates append. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ControlFlow LinkBytes ParseRun
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (Frame Laid present)
namespace WasmFramed

/-- The bytes of a section, unless it would be empty. -/
def filled (none : Bool) (id : UInt8) (contents : ByteArray) : ByteArray :=
  if none then .empty else (Frame.plain id contents).bytes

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

theorem at_slice {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    cases same h
    simpa using e

theorem at_vec {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x) : v.val[i.val]? = some x := by
  exact at_slice h

/-! ### Failures -/

theorem to_u32 {v : Std.U64} {r} (h : core.convert.num.TryFromU32U64.try_from v = ok r) :
    (∃ x : Std.U32, r = .Ok x ∧ x.val = v.val) ∨ r = .Err () := by
  obtain ⟨r',run,yes,no⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  cases same (h.symm.trans run)
  by_cases small : v.val ≤ Std.U32.max
  · exact .inl (yes small)
  · exact .inr (no (by omega))

theorem refused {T E F : Type} {conv : core.convert.From F E} {e : core.result.Result Never E} {r : core.result.Result T F}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T conv e = ok r) : ∃ f, r = .Err f := by
  cases e with
  | Ok n => cases n
  | Err e =>
    obtain ⟨f,_,h⟩ := bind_ok.mp h
    exact ⟨f,(same h).symm⟩

/-- `?` goes on only with a value. -/
syntax "ask " ident " as " rcasesPat " from " ident : tactic
macro_rules
  | `(tactic| ask $r as $v from $run) => `(tactic|
      (rcases $r:ident with $v:rcasesPat | _
       rotate_left
       focus
         exfalso
         obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run:ident
         cases same go
         first
           | (cases refused $run:ident with | _ _ is => cases is)
           | (obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run:ident
              obtain ⟨_,is⟩ := refused go
              cases is
              cases same $run:ident)
       obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run:ident
       cases same go))

/-! ### Strings -/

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

theorem index_slice {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  have : s[i]? = some x := by simpa using h
  rw [this]

theorem index_vec {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  exact index_slice (s := v.slice) h

/-- A sum in either overflow mode. -/
theorem summed {a b c : Std.U32} {m n : Nat} (run : a + b = ok c ∨ ok (Std.U32.wrapping_add a b) = ok c) (ha : a.val = m) (hb : b.val = n)
    (small : m+n < 2^32) : c.val = m+n := by
  subst ha hb
  rcases run with run | run
  · exact plus run
  · rw [← same run]
    simp only [Std.U32.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)

/-- A condition as a number. -/
theorem bit {T : Type} (o : Option T) : (core.convert.num.FromU32Bool.from (core.option.Option.is_some o)).val = o.toList.length := by
  cases o <;> rfl

/-! ### Runs that may also fail -/

/-- If there is room and the run succeeds, it has added these bytes. -/
def Appends (out : Buffer) (s : ByteArray) (r : Result Buffer) : Prop :=
  out.val.length + s.size ≤ Std.Usize.max → ∀ w, r = ok w → bytes w.val = bytes out.val ++ s

theorem Appends.of {out : Buffer} {s : ByteArray} {r : Result Buffer} (h : Puts out s r) : Appends out s r := by
  intro room w run
  obtain ⟨v,made,is⟩ := h room
  cases same (made.symm.trans run)
  exact is

theorem Appends.done (out : Buffer) : Appends out .empty (ok out) := .of (.done out)

theorem Appends.bind {out : Buffer} {s t : ByteArray} {r : Result Buffer} {f : Buffer → Result Buffer}
    (h : Appends out s r) (k : ∀ w : Buffer, Appends w t (f w)) : Appends out (s ++ t) (Std.bind r f) := by
  intro room w run
  rw [ByteArray.size_append] at room
  obtain ⟨a,first,run⟩ := bind_ok.mp run
  have is := h (by omega) a first
  have := grown is
  rw [k a (by omega) w run,is,ByteArray.append_assoc]

theorem Appends.next {out w z : Buffer} {s t : ByteArray} (h : Appends out s (ok w)) (k : Appends w t (ok z)) : Appends out (s ++ t) (ok z) := by
  intro room v run
  rw [ByteArray.size_append] at room
  have is := h (by omega) w rfl
  have := grown is
  rw [k (by omega) v run,is,ByteArray.append_assoc]

theorem rows_append {I T : Type} (it : Iterator I T) (body : I → Buffer → Result (ControlFlow (I × Buffer) Buffer))
    (write : T → Buffer → Result Buffer) (code : T → ByteArray)
    (stop : ∀ i j w, it.next i = ok (none,j) → body i w = ok (ControlFlow.done w))
    (next : ∀ i j x w, it.next i = ok (some x,j) → body i w = Std.bind (write x w) fun w => ok (ControlFlow.cont (j,w)))
    (xs : List T) (each : ∀ x ∈ xs, ∀ w, Appends w (code x) (write x w)) (i : I) (run : it.Yields i xs) (out : Buffer) :
    Appends out (CoreLink.putAll code xs) (loop (fun (i,w) => body i w) (i,out)) := by
  induction xs generalizing i out with
  | nil =>
    cases run with | nil step =>
    have := Appends.done out
    rw [loop.eq_def]
    simp only [stop _ _ _ step,Std.bind_ok]
    exact this
  | cons x xs ih =>
    cases run with | @cons _ j _ _ step rest =>
    simp only [List.mem_cons,forall_eq_or_imp] at each
    rw [CoreLink.putAll_cons]
    intro room w go
    refine ((each.1 out).bind fun w => ih each.2 j rest w) room w ?_
    rw [loop.eq_def] at go
    change Std.bind (body i out) _ = _ at go
    rw [next _ _ _ _ step] at go
    obtain ⟨a,first,go⟩ := bind_ok.mp go
    obtain ⟨b,wrote,first⟩ := bind_ok.mp first
    cases same first
    exact bind_ok.mpr ⟨b,wrote,go⟩

theorem Appends.started {T : Type} {s : Slice T} {out : Buffer} {code : ByteArray} {k : core.slice.iter.Iter T → Result Buffer}
    (h : Appends out code (k ⟨s,0⟩)) : Appends out code (Std.bind (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s) k) := by
  intro room w run
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same e
  exact h room w run

/-- A loop over a slice that writes each item. -/
theorem slice_append {T : Type} (s : Slice T) (body : core.slice.iter.Iter T → Buffer → Result (ControlFlow (core.slice.iter.Iter T × Buffer) Buffer))
    (write : T → Buffer → Result Buffer) (code : T → ByteArray)
    (stop : ∀ i j w, core.slice.iter.IteratorSliceIter.next i = ok (none,j) → body i w = ok (ControlFlow.done w))
    (next : ∀ i j x w, core.slice.iter.IteratorSliceIter.next i = ok (some x,j) →
      body i w = Std.bind (write x w) fun w => ok (ControlFlow.cont (j,w)))
    (each : ∀ x ∈ s.val, ∀ w, Appends w (code x) (write x w)) (out : Buffer) :
    Appends out (CoreLink.putAll code s.val) (loop (fun (i,w) => body i w) (⟨s,0⟩,out)) :=
  rows_append (IteratorSliceIter T) body write code stop next s.val each ⟨s,0⟩ (by simpa using Iterator.Yields.ofSlice s 0) out

/-! ### Files in the making -/

/-- One more section, or none if it would be empty. -/
theorem step {out out' : Buffer} {parts : List WasmLink.Tables.Part} (h : Laid (bytes out.val) parts) {α : Type} (c : CoreLink.Block (Array α)) (id : UInt8)
    (xs : List α) {e : Bool} (empty : e = xs.isEmpty) (small : (c.put xs.toArray).size < 2^32)
    (is : bytes out'.val = bytes out.val ++ filled e id (c.put xs.toArray)) : Laid (bytes out'.val) (parts ++ present [(id,c.part xs.toArray)]) := by
  rw [is,empty]
  have := h.part c id xs.toArray small
  simpa [filled] using this

theorem grew {out out' : Buffer} {e : Bool} {id : UInt8} {c : ByteArray} (small : c.size < 2^32) (is : bytes out'.val = bytes out.val ++ filled e id c) :
    out'.val.length ≤ out.val.length+c.size+6 := by
  have := unsigned_five small
  have g := grown is
  cases e <;> simp [filled,Frame.bytes,Frame.plain] at g <;> omega

end WasmFramed
