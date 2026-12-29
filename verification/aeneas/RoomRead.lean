import OverflowMode
import LinkBytes
import WasmDigits
import WasmRoom
import WasmLinkRoom

/-! What `bald_wasm_room` reads of an image: numbers and where its sections are. Each run is read backwards, from the
result to what was there. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_room LinkBytes
open CoreLink (At Reads padded Spelled)
open WasmLink.Tables (Frame file laid)
namespace RoomRead

theorem bind_ok {α β : Type} {m : Result α} {k : α → Result β} {r : β} :
    (Aeneas.Std.bind m k = ok r) ↔ ∃ x, m = ok x ∧ k x = ok r := by
  cases m <;> simp

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem at_byte {b : List Std.U8} {p : Nat} {c : UInt8} {cs : List UInt8} (h : Spelled (bytes b) p (c :: cs)) :
    ∃ x, b[p]? = some x ∧ raw x = c := by
  obtain ⟨⟨lt,e⟩,_⟩ := h
  have lt' : p < b.length := by simpa using lt
  refine ⟨b[p],by simp [lt'],?_⟩
  rw [← e]
  simp [bytes,ByteArray.getElem_eq_getElem_data]

/-- One more, in either overflow mode. -/
theorem next_index (image : Slice Std.U8) (i : Std.Usize) (lt : i.val < image.val.length) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val+1 := by
  have cap := image.property
  obtain ⟨j,h,e⟩ := Straight.result (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j,h,by simpa using e⟩

/-- `uleb` reads a number of up to five bytes, from any state of its loop. -/
theorem loop_reads (image : Slice Std.U8) (n : Nat) : ∀ (k v : Nat) (i : Std.Usize) (w : Std.U64) (s : Std.I32), 0 < k →
    v < 128^k → Spelled (bytes image.val) i.val (padded k v) → s.val = 7*n → n+k ≤ 5 → w.val < 2^s.toNat →
    ∃ r q, uleb_loop image i w s = ok (some r,q) ∧ r.val = w.val+v*2^s.toNat ∧ q.val = i.val+k := by
  intro k
  induction k generalizing n with
  | zero => intros; omega
  | succ k ih =>
    intro v i w s _ bound spelled sh few room
    obtain ⟨b,at_,is⟩ : ∃ x, image.val[i.val]? = some x ∧ raw x = UInt8.ofNat (if k = 0 then v else v%128+128) := by
      cases k with
      | zero => exact at_byte spelled
      | succ k => exact at_byte spelled
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨j,next,moved⟩ := next_index image i lt
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) image i = ok (some b) := by
      change ok image.val[i.val]? = _
      rw [at_]
    have value : b.val = if k = 0 then v else v%128+128 := by
      have := congrArg UInt8.toNat is
      have low : (if k = 0 then v else v%128+128) < 256 := by
        split
        · rename_i z; subst z; simp at bound; omega
        · omega
      rw [UInt8.toNat_ofNat_of_lt' low] at this
      simpa [raw] using this
    have not : s ≠ 63#i32 := by rintro rfl; simp at sh; omega
    obtain ⟨z,shl,sum,small⟩ := Wasm.Room.accumulate w b s (by omega) (.inl (by omega)) room
    unfold uleb_loop
    rw [loop.eq_def]
    by_cases last : k = 0
    · subst last
      simp only [ite_true] at value
      have stop : b.val < 128 := by simp at bound; omega
      have done := (Wasm.Room.high b).mpr stop
      refine ⟨w ||| z,j,?_,by rw [sum,Nat.mod_eq_of_lt stop,value],by rw [moved]⟩
      simp only [uleb_loop.body,got,core.option.Try.branch,Std.bind_ok,OverflowMode.addSize next,ite_eq_right not,lift,
        OverflowMode.left64 shl,done,ite_true]
    · simp only [last,ite_false] at value
      have more : ¬ (b &&& 128#u8) = 0#u8 := mt (Wasm.Room.high b).mp (by omega)
      obtain ⟨(t : Std.I32),shift,e⟩ := Straight.result (IScalar.add_spec (x := s) (y := 7#i32) (by scalar_tac) (by scalar_tac))
      have e : t.val = s.val+7 := by simpa using e
      have e' : t.toNat = s.toNat+7 := by simp; omega
      obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
      obtain ⟨r,q,run,rv,qv⟩ := ih (n+1) (v/128) j (w ||| z) t (by omega)
        (by rw [Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_succ]; exact bound)
        (by rw [moved]; exact spelled.2) (by omega) (by omega) (e' ▸ small)
      refine ⟨r,q,?_,?_,by omega⟩
      · have step : uleb_loop.body image i w s = ok (cont (j,w ||| z,t)) := by
          simp only [uleb_loop.body,got,core.option.Try.branch,Std.bind_ok,OverflowMode.addSize next,ite_eq_right not,lift,
            OverflowMode.left64 shl,more,ite_false,OverflowMode.addShift shift]
        exact (Straight.pass step _).trans run
      · rw [rv,sum,value,e',Nat.pow_add]
        have := Nat.mod_add_div v 128
        have : v = v%128+128*(v/128) := this.symm
        conv => rhs; rw [this]
        rw [show (v%128+128)%128 = v%128 by omega]
        ring

theorem uleb_reads {image : Slice Std.U8} {i : Std.Usize} {v q : Nat} (h : CoreLink.getUnsigned 32 (bytes image.val) i.val = .ok (v,q)) :
    ∃ r p, uleb image i = ok (some r,p) ∧ r.val = v ∧ p.val = q := by
  obtain ⟨_,k,pos,le,rfl,bound,spelled⟩ := (CoreLink.getUnsigned_iff 32 (by decide) _ _ _ _).mp h
  obtain ⟨r,p,run,rv,pv⟩ := loop_reads image 0 k v i 0#u64 0#i32 pos bound spelled (by decide) (by omega) (by decide)
  exact ⟨r,p,run,by simpa using rv,pv⟩

#print axioms uleb_reads

/-! ## Sections -/

theorem tried {α : Type} {o : Option α} {cf} (h : core.option.Try.branch o = ok cf) :
    cf = match o with | some a => .Continue a | none => .Break none := by
  cases o <;> exact (same h).symm

theorem from_u64 {v : Std.U64} {r} (h : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok r) (small : v.val ≤ Std.Usize.max) :
    ∃ x : Std.Usize, r = .Ok x ∧ x.val = v.val := by
  obtain ⟨r',run,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec v)
  cases same (h.symm.trans run)
  exact yes small

theorem sum_fits {x y : Std.Usize} (small : x.val+y.val ≤ Std.Usize.max) : ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val+y.val := by
  have := Usize.checked_add_bv_spec x y
  cases h : Usize.checked_add x y with
  | none => rw [h] at this; simp only at this; omega
  | some z => rw [h] at this; exact ⟨z,rfl,this.2.1⟩

theorem push_vec {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases same h; simp
  · simp at h

/-- What a section says about itself. -/
def seen (s : bald_wasm_room.Section) : UInt8 × Nat × Nat × Nat := (raw s.id,s.start.val,s.payload.val,s.end.val)

/-- Where frames are that follow one another from `p`. -/
def places (p : Nat) : List Frame → List (UInt8 × Nat × Nat × Nat)
  | [] => []
  | f :: fs => (f.id,p,p+1+f.size.size,p+f.bytes.size) :: places (p+f.bytes.size) fs

private theorem size_bytes (f : Frame) : f.bytes.size = 1+f.size.size+f.contents.size := by
  simp only [Frame.bytes,ByteArray.size_append,CoreLink.size_single]; omega

theorem size_small {f : Frame} (good : f.Good) : f.contents.size < 2^32 := by
  have := good f.size 0 (.whole _)
  exact ((CoreLink.getUnsigned_iff 32 (by decide) _ _ _ _).mp this).1

theorem loop_sections {image : Slice Std.U8} (fs : List Frame) (good : ∀ f ∈ fs, f.Good) : ∀ (i : Std.Usize) (out : alloc.vec.Vec bald_wasm_room.Section) r,
    At (bytes image.val) i.val (CoreLink.putAll Frame.bytes fs) → i.val+(CoreLink.putAll Frame.bytes fs).size = image.val.length →
    sections_loop image i out = ok r → ∃ ss, r = some ss ∧ ss.val.map seen = out.val.map seen ++ places i.val fs := by
  induction fs with
  | nil =>
    intro i out r _ stop run
    have : ¬ i < Slice.len image := by simp at stop; scalar_tac
    unfold sections_loop at run
    rw [loop.eq_def] at run
    simp only [sections_loop.body,this,ite_false,Std.bind_ok] at run
    exact ⟨out,(same run).symm,by simp [places]⟩
  | cons f fs ih =>
    intro i out r at_ stop run
    simp only [List.mem_cons,forall_eq_or_imp,CoreLink.putAll_cons,ByteArray.size_append] at good stop at_
    have size := size_bytes f
    have cap : image.val.length ≤ Std.Usize.max := image.property
    have more : i < Slice.len image := by
      have : (Slice.len image).val = image.val.length := by simp
      show i.val < (Slice.len image).val
      omega
    have lt : i.val < image.val.length := by omega
    have here : At (bytes image.val) i.val (CoreLink.single f.id ++ (f.size ++ f.contents)) := at_.left
    have first : raw image.val[i.val] = f.id := by
      have := here.first
      rw [getElem?_pos _ _ (by simpa using lt)] at this
      simpa [bytes,ByteArray.getElem_eq_getElem_data] using this
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) image i = ok (some image.val[i.val]) := by
      change ok image.val[i.val]? = _
      simp [lt]
    obtain ⟨j,next,moved⟩ := next_index image i lt
    have number := good.1 (bytes image.val) j.val (by rw [moved]; simpa using here.right.left)
    obtain ⟨v,p,read,value,after⟩ := uleb_reads number
    unfold sections_loop at run
    rw [loop.eq_def] at run
    obtain ⟨c,body,run⟩ := bind_ok.mp run
    have body : sections_loop.body image i out = ok c := body
    simp only [sections_loop.body,more,ite_true,got,core.option.Try.branch,Std.bind_ok,OverflowMode.addSize next,lift,read] at body
    obtain ⟨_,go,body⟩ := bind_ok.mp body
    cases same go
    obtain ⟨n,conv,body⟩ := bind_ok.mp body
    obtain ⟨n,rfl,en⟩ := from_u64 conv (by omega)
    obtain ⟨e,sum,ee⟩ := sum_fits (x := p) (y := n) (by omega)
    have inside : e <= Slice.len image := by
      have : (Slice.len image).val = image.val.length := by simp
      show e.val ≤ (Slice.len image).val
      omega
    simp only [core.result.Result.ok,Std.bind_ok,sum,core.option.Option.filter,
      sections.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,inside,decide_true,ite_true] at body
    obtain ⟨out',put,body⟩ := bind_ok.mp body
    cases same body
    have ee : e.val = i.val+f.bytes.size := by omega
    obtain ⟨ss,rfl,h⟩ := ih good.2 e out' r (by rw [ee]; exact at_.right) (by omega) run
    refine ⟨ss,rfl,?_⟩
    rw [h,push_vec put,ee]
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,places,seen,first,ee]
    rw [show p.val = i.val+1+f.size.size by omega]

/-- **The sections of an image are where its frames are.** -/
theorem sections_exact {image : Slice Std.U8} {fs : List Frame} (good : ∀ f ∈ fs, f.Good) (is : bytes image.val = file fs)
    {ss : alloc.vec.Vec bald_wasm_room.Section} (run : sections image = ok (some ss)) : ss.val.map seen = places 8 fs := by
  have head : WasmLink.Tables.header.size = 8 := rfl
  have whole : image.val.length = 8+(CoreLink.putAll Frame.bytes fs).size := by
    rw [← bytes_size,is,file,ByteArray.size_append,head]
  unfold sections at run
  obtain ⟨o,_,run⟩ := bind_ok.mp run
  cases o with
  | none => simp [core.option.Try.branch] at run
  | some start =>
    obtain ⟨_,go,run⟩ := bind_ok.mp run
    cases same go
    obtain ⟨b,_,run⟩ := bind_ok.mp run
    cases b with
    | true => cases same run
    | false =>
      obtain ⟨ss',e,h⟩ := loop_sections fs good 8#usize _ _ (by rw [is]; exact ⟨WasmLink.Tables.header,.empty,by simp [file],rfl⟩) whole.symm run
      cases e
      simpa [alloc.vec.Vec.new] using h

#print axioms sections_exact

end RoomRead
