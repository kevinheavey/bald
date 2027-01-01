import RoomRead
import WasmRoomSize

/-! What `bald_wasm_room` appends: sections with sizes of five bytes, and room. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_room LinkBytes RoomRead
open CoreLink (At Reads padded Codec)
open WasmLink.Tables (Frame file IsRoom Like IsEmpty roomName)
open Aeneas.Std.core.iter.traits.iterator (Iterator)
namespace RoomWrite

/-! ## Vectors -/

theorem extend_run_back {T I : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) :
    ∀ {v w : alloc.vec.Vec T}, loop (alloc.vec.Vec.extendStep it) (v,i) = ok w → w.val = v.val ++ xs := by
  induction h with
  | nil stop =>
    intro v w run
    rw [loop.eq_def] at run
    simp [alloc.vec.Vec.extendStep,stop] at run
    simp [run]
  | @cons i j x xs step _ ih =>
    intro v w run
    rw [loop.eq_def] at run
    simp only [alloc.vec.Vec.extendStep,step,Std.bind_ok] at run
    obtain ⟨c,body,run⟩ := bind_ok.mp run
    obtain ⟨u,put,body⟩ := bind_ok.mp body
    cases same body
    rw [ih run,push_vec put]
    simp

theorem extend_array {T : Type} {n : Std.Usize} {v w : alloc.vec.Vec T} {a : Std.Array T n}
    (h : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorArray T n) v a = ok w) : w.val = v.val ++ a.val := by
  obtain ⟨_,start,run⟩ := bind_ok.mp h
  cases same start
  exact extend_run_back (Iterator.Yields.ofArray n a.val) run

theorem extend_shared {T : Type} {copy : core.marker.Copy T} {v w : alloc.vec.Vec T} {s : Slice T}
    (h : alloc.vec.Vec.extendShared copy (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter T) v s = ok w) :
    w.val = v.val ++ s.val := by
  obtain ⟨_,start,run⟩ := bind_ok.mp h
  cases same start
  have := Iterator.Yields.ofSlice s 0
  exact extend_run_back (by simpa using this) run

theorem extend_slice {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) :
    w.val = v.val ++ s.val := by
  by_cases room : v.val.length+s.val.length ≤ Std.Usize.max
  · obtain ⟨u,run,e⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) (by simpa using room))
    cases same (h.symm.trans run)
    exact e
  · unfold alloc.vec.Vec.extend_from_slice at h
    rw [dite_eq_right room] at h
    simp at h

theorem resize_more {v w : alloc.vec.Vec Std.U8} {n : Std.Usize} {k : Nat} (h : alloc.vec.Vec.resize core.clone.CloneU8 v n 0#u8 = ok w)
    (more : n.val = v.val.length+k) : w.val = v.val ++ List.replicate k 0#u8 := by
  obtain ⟨u,run,e⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n 0#u8 rfl)
  cases same (h.symm.trans run)
  rw [e]
  simp [List.resize,more]

theorem padded_bytes {v : Std.U32} {a} (h : bald_wasm_room.padded v = ok a) : bytes a.val = (padded 5 v.val).toByteArray := by
  obtain ⟨r,run,e⟩ := WasmRoomSize.padded_ok v
  cases same (h.symm.trans run)
  simp [bytes,e]

theorem to_u32 {v : Std.Usize} {r} (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok r) :
    (∃ x : Std.U32, r = .Ok x ∧ x.val = v.val) ∨ r = .Err () := by
  obtain ⟨r',run,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec v)
  cases same (h.symm.trans run)
  by_cases small : v.val ≤ Std.U32.max
  · exact .inl (yes small)
  · exact .inr (no (by omega))

theorem sum_back {x y z : Std.Usize} (h : Usize.checked_add x y = some z) : z.val = x.val+y.val := by
  have := Usize.checked_add_bv_spec x y
  rw [h] at this
  exact this.2.1

/-! ## Room -/

/-- The name of a room section, as a module spells it, and zeros. -/
def roomContents (n : Nat) : ByteArray := Codec.name.put roomName ++ bytes (List.replicate n 0#u8)

theorem room_is {n : Nat} (small : (roomContents n).size < 2^32) : IsRoom (Frame.wide 0 (roomContents n)) := by
  refine ⟨rfl,Frame.wide_good small,bytes (List.replicate n 0#u8),?_⟩
  have named : Codec.name.ok roomName = true := by decide +kernel
  exact WasmLink.Tables.customSection.exact ⟨roomName,_⟩ named

private theorem name_val : NAME.val = [98#u8,97#u8,108#u8,100#u8,46#u8,114#u8,111#u8,111#u8,109#u8] := by
  rw [NAME]
  decide +kernel

private theorem name_length {n} (h : core.str.Str.len NAME = ok n) : n = 9#usize := by
  obtain ⟨m,run,e⟩ := Straight.result (core.str.Str.len_spec NAME)
  cases same (h.symm.trans run)
  exact UScalar.eq_of_val_eq (e.trans (by rw [name_val]; rfl))

private theorem name_bytes : CoreLink.single 9 ++ bytes NAME.val = Codec.name.put roomName := by
  rw [name_val]
  decide +kernel

private theorem ten {x} (h : 1#usize + 9#usize = ok x ∨ lift (Std.Usize.wrapping_add 1#usize 9#usize) = ok x) : x.val = 10 := by
  obtain ⟨y,run,e⟩ := Straight.result (UScalar.add_spec (x := 1#usize) (y := 9#usize) (by scalar_tac))
  have : y = x := by
    rcases h with h | h
    · exact same (run.symm.trans h)
    · exact (OverflowMode.addSize run).2.symm.trans (same h)
  subst this
  simpa using e

theorem not_residual {β ε ε' : Type} {inst : core.convert.From ε' ε} {e : ε} {v : β}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst (.Err e) = ok (.Ok v)) : False := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  simp at h

theorem mapped {α ε ε' F : Type} {inst : core.ops.function.FnOnce F ε ε'} {r : core.result.Result α ε} {f v}
    (h : core.result.Result.map_err inst r f = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok a => simpa [core.result.Result.map_err] using h
  | Err e =>
    simp only [core.result.Result.map_err] at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    simp at h

/-- A `?` that got a failure does not go on. -/
syntax "stopped " ident : tactic
macro_rules
  | `(tactic| stopped $run) => `(tactic|
      (exfalso
       obtain ⟨_,go,rest⟩ := bind_ok.mp $run
       cases same go
       obtain ⟨_,res,rest⟩ := bind_ok.mp rest
       have e := same rest
       simp only [Prod.mk.injEq] at e
       rw [e.1] at res
       exact not_residual res))

/-- `?` on a result goes on only without a failure. -/
syntax "went " ident " as " ident " from " ident : tactic
macro_rules
  | `(tactic| went $r as $c from $run) => `(tactic|
      (cases $r:ident
       case Err => stopped $run
       case' Ok $c:ident =>
         obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run
         cases same go))

/-- `?` on an option goes on only with a value. -/
syntax "ask " ident " as " ident " from " ident : tactic
macro_rules
  | `(tactic| ask $o as $c from $run) => `(tactic|
      (cases $o:ident
       case none =>
         obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run
         cases same go
         stopped $run
       case' some $c:ident =>
         obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run
         cases same go
         obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run
         cases same go))

theorem push_room_exact {out w : alloc.vec.Vec Std.U8} {n : Std.Usize} (run : push_room out n = ok (.Ok (),w)) :
    ∃ r, IsRoom r ∧ bytes w.val = bytes out.val ++ r.bytes := by
  unfold push_room at run
  obtain ⟨len,hl,run⟩ := bind_ok.mp run
  cases name_length hl
  obtain ⟨t,ht,run⟩ := bind_ok.mp run
  have ht := ten (by first | exact .inl ht | exact .inr ht)
  obtain ⟨o,sum,run⟩ := bind_ok.mp run
  ask o as c from run
  have sum := sum_back (same sum)
  obtain ⟨_,conv,run⟩ := bind_ok.mp run
  obtain ⟨r,num,run⟩ := bind_ok.mp run
  went r as c' from run
  have size : c'.val = c.val := by
    rcases to_u32 conv with ⟨x,rfl,e⟩ | rfl
    · cases mapped num; exact e
    · cases mapped num
  obtain ⟨a1,p1,run⟩ := bind_ok.mp run
  obtain ⟨a,pad,run⟩ := bind_ok.mp run
  obtain ⟨a2,p2,run⟩ := bind_ok.mp run
  obtain ⟨b,cast,run⟩ := bind_ok.mp run
  obtain ⟨a3,p3,run⟩ := bind_ok.mp run
  obtain ⟨s,label,run⟩ := bind_ok.mp run
  cases same label
  obtain ⟨a4,p4,run⟩ := bind_ok.mp run
  obtain ⟨o,sum',run⟩ := bind_ok.mp run
  ask o as e from run
  have sum' := sum_back (same sum')
  obtain ⟨a5,p5,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq,true_and] at this
  subst this
  have nine : raw b = 9 := raw_ofNat _ 9 (by rw [← same cast,UScalar.cast_val_eq]; rfl)
  have filled := resize_more p5 (k := n.val) (by simpa using sum')
  have tenth : (roomContents n.val).size = c'.val := by
    rw [roomContents,← name_bytes]
    simp [name_val]
    omega
  refine ⟨_,room_is (n := n.val) (by rw [tenth]; exact c'.bv.isLt),?_⟩
  have frame : (Frame.wide 0 (roomContents n.val)).bytes = CoreLink.single 0 ++ ((padded 5 c'.val).toByteArray ++ roomContents n.val) := by
    rw [← tenth]; rfl
  rw [frame,filled,extend_shared p4,push_vec p3,extend_array p2,push_vec p1]
  simp only [bytes_append,padded_bytes pad,roomContents,← name_bytes,bytes_cons,bytes_nil,nine,ByteArray.append_empty,ByteArray.append_assoc]
  rfl

#print axioms push_room_exact

/-! ## Sections that may grow -/

theorem get_back {image v : Slice Std.U8} {a b : Std.Usize}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) image ⟨a,b⟩ = ok (some v)) :
    bytes v.val = (bytes image.val).extract a.val b.val := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · cases same h
    apply ByteArray.ext
    simp [bytes,List.slice,List.extract_eq_take_drop,List.map_take,List.map_drop,ByteArray.data_extract]
  · cases same h

/-- The section stands in the image as its record says. -/
structure Of (image : Slice Std.U8) (s : bald_wasm_room.Section) (f : Frame) : Prop where
  id : raw s.id = f.id
  contents : At (bytes image.val) s.payload.val f.contents
  stop : s.end.val = s.payload.val+f.contents.size
  whole : At (bytes image.val) s.start.val f.bytes
  all : s.end.val = s.start.val+f.bytes.size
  small : image.val.length < 2^31

theorem wide_like {f : Frame} (small : f.contents.size < 2^32) : Like f (.wide f.id f.contents) :=
  ⟨rfl,Frame.wide_good small,.inl rfl⟩

/-- One sum, in either overflow mode. -/
theorem sum_is {x y z : Std.Usize} (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (small : x.val+y.val ≤ Std.Usize.max) :
    z.val = x.val+y.val := by
  obtain ⟨w,run,e⟩ := Straight.result (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  have : w = z := by
    rcases h with h | h
    · exact same (run.symm.trans h)
    · exact (OverflowMode.addSize run).2.symm.trans (same h)
  subst this
  simpa using e

theorem push_plain {out w : alloc.vec.Vec Std.U8} {image : Slice Std.U8} {s : bald_wasm_room.Section} {f : Frame} (of : Of image s f)
    (run : push_padded false out image s = ok (.Ok (),w)) : ∃ g, Like f g ∧ bytes w.val = bytes out.val ++ g.bytes := by
  have fits : f.contents.size < 2^31 := by
    have := of.contents.bound
    have := of.small
    simp at *
    omega
  unfold push_padded at run
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨o,got,run⟩ := bind_ok.mp run
  ask o as v from run
  have v_ := get_back got
  rw [of.stop,of.contents.extract] at v_
  obtain ⟨n,size,run⟩ := bind_ok.mp run
  have len : (Slice.len v).val = f.contents.size := by rw [← v_]; simp
  have size := sum_is (by first | exact .inl size | exact .inr size) (by rw [len]; scalar_tac)
  obtain ⟨a1,p1,run⟩ := bind_ok.mp run
  obtain ⟨_,conv,run⟩ := bind_ok.mp run
  obtain ⟨r,num,run⟩ := bind_ok.mp run
  went r as c from run
  have c_ : c.val = f.contents.size := by
    rcases to_u32 conv with ⟨x,rfl,e⟩ | rfl
    · cases mapped num; rw [e,size,len]; rfl
    · cases mapped num
  obtain ⟨a,pad,run⟩ := bind_ok.mp run
  obtain ⟨a2,p2,run⟩ := bind_ok.mp run
  obtain ⟨a3,p3,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq,true_and] at this
  subst this
  refine ⟨_,wide_like (by omega),?_⟩
  rw [extend_slice p3,extend_array p2,push_vec p1]
  simp only [bytes_append,padded_bytes pad,c_,v_,bytes_cons,bytes_nil,ByteArray.append_empty,ByteArray.append_assoc,of.id]
  rfl

/-- The data section gets its count spelled with five bytes too. -/
theorem push_counted {out w : alloc.vec.Vec Std.U8} {image : Slice Std.U8} {s : bald_wasm_room.Section} {f : Frame} (of : Of image s f)
    (eleven : f.id = 11) {ds} (data : WasmLink.Tables.dataSection.get f.contents = .ok ds)
    (run : push_padded true out image s = ok (.Ok (),w)) : ∃ g, Like f g ∧ bytes w.val = bytes out.val ++ g.bytes := by
  obtain ⟨n,short,rest,reads,split,number⟩ := WasmLink.Tables.counted_data data
  have fits : f.contents.size < 2^31 := by
    have := of.contents.bound
    have := of.small
    simp at *
    omega
  have there := WasmLink.Tables.Local.unsigned 32 f.contents 0 n short.size (bytes image.val) s.payload.val number of.contents
  obtain ⟨r,p,read,rv,pv⟩ := uleb_reads (image := image) (i := s.payload) there
  have low : n < 2^32 := ((CoreLink.getUnsigned_iff 32 (by decide) _ _ _ _).mp number).1
  unfold push_padded at run
  simp only [ite_true,read,Std.bind_ok] at run
  obtain ⟨_,go,run⟩ := bind_ok.mp run
  cases same go
  obtain ⟨_,go,run⟩ := bind_ok.mp run
  cases same go
  obtain ⟨_,conv,run⟩ := bind_ok.mp run
  obtain ⟨r',num,run⟩ := bind_ok.mp run
  went r' as count from run
  have count_ : count.val = n := by
    obtain ⟨r',go,yes,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec r)
    cases same (conv.symm.trans go)
    obtain ⟨x,rfl,e⟩ := yes (by scalar_tac)
    cases mapped num
    rw [e,rv]
  obtain ⟨o,got,run⟩ := bind_ok.mp run
  ask o as v from run
  have v_ : bytes v.val = rest := by
    have := get_back got
    rw [this,pv,of.stop,split,ByteArray.size_append,← Nat.add_assoc]
    have := of.contents
    rw [split] at this
    exact this.right.extract
  obtain ⟨m,size,run⟩ := bind_ok.mp run
  have len : (Slice.len v).val = rest.size := by rw [← v_]; simp
  have parts : f.contents.size = short.size+rest.size := by rw [split,ByteArray.size_append]
  have size := sum_is (by first | exact .inl size | exact .inr size) (by rw [len]; scalar_tac)
  obtain ⟨a1,p1,run⟩ := bind_ok.mp run
  obtain ⟨_,conv,run⟩ := bind_ok.mp run
  obtain ⟨r,num,run⟩ := bind_ok.mp run
  went r as c from run
  have c_ : c.val = 5+rest.size := by
    rcases to_u32 conv with ⟨x,rfl,e⟩ | rfl
    · cases mapped num; rw [e,size,len,Nat.add_comm]; rfl
    · cases mapped num
  obtain ⟨a,pad,run⟩ := bind_ok.mp run
  obtain ⟨a2,p2,run⟩ := bind_ok.mp run
  obtain ⟨b,pad',run⟩ := bind_ok.mp run
  obtain ⟨a3,p3,run⟩ := bind_ok.mp run
  obtain ⟨a4,p4,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq,true_and] at this
  subst this
  have total : ((padded 5 n).toByteArray ++ rest).size = c.val := by rw [c_]; simp
  have long : Reads Codec.u32.get (padded 5 n).toByteArray n := fun b p a =>
    (CoreLink.getUnsigned_iff 32 (by decide) b p n _).mpr
      ⟨low,5,by decide,by decide,by simp,Nat.lt_trans low (by decide),Frame.spelled_at a⟩
  refine ⟨.wide f.id ((padded 5 n).toByteArray ++ rest),⟨rfl,Frame.wide_good (by rw [total]; exact c.bv.isLt),
    .inr ⟨eleven,n,short,_,rest,reads,long,split,rfl⟩⟩,?_⟩
  have frame : (Frame.wide f.id ((padded 5 n).toByteArray ++ rest)).bytes =
      CoreLink.single f.id ++ ((padded 5 c.val).toByteArray ++ ((padded 5 n).toByteArray ++ rest)) := by rw [← total]; rfl
  rw [frame,extend_slice p4,extend_array p3,extend_array p2,push_vec p1]
  simp only [bytes_append,padded_bytes pad,padded_bytes pad',count_,v_,bytes_cons,bytes_nil,ByteArray.append_empty,ByteArray.append_assoc,of.id]

#print axioms push_plain
#print axioms push_counted

end RoomWrite
