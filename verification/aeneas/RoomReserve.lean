import RoomWrite

/-! **An image to which Bald adds room holds the same module.** -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_room LinkBytes RoomRead RoomWrite
open CoreLink (At Reads padded Codec putAll)
open WasmLink.Tables (Frame file IsRoom Like IsEmpty Roomed Roomier decode)
namespace RoomReserve

/-- These frames can take the place of `f`. -/
def Takes (bare : Bool) (f : Frame) (gs : List Frame) : Prop :=
  ∀ fs rest, Roomed bare fs rest → Roomed bare (f::fs) (gs++rest)

theorem index_back {image v : Slice Std.U8} {a b : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) image ⟨a,b⟩ = ok v) :
    bytes v.val = (bytes image.val).extract a.val b.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases same h
    apply ByteArray.ext
    simp [bytes,List.slice,List.extract_eq_take_drop,List.map_take,List.map_drop,ByteArray.data_extract]
  · simp at h

theorem empty_is : IsEmpty (Frame.wide 11 (padded 5 0).toByteArray) := by
  refine ⟨rfl,Frame.wide_good (by decide +kernel),?_⟩
  have short : WasmLink.Tables.dataSection.get (CoreLink.putUnsigned 0 ++ .empty) = .ok #[] :=
    WasmLink.Tables.dataSection.exact #[] (by decide +kernel)
  have long : Reads Codec.u32.get (padded 5 0).toByteArray 0 := fun b p a =>
    (CoreLink.getUnsigned_iff 32 (by decide) b p 0 _).mpr ⟨by decide,5,by decide,by decide,by simp,by decide,Frame.spelled_at a⟩
  have := WasmLink.Tables.data_recounted (CoreLink.reads_unsigned 32 0 (by decide)) long short
  simpa [Frame.wide] using this

theorem grow_exact {out w : alloc.vec.Vec Std.U8} {image : Slice Std.U8} {s : bald_wasm_room.Section} {bare : Bool} {f : Frame}
    (of : Of image s f) (good : f.Good) (data : f.id = 11 → ∃ ds, WasmLink.Tables.dataSection.get f.contents = .ok ds)
    (run : grow out image s bare = ok (.Ok (),w)) :
    ∃ gs, bytes w.val = bytes out.val ++ putAll Frame.bytes gs ∧ Takes bare f gs := by
  have id := of.id
  have done {a b : alloc.vec.Vec Std.U8} (h : ok ((.Ok () : core.result.Result Unit bald_failure.Failure),a) = ok (.Ok (),b)) : a = b := by simpa using h
  -- The section as it is.
  have copied {v : Slice Std.U8} {u : alloc.vec.Vec Std.U8} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      image ⟨s.start,s.end⟩ = ok v) (e : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out v = ok u) (not : f.id ≠ 10) :
      ∃ gs, bytes u.val = bytes out.val ++ putAll Frame.bytes gs ∧ Takes bare f gs := by
    refine ⟨[f],?_,fun fs rest h => .keep ⟨rfl,good,.inl rfl⟩ (fun e => absurd e not) h⟩
    rw [extend_slice e,bytes_append,index_back h,of.all,of.whole.extract]
    simp
  -- The section with a size of five bytes, and room.
  have grown {n : Std.Usize} {u v : alloc.vec.Vec Std.U8} (a : ∃ g, Like f g ∧ bytes u.val = bytes out.val ++ g.bytes)
      (b : push_room u n = ok (.Ok (),v)) (not : f.id = 10 → bare = false) :
      ∃ gs, bytes v.val = bytes out.val ++ putAll Frame.bytes gs ∧ Takes bare f gs := by
    obtain ⟨g,like,e⟩ := a
    obtain ⟨r,is,e'⟩ := push_room_exact b
    refine ⟨[g,r],by rw [e',e]; simp [ByteArray.append_assoc],fun fs rest h => .keep like not (.room is h)⟩
  unfold grow at run
  split at run
  · rename_i ten
    have ten : f.id = 10 := by rw [← id,ten]; rfl
    obtain ⟨⟨o,u⟩,plain,run⟩ := bind_ok.mp run
    went o as x from run
    have plain := push_plain of plain
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨o,v⟩,room_,run⟩ := bind_ok.mp run
    went o as x from run
    cases bare with
    | false =>
      cases done run
      exact grown plain room_ fun _ => rfl
    | true =>
      simp only [ite_true] at run
      obtain ⟨a1,p1,run⟩ := bind_ok.mp run
      obtain ⟨a,pad,run⟩ := bind_ok.mp run
      obtain ⟨a2,p2,run⟩ := bind_ok.mp run
      obtain ⟨b,pad',run⟩ := bind_ok.mp run
      obtain ⟨a3,p3,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨⟨o,y⟩,room',run⟩ := bind_ok.mp run
      went o as x from run
      cases done run
      obtain ⟨g,like,e⟩ := plain
      obtain ⟨r,is,e'⟩ := push_room_exact room_
      obtain ⟨r',is',e''⟩ := push_room_exact room'
      refine ⟨[g,r,Frame.wide 11 (padded 5 0).toByteArray,r'],?_,fun fs rest h => .code rfl ten like is empty_is (.room is' h)⟩
      have frame : (Frame.wide 11 (padded 5 0).toByteArray).bytes =
          CoreLink.single 11 ++ ((padded 5 5).toByteArray ++ (padded 5 0).toByteArray) := rfl
      rw [e'',extend_array p3,extend_array p2,push_vec p1]
      simp only [bytes_append,padded_bytes pad,padded_bytes pad',e',e,bytes_cons,bytes_nil,CoreLink.putAll_cons,CoreLink.putAll_nil,frame,
        ByteArray.append_empty,ByteArray.append_assoc]
      rfl
  · rename_i eleven
    have eleven : f.id = 11 := by rw [← id,eleven]; rfl
    obtain ⟨ds,data⟩ := data eleven
    obtain ⟨⟨o,u⟩,counted,run⟩ := bind_ok.mp run
    went o as x from run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨o,v⟩,room_,run⟩ := bind_ok.mp run
    went o as x from run
    cases done run
    exact grown (push_counted of eleven data counted) room_ fun e => by simp [eleven] at e
  · rename_i zero
    have zero : f.id = 0 := by rw [← id,zero]; rfl
    have not : f.id ≠ 10 := by simp [zero]
    obtain ⟨o,named,run⟩ := bind_ok.mp run
    ask o as x from run
    obtain ⟨label,at_⟩ := x
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨kind,_,run⟩ := bind_ok.mp run
    cases kind with
    | none =>
      obtain ⟨v,cut,run⟩ := bind_ok.mp run
      obtain ⟨u,put,run⟩ := bind_ok.mp run
      cases done run
      exact copied cut put not
    | some kind =>
      obtain ⟨⟨o,u⟩,plain,run⟩ := bind_ok.mp run
      went o as x from run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨⟨o,v⟩,room_,run⟩ := bind_ok.mp run
      went o as x from run
      cases done run
      exact grown (push_plain of plain) room_ fun e => absurd e not
  · rename_i other _ _
    obtain ⟨v,cut,run⟩ := bind_ok.mp run
    obtain ⟨u,put,run⟩ := bind_ok.mp run
    cases done run
    refine copied cut put fun e => other ?_
    apply UScalar.eq_equiv_bv_eq _ _ |>.mpr
    exact congrArg UInt8.toBitVec (id.trans e)

#print axioms grow_exact

/-! ## The loop -/

/-- What is known of a frame before the loop reaches it. -/
structure Known (image : Slice Std.U8) (s : bald_wasm_room.Section) (f : Frame) : Prop where
  of : Of image s f
  good : f.Good
  data : f.id = 11 → ∃ ds, WasmLink.Tables.dataSection.get f.contents = .ok ds

theorem tested {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r} (h : (if c then a else b) = ok r) :
    (c ∧ a = ok r) ∨ (¬c ∧ b = ok r) := by
  split at h
  · exact .inl ⟨‹_›,h⟩
  · exact .inr ⟨‹_›,h⟩

theorem next_back {T : Type} {it it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} {o : Option (Std.Usize × T)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it = ok (o,it')) :
    o.map (·.2) = it.iter.slice.val[it.iter.i]? ∧ (o.isSome → it'.iter = ⟨it.iter.slice,it.iter.i+1⟩) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨a,i⟩,step,h⟩ := bind_ok.mp h
  simp only [core.slice.iter.IteratorSliceIter.next] at step
  split at step
  · rename_i lt
    cases same step
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h
    have lt : it.iter.i < it.iter.slice.val.length := by simpa using lt
    exact ⟨by simp [lt]; rfl,fun _ => rfl⟩
  · rename_i ge
    cases same step
    cases same h
    have ge : ¬ it.iter.i < it.iter.slice.val.length := by simpa using ge
    exact ⟨by simp [ge],fun h => by simp at h⟩

theorem loop_exact {image : Slice Std.U8} {code pre : Std.Usize} {bare : Bool} {w : alloc.vec.Vec Std.U8} :
    ∀ {xs : List bald_wasm_room.Section} {fs : List Frame}, List.Forall₂ (Known image) xs fs →
    ∀ {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter bald_wasm_room.Section)} {out : alloc.vec.Vec Std.U8},
    it.iter.slice.val.drop it.iter.i = xs → reserve_loop it image code out pre bare = ok (some w) →
    ∃ gs, bytes w.val = bytes out.val ++ putAll Frame.bytes gs ∧ Roomed bare fs gs := by
  intro xs fs known
  induction known with
  | nil =>
    intro it out rest run
    unfold reserve_loop at run
    rw [loop.eq_def] at run
    obtain ⟨c,body,run⟩ := bind_ok.mp run
    have body : reserve_loop.body image code pre bare it out = ok c := body
    unfold reserve_loop.body at body
    obtain ⟨⟨o,it'⟩,step,body⟩ := bind_ok.mp body
    have at_ := (next_back step).1
    rw [← List.head?_drop,rest] at at_
    cases o with
    | some => simp at at_
    | none =>
      obtain ⟨_,_,body⟩ := bind_ok.mp body
      obtain ⟨o,_,body⟩ := bind_ok.mp body
      cases o with
      | none =>
        simp [core.option.Try.branch] at body
        subst body
        cases same run
      | some =>
        simp [core.option.Try.branch] at body
        subst body
        cases same run
        exact ⟨[],by simp,.done⟩
  | @cons s f xs fs known _ ih =>
    intro it out rest run
    unfold reserve_loop at run
    rw [loop.eq_def] at run
    obtain ⟨c,body,run⟩ := bind_ok.mp run
    have body : reserve_loop.body image code pre bare it out = ok c := body
    unfold reserve_loop.body at body
    obtain ⟨⟨o,it'⟩,step,body⟩ := bind_ok.mp body
    obtain ⟨at_,moved⟩ := next_back step
    rw [← List.head?_drop,rest] at at_
    cases o with
    | none => simp at at_
    | some x =>
      obtain ⟨i,s'⟩ := x
      obtain rfl : s' = s := by simpa using at_
      have moved := moved rfl
      have rest' : it'.iter.slice.val.drop it'.iter.i = xs := by
        rw [moved,← List.drop_drop,rest]; rfl
      -- What follows the room before the code.
      have after {u : alloc.vec.Vec Std.U8} (body : (do
          let (r, out1) ← grow u image s' bare
          let o1 ← core.result.Result.ok r
          let cf ← core.option.Try.branch o1
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (it', out1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let o2 ← core.option.FromResidual.from_residual (alloc.vec.Vec Std.U8) residual
            ok (done o2)) = ok c) :
          ∃ gs, bytes w.val = bytes u.val ++ putAll Frame.bytes gs ∧ Roomed bare (f::fs) gs := by
        obtain ⟨⟨o,v⟩,grew,body⟩ := bind_ok.mp body
        cases o with
        | Err =>
          simp [core.result.Result.ok,core.option.Try.branch] at body
          subst body
          cases same run
        | Ok =>
          simp [core.result.Result.ok,core.option.Try.branch] at body
          subst body
          obtain ⟨g1,e1,takes⟩ := grow_exact known.of known.good known.data grew
          obtain ⟨g2,e2,roomed⟩ := ih rest' run
          refine ⟨g1++g2,?_,takes _ _ roomed⟩
          rw [e2,e1]
          have : ∀ (a b : List Frame), putAll Frame.bytes (a++b) = putAll Frame.bytes a ++ putAll Frame.bytes b := by
            intro a b
            induction a with
            | nil => simp
            | cons x a ih => simp [ih,ByteArray.append_assoc]
          rw [this,ByteArray.append_assoc]
      rcases tested (c := i = code) body with ⟨_,body⟩ | ⟨_,body⟩
      · obtain ⟨_,_,body⟩ := bind_ok.mp body
        obtain ⟨⟨o,u⟩,room_,body⟩ := bind_ok.mp body
        cases o with
        | Err =>
          simp [core.result.Result.ok,core.option.Try.branch] at body
          subst body
          cases same run
        | Ok =>
          obtain ⟨_,go,body⟩ := bind_ok.mp body
          cases same go
          obtain ⟨_,go,body⟩ := bind_ok.mp body
          cases same go
          obtain ⟨r,is,e⟩ := push_room_exact room_
          obtain ⟨gs,e',roomed⟩ := after body
          exact ⟨r::gs,by rw [e',e]; simp [ByteArray.append_assoc],.room is roomed⟩
      · exact after body

#print axioms loop_exact

/-! ## The whole image -/

private theorem known_places {image : Slice Std.U8} (small : image.val.length < 2^31) : ∀ {fs : List Frame} {xs : List bald_wasm_room.Section} {p : Nat},
    (∀ f ∈ fs, f.Good) → (∀ f ∈ fs, f.id = 11 → ∃ ds, WasmLink.Tables.dataSection.get f.contents = .ok ds) →
    At (bytes image.val) p (putAll Frame.bytes fs) → xs.map seen = places p fs → List.Forall₂ (Known image) xs fs
  | [], xs, _, _, _, _, h => by
    cases xs with
    | nil => exact .nil
    | cons => simp [places] at h
  | f :: fs, xs, p, good, data, at_, h => by
    cases xs with
    | nil => simp [places] at h
    | cons x xs =>
      simp only [List.map_cons,places,List.cons.injEq,seen,Prod.mk.injEq] at h
      obtain ⟨⟨id,start,payload,stop⟩,h⟩ := h
      rw [CoreLink.putAll_cons] at at_
      have size : f.bytes.size = 1+f.size.size+f.contents.size := by
        simp only [Frame.bytes,ByteArray.size_append,CoreLink.size_single]; omega
      have inner := at_.left.right.right
      refine .cons ⟨⟨id,?_,by omega,by rw [start]; exact at_.left,by omega,small⟩,good f (.head _),data f (.head _)⟩
        (known_places small (fun f m => good f (.tail _ m)) (fun f m => data f (.tail _ m)) at_.right h)
      rw [payload]
      simpa using inner

private theorem size_usize : UScalar.size .Usize = Std.Usize.max + 1 := by
  have := Nat.two_pow_pos System.Platform.numBits
  simp only [UScalar.size,Std.Usize.max,UScalarTy.numBits,Std.Usize.numBits]; omega

private theorem known_mem {image : Slice Std.U8} {xs : List bald_wasm_room.Section} {fs : List Frame} (h : List.Forall₂ (Known image) xs fs)
    {f : Frame} (mem : f ∈ fs) : ∃ s ∈ xs,Known image s f := by
  induction h with
  | nil => cases mem
  | cons k _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,.head _,k⟩
    · obtain ⟨s,ms,k⟩ := ih mem
      exact ⟨s,.tail _ ms,k⟩

private theorem large {n} (h : LARGE = ok n) : n.val = 2^29 := by
  unfold LARGE at h
  obtain ⟨m,run,e,_⟩ := Straight.result (UScalar.ShiftLeft_IScalar_spec 512#usize 20#i32 (UScalar.size .Usize) (by decide)
    (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,Std.Usize.numBits,h]) rfl)
  have : m = n := by
    have both := OverflowMode.leftSize run
    first | exact same (run.symm.trans h) | exact both.2.symm.trans (same h)
  subst this
  rw [e,Nat.mod_eq_of_lt]
  · decide
  · have : (2:Nat)^32 ≤ UScalar.size .Usize := by
      have := size_usize
      scalar_tac
    exact Nat.lt_of_lt_of_le (by decide) this

/-- **Room keeps the module.** If Bald adds room to an image of a module, the result decodes to the same module, but for custom
sections named `bald.room`, and each function's body is where it was in its section. -/
theorem reserve_exact {image : Slice Std.U8} {w : alloc.vec.Vec Std.U8} {m : WasmLink.Module} (read : decode (bytes image.val) = .ok m)
    (run : reserve image = ok (some w)) :
    ∃ more, decode (bytes w.val) = .ok {m with customs := more.toArray} ∧ Roomier m.customs.toList more ∧
      ∀ joins p, WasmLink.Meaning.Located (bytes image.val) m joins p →
        WasmLink.Meaning.Located (bytes w.val) {m with customs := more.toArray} joins p := by
  obtain ⟨fs,good,is⟩ := WasmLink.Tables.file_of_decode read
  rw [is] at read
  obtain ⟨_,holds⟩ := WasmLink.Tables.of_decode_file good read
  unfold reserve at run
  obtain ⟨n,big,run⟩ := bind_ok.mp run
  have big := large big
  split at run
  · cases same run
  rename_i less
  have small : image.val.length < 2^31 := by
    have : ¬ (Slice.len image).val ≥ n.val := less
    simp at this
    omega
  obtain ⟨o,ran,run⟩ := bind_ok.mp run
  cases o with
  | none => simp [core.option.Try.branch] at run
  | some ss =>
    obtain ⟨_,go,run⟩ := bind_ok.mp run
    cases same go
    have places_ := sections_exact good is ran
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨b,_⟩,_,run⟩ := bind_ok.mp run
    cases b with
    | true => cases same run
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨⟨o,_⟩,_,run⟩ := bind_ok.mp run
      cases o with
      | none => simp at run
      | some code =>
        obtain ⟨_,go,run⟩ := bind_ok.mp run
        cases same go
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨head,cut,run⟩ := bind_ok.mp run
        obtain ⟨out,put,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨pre,_,run⟩ := bind_ok.mp run
        obtain ⟨it,start,run⟩ := bind_ok.mp run
        cases same start
        rw [core.slice.iter.IteratorSliceIter.any_eq _ () (fun s => decide (s.id = 11#u8)) (fun _ => rfl)] at run
        simp only [Std.bind_ok] at run
        obtain ⟨it,start,run⟩ := bind_ok.mp run
        cases same start
        obtain ⟨it,start,run⟩ := bind_ok.mp run
        cases same start
        have bytes_ : bytes out.val = WasmLink.Tables.header := by
          have e : bytes head.val = (bytes image.val).extract 0 8 := by
            simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
            split at cut
            · cases same cut
              apply ByteArray.ext
              simp [bytes,List.slice,List.extract_eq_take_drop,List.map_take]
            · simp at cut
          rw [extend_slice put,bytes_append,e,is,file,show (8 : Nat) = WasmLink.Tables.header.size from rfl,
            ByteArray.extract_append_eq_left rfl]
          simp [alloc.vec.Vec.with_capacity]
        have there : At (bytes image.val) 8 (putAll Frame.bytes fs) := by
          rw [is]; exact ⟨WasmLink.Tables.header,.empty,by simp [file],rfl⟩
        have known := known_places small good (fun f mem id => ⟨m.data,holds.of_data mem id⟩) there places_
        have deref_ : (alloc.vec.Vec.deref ss).val = ss.val := by simp [alloc.vec.Vec.deref]
        obtain ⟨gs,e,roomed⟩ := loop_exact known (by simp [deref_]) run
        rw [deref_] at roomed
        have e : bytes w.val = file gs := by rw [e,bytes_]; rfl
        have none_ : ∀ f ∈ fs,decide (¬ (List.drop 0 ss.val).any (fun s => decide (s.id = 11#u8)) = true) = true → f.id ≠ 11 := by
          intro f mem no eleven
          simp only [List.drop_zero,decide_eq_true_eq,List.any_eq_true,not_exists,not_and] at no
          obtain ⟨s,ms,k⟩ := known_mem known mem
          refine no s ms (UScalar.eq_equiv_bv_eq _ _ |>.mpr ?_)
          exact congrArg UInt8.toBitVec (k.of.id.trans eleven)
        obtain ⟨more,read',roomier⟩ := WasmLink.Tables.decode_roomed roomed (fun b f mem => none_ f mem b) good read
        refine ⟨more,by rw [e]; exact read',roomier,fun joins p located => ?_⟩
        rw [e]
        rw [is] at located
        exact WasmLink.Tables.located_roomed roomed good read' located

#print axioms reserve_exact

end RoomReserve
