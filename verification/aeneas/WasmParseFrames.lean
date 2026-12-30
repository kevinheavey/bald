import WasmParseSections

/-! The sections of a file. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink.Tables (Part)
namespace WasmParse
set_option linter.unusedSimpArgs false

/-- The ids and contents of these sections, in order. -/
def Framed (ids : alloc.vec.Vec Std.U8) (bodies : alloc.vec.Vec (Slice Std.U8)) (parts : List WasmLink.Tables.Part) : Prop :=
  ids.val.map raw = parts.map (·.1) ∧ bodies.val.map (fun b => bytes b.val) = parts.map (·.2)

theorem Framed.push {ids ids' : alloc.vec.Vec Std.U8} {bodies bodies' : alloc.vec.Vec (Slice Std.U8)} {parts : List WasmLink.Tables.Part}
    (h : Framed ids bodies parts) {id : Std.U8} {body : Slice Std.U8} (a : ids'.val = ids.val ++ [id]) (b : bodies'.val = bodies.val ++ [body]) :
    Framed ids' bodies' (parts ++ [(raw id,bytes body.val)]) := by
  constructor
  · rw [a,List.map_append,List.map_append,h.1]; rfl
  · rw [b,List.map_append,List.map_append,h.2]; rfl

abbrev FrameState := Slice Std.U8 × Std.Usize × alloc.vec.Vec Std.U8 × alloc.vec.Vec (Slice Std.U8) × Std.Array Bool 256#usize

/-- An id that must be new. -/
macro "once" keep:ident seen:ident get_:ident set_:ident was:ident : tactic => `(tactic| (
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass $get_ _)
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  cases $was:ident with
  | true =>
    exact Meets.stop ⟨_,(ite_eq_left rfl).trans ((Straight.pass (x := toStr _) rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans
      ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))))))),_,rfl⟩
  | false =>
    refine Meets.as ?_ (ite_eq_right (by decide))
    refine Meets.as ?_ (Straight.pass rfl _)
    exact ($keep $seen).as (Straight.pass $set_ _)))

/-- Bald keeps the section at `r` and goes on after it, or refuses. -/
theorem frame_read (file : Bool) (r : Reader) (ids : alloc.vec.Vec Std.U8) (bodies : alloc.vec.Vec (Slice Std.U8)) (seen : Std.Array Bool 256#usize)
    (more : r.pos.val ≠ r.bytes.val.length) (few : ids.val.length < Std.Usize.max) (few' : bodies.val.length < Std.Usize.max) :
    Meets r (Codec.pair .byte .blob).get
      (fun x r' w => ∃ ids' bodies' seen' id body, x = ControlFlow.cont (r'.bytes,r'.pos,ids',bodies',seen') ∧ ids'.val = ids.val ++ [id] ∧
        bodies'.val = bodies.val ++ [body] ∧ w = (raw id,bytes body.val))
      (fun x => ∃ e, x = ControlFlow.done (.Err e)) (bald_wasm_object_sections.split_loop.body file r.bytes r.pos ids bodies seen) := by
  have going : bald_wasm_binary.binary.Reader.done r = ok false := by
    unfold bald_wasm_binary.binary.Reader.done
    have : r.pos ≠ Slice.len r.bytes := fun e => more (by rw [e]; simp)
    simp [this]
  unfold bald_wasm_object_sections.split_loop.body
  refine Meets.as ?_ (Straight.pass going _)
  change Meets r (Get.byte >>= fun a => Codec.blob.get >>= fun b => Pure.pure (a,b)) _ _ _
  refine Meets.bind (byte_reads r).meets ?_ (fun e s => ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl⟩)
  intro id r1 _ same1 is1
  subst is1
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  refine Meets.bind (blob_reads r1).meets ?_ (fun e s => ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl⟩)
  intro body r2 _ same2 is2
  subst is2
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  obtain ⟨ids',push,a⟩ := pushes ids id few
  obtain ⟨bodies',push',b⟩ := pushes bodies body few'
  obtain ⟨known,test⟩ : ∃ known, (if file = true then ok (decide (id < 14#u8)) else ok true : Result Bool) = ok known := by cases file <;> exact ⟨_,rfl⟩
  refine Meets.as ?_ (Straight.pass test _)
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  cases known with
  | false => exact Meets.stop ⟨_,(ite_eq_left rfl).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))),_,rfl⟩
  | true =>
  refine Meets.as ?_ (ite_eq_right (by decide))
  have index : (UScalar.cast .Usize id).val < 256 := by simp; scalar_tac
  obtain ⟨was,get_,-⟩ := Straight.result (Array.index_usize_spec seen (UScalar.cast .Usize id) (by simp; scalar_tac))
  obtain ⟨seen',set_,-⟩ := Straight.result (Array.update_spec seen (UScalar.cast .Usize id) true (by simp; scalar_tac))
  have keep (seen'' : Std.Array Bool 256#usize) : Meets r2 (Pure.pure (raw id,bytes body.val))
      (fun x r' w => ∃ ids' bodies' seen' id body, x = ControlFlow.cont (r'.bytes,r'.pos,ids',bodies',seen') ∧ ids'.val = ids.val ++ [id] ∧
        bodies'.val = bodies.val ++ [body] ∧ w = (raw id,bytes body.val))
      (fun x => ∃ e, x = ControlFlow.done (.Err e)) (do
        let v2 ← alloc.vec.Vec.push ids id
        let v3 ← alloc.vec.Vec.push bodies body
        ok (ControlFlow.cont (r2.bytes,r2.pos,v2,v3,seen'') : ControlFlow FrameState (core.result.Result bald_wasm_object_sections.Frames anyhow.Error))) :=
    (Meets.pure ⟨ids',bodies',seen'',id,body,rfl,a,b,rfl⟩).as ((Straight.pass push _).trans (Straight.pass push' _))
  cases file with
  | true =>
    refine Meets.as ?_ (ite_eq_left rfl)
    by_cases zero : id = 0#u8
    · exact (keep seen).as (ite_eq_right (by simp [zero]))
    · refine Meets.as ?_ (ite_eq_left (by simpa using zero))
      once keep seen' get_ set_ was
  | false =>
    refine Meets.as ?_ (ite_eq_right (by decide))
    once keep seen' get_ set_ was

/-- Bald splits these bytes as the Lean linker does. -/
theorem split_read (file : Bool) (b : Slice Std.U8) {parts : Array WasmLink.Tables.Part} (h : WasmLink.Tables.frames.get (bytes b.val) = .ok parts) :
    ∃ x, bald_wasm_object_sections.split b file = ok x ∧ ((∃ f, x = .Ok f ∧ Framed f.ids f.bodies parts.toList) ∨ ∃ e, x = .Err e) := by
  have go (n : Nat) : ∀ (found : Array WasmLink.Tables.Part) (r : Reader) (ids : alloc.vec.Vec Std.U8) (bodies : alloc.vec.Vec (Slice Std.U8))
      (seen : Std.Array Bool 256#usize) w q, Framed ids bodies found.toList → found.size ≤ r.pos.val → r.pos.val ≤ r.bytes.val.length →
      Get.fill (Codec.pair .byte .blob).get n found (input r) r.pos.val = .ok (w,q) →
      ∃ x, bald_wasm_object_sections.split_loop file r.bytes r.pos ids bodies seen = ok x ∧ ((∃ f, x = .Ok f ∧ Framed f.ids f.bodies w.toList) ∨ ∃ e, x = .Err e) := by
    have last (found : Array WasmLink.Tables.Part) (r : Reader) (ids : alloc.vec.Vec Std.U8) (bodies : alloc.vec.Vec (Slice Std.U8))
        (seen : Std.Array Bool 256#usize) (is : Framed ids bodies found.toList) (e : r.pos.val = r.bytes.val.length) :
        ∃ x, bald_wasm_object_sections.split_loop file r.bytes r.pos ids bodies seen = ok x ∧ ((∃ f, x = .Ok f ∧ Framed f.ids f.bodies found.toList) ∨ ∃ e, x = .Err e) := by
      have over : bald_wasm_binary.binary.Reader.done r = ok true := by
        unfold bald_wasm_binary.binary.Reader.done
        simp [Slice.len]
        apply UScalar.eq_of_val_eq
        rw [e]; simp
      have step : bald_wasm_object_sections.split_loop.body file r.bytes r.pos ids bodies seen = ok (.done (.Ok ⟨ids,bodies⟩)) := by
        unfold bald_wasm_object_sections.split_loop.body
        exact Straight.pass over _
      refine ⟨_,?_,.inl ⟨⟨ids,bodies⟩,rfl,is⟩⟩
      unfold bald_wasm_object_sections.split_loop
      rw [loop.eq_def]
      exact Straight.pass step _
    induction n with
    | zero =>
      intro found r ids bodies seen w q is _ _ got
      unfold Get.fill at got
      split at got <;> cases got
      rename_i e
      exact last _ r ids bodies seen is (by rw [e,size_input])
    | succ n ih =>
      intro found r ids bodies seen w q is few inside got
      unfold Get.fill at got
      split at got
      · cases got
        rename_i e
        exact last _ r ids bodies seen is (by rw [e,size_input])
      rename_i ne
      rw [size_input] at ne
      obtain ⟨part,p,one,rest⟩ := WasmLink.Parse.get_bind.1 got
      have len := congrArg List.length is.1
      have len' := congrArg List.length is.2
      simp only [List.length_map,Array.length_toList] at len len'
      have room := r.bytes.property
      obtain ⟨x,run,⟨r',same,at_,ids',bodies',seen',id,body,rfl,a,b',rfl⟩ | ⟨e,rfl⟩⟩ :=
        frame_read file r ids bodies seen ne (by omega) (by omega) part p one
      · obtain ⟨y,run',good⟩ := ih (found.push (raw id,bytes body.val)) r' ids' bodies' seen' w q
          (by simpa using is.push a b')
          (by
            obtain ⟨_,p1,h1,h2⟩ := WasmLink.Parse.get_bind.1 one
            obtain ⟨_,p2,h3,h4⟩ := WasmLink.Parse.get_bind.1 h2
            cases h4
            have := (byte_there h1).2
            have := WasmLink.Parse.blob_ends h3
            simp only [Array.size_push]; omega)
          (by
            obtain ⟨_,p1,h1,h2⟩ := WasmLink.Parse.get_bind.1 one
            obtain ⟨_,p2,h3,h4⟩ := WasmLink.Parse.get_bind.1 h2
            cases h4
            obtain ⟨_,p3,-,h5⟩ := WasmLink.Parse.get_bind.1 h3
            unfold Get.bytes at h5
            split at h5
            · rename_i fits
              have := congrArg Prod.snd (Except.ok.inj h5)
              rw [size_input] at fits
              rw [same]; simp only at this; omega
            · cases h5)
          (by rw [input,same,at_]; exact rest)
        refine ⟨y,?_,good⟩
        rw [← run']
        unfold bald_wasm_object_sections.split_loop
        rw [loop.eq_def]
        exact Straight.pass run _
      · refine ⟨_,?_,.inr ⟨e,rfl⟩⟩
        unfold bald_wasm_object_sections.split_loop
        rw [loop.eq_def]
        exact Straight.pass run _
  change (do let x ← Get.fill (Codec.pair .byte .blob).get (bytes b.val).size #[] (bytes b.val) 0; return x.1 : Except String _) = _ at h
  cases got : Get.fill (Codec.pair .byte .blob).get (bytes b.val).size #[] (bytes b.val) 0 with
  | error e => rw [got] at h; cases h
  | ok x =>
    rw [got] at h
    cases h
    have start : bald_wasm_object_sections.split b file = bald_wasm_object_sections.split_loop file b 0#usize (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (Array.repeat 256#usize false) :=
      (Straight.pass rfl _).trans rfl
    rw [start]
    exact go _ #[] ⟨b,0#usize⟩ (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) _ x.1 x.2 ⟨rfl,rfl⟩ (by simp) (by simp) got

/-- **Bald finds the sections of a file that the Lean linker finds**, unless it refuses. `b` comes after the header. -/
theorem frames_read (b : Slice Std.U8) {parts : Array WasmLink.Tables.Part} (h : WasmLink.Tables.frames.get (bytes b.val) = .ok parts) :
    ∃ x, bald_wasm_object_sections.frames b = ok x ∧ ((∃ f, x = .Ok f ∧ Framed f.ids f.bodies parts.toList) ∨ ∃ e, x = .Err e) := split_read true b h

/-- And the subsections of `linking`. -/
theorem subsections_read (b : Slice Std.U8) {parts : Array WasmLink.Tables.Part} (h : WasmLink.Tables.frames.get (bytes b.val) = .ok parts) :
    ∃ x, bald_wasm_object_sections.subsections b = ok x ∧ ((∃ f, x = .Ok f ∧ Framed f.ids f.bodies parts.toList) ∨ ∃ e, x = .Err e) := split_read false b h

theorem enumerate_next {T : Type} (s : Slice T) (i : Nat) (c : Std.Usize) (at_ : c.val = i) (lt : i < s.val.length) :
    ∃ c' : Std.Usize, c'.val = i+1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,i⟩,c⟩ =
      ok (some (c,s.val[i]),⟨⟨s,i+1⟩,c'⟩) := by
  have room := s.property
  obtain ⟨c',add,is⟩ := Straight.result (Std.Usize.add_spec (x := c) (y := 1#usize) (by scalar_tac))
  refine ⟨c',by rw [is,at_]; rfl,?_⟩
  have h : i < s.len.val := lt
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_left h,bind_ok,bind_tc_ok,add]
  rfl

theorem enumerate_end {T : Type} (s : Slice T) (i : Nat) (c : Std.Usize) (over : ¬ i < s.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,i⟩,c⟩ = ok (none,⟨⟨s,i⟩,c⟩) := by
  have h : ¬ i < s.len.val := over
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_right h,bind_ok,bind_tc_ok]
  rfl

/-- Bald finds the first section with an id. -/
theorem known_first {f : bald_wasm_object_sections.Frames} {parts : List WasmLink.Tables.Part} (h : Framed f.ids f.bodies parts) (id : Std.U8) :
    ∃ o, bald_wasm_object_sections.Frames.known f id = ok o ∧ o.map (fun b => bytes b.val) = parts.lookup (raw id) := by
  have len := congrArg List.length h.1
  have len' := congrArg List.length h.2
  simp only [List.length_map] at len len'
  have view : (alloc.vec.Vec.deref f.ids).val = f.ids.val := by simp [alloc.vec.Vec.deref]
  have go (n : Nat) : ∀ (i : Nat) (c : Std.Usize), c.val = i → i + n = parts.length →
      ∃ o, bald_wasm_object_sections.Frames.known_loop ⟨⟨f.ids.deref,i⟩,c⟩ f.bodies id = ok o ∧ o.map (fun b => bytes b.val) = (parts.drop i).lookup (raw id) := by
    induction n with
    | zero =>
      intro i c at_ e
      refine ⟨none,?_,by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
      unfold bald_wasm_object_sections.Frames.known_loop
      rw [loop.eq_def]
      have step : bald_wasm_object_sections.Frames.known_loop.body f.bodies id ⟨⟨f.ids.deref,i⟩,c⟩ = ok (.done none) :=
        Straight.pass (enumerate_end f.ids.deref i c (by rw [view]; omega)) _
      exact Straight.pass step _
    | succ n ih =>
      intro i c at_ e
      obtain ⟨c',at',next⟩ := enumerate_next f.ids.deref i c at_ (by rw [view]; omega)
      simp only [view] at next
      have here : raw (f.ids.val[i]'(by omega)) = parts[i].1 := by
        have := List.getElem_of_eq h.1 (i := i) (by simp; omega)
        simpa using this
      have body_ : bytes (f.bodies.val[i]'(by omega)).val = parts[i].2 := by
        have := List.getElem_of_eq h.2 (i := i) (by simp; omega)
        simpa using this
      rw [List.drop_eq_getElem_cons (by omega),List.lookup_cons]
      unfold bald_wasm_object_sections.Frames.known_loop
      rw [loop.eq_def]
      by_cases same : f.ids.val[i]'(by omega) = id
      · refine ⟨some (f.bodies.val[i]'(by omega)),?_,?_⟩
        · have step : bald_wasm_object_sections.Frames.known_loop.body f.bodies id ⟨⟨f.ids.deref,i⟩,c⟩ = ok (.done (some (f.bodies.val[i]'(by omega)))) := by
            refine (Straight.pass next _).trans ((ite_eq_left same).trans ?_)
            obtain ⟨b,get_,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec f.bodies c (by rw [at_]; simp; omega))
            have : b = f.bodies.val[i]'(by omega) := by rw [is]; simp [at_]
            rw [← this]
            exact Straight.pass get_ _
          exact Straight.pass step _
        · simp [← same,here,body_]
      · obtain ⟨o,run,is⟩ := ih (i+1) c' at' (by omega)
        refine ⟨o,?_,?_⟩
        · rw [← run]
          unfold bald_wasm_object_sections.Frames.known_loop
          have step : bald_wasm_object_sections.Frames.known_loop.body f.bodies id ⟨⟨f.ids.deref,i⟩,c⟩ = ok (.cont ⟨⟨f.ids.deref,i+1⟩,c'⟩) :=
            (Straight.pass next _).trans (ite_eq_right same)
          exact Straight.pass step _
        · rw [is]
          have : (raw id == parts[i].1) = false := by
            rw [← here]
            simpa using fun e => same (raw_inj e).symm
          simp [this]
  obtain ⟨o,run,is⟩ := go parts.length 0 0#usize rfl (by simp)
  exact ⟨o,by unfold bald_wasm_object_sections.Frames.known; exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans run),by simpa using is⟩

theorem tables_read (r : Reader) :
    Meets r WasmLink.Tables.tableType.vec.get (Gives fun v (ws : Array WasmLink.TableType) => List.Forall₂ TableHeld v.val ws.toList) Fails
      (bald_wasm_object_sections.tables r) := by
  unfold bald_wasm_object_sections.tables
  refine Meets.bind (g := Codec.u32.get) (f := fun n => WasmLink.Tables.tableType.get.many n #[]) (u32_reads r).meets ?_ (by quits)
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  refine vec_meets (fun x : Std.U32 => x.val) (small32 n) r1 ?_ ?_ 0#u32 rfl _ (by simp)
  · intro lo r v lt room _
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    unfold bald_wasm_object_sections.tables_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.whole ?_
    gets (table_meets r) with a r2 wa same2 isa
    obtain ⟨v',push,pv⟩ := pushes v a room
    exact (Meets.pure ⟨j,v',_,rfl,jv,pv,isa⟩).as (Straight.pass push _)
  · intro lo r v h
    unfold bald_wasm_object_sections.tables_loop.body
    exact Straight.pass (next32_none lo n h) _

/-- An object has one memory at most. -/
theorem memory_read (r : Reader) :
    Meets r WasmLink.Tables.limits.vec.get (Gives fun v (ws : Array WasmLink.Limits) => ∃ w, ws = #[w] ∧ v = w.wide) Fails (bald_wasm_object_sections.memory r) := by
  unfold bald_wasm_object_sections.memory
  refine Meets.bind (g := Codec.u32.get) (f := fun n => WasmLink.Tables.limits.get.many n #[]) (u32_reads r).meets ?_ (by quits)
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  by_cases one : n = 1#u32
  · subst one
    refine Meets.weaken (memory_meets r1 _) fun w q read => ?_
    obtain ⟨l,p,first,last⟩ := WasmLink.Parse.get_bind.1 read
    cases last
    refine ⟨l,first,?_⟩
    rintro _ r' ⟨v,rfl,is⟩
    exact ⟨v,rfl,l,rfl,is⟩
  · simp only [one,decide_false,Bool.not_false,ite_true]
    exact Meets.stop ⟨_,(Straight.pass rfl _).trans (Straight.pass rfl _),_,_,rfl⟩

#print axioms frames_read
#print axioms known_first
#print axioms tables_read
#print axioms memory_read
end WasmParse
