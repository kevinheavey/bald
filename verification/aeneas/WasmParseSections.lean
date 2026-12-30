import WasmParseTypes
import WasmLinkParseSections

/-! Function bodies and data segments, with their places in the section. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink.Parse (located located_ok)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem bytes_moves {n : Nat} {b w : ByteArray} {p q : Nat} (h : Get.bytes n b p = .ok (w,q)) : q = p+n := by
  unfold Get.bytes at h
  split at h <;> cases h
  rfl

/-- A chunk as it is made. -/
def Fresh (c : Part) (start : Nat) (w : ByteArray) : Prop :=
  c = { bytes := c.bytes, start := c.start, alignment_and_flags := 0#u8, retain := false, relocs := { start := 0#usize, «end» := 0#usize },
        grouped := false, discarded := false, tls := false } ∧ c.start.val = start ∧ bytes c.bytes.val = w

theorem item_meets (r : Reader) (short : r.bytes.val.length < 2^32) :
    Meets r (located Codec.blob.get id) (Gives fun c w => Fresh c w.1 w.2) Fails (bald_wasm_object_sections.item r) := by
  unfold bald_wasm_object_sections.item
  refine Meets.weaken' (g := do
    let n ← Codec.u32.get
    let w ← Get.bytes n
    return (n,w)) (good := fun x r' w => ∃ c, x = (.Ok c,r') ∧ r'.pos.val = c.start.val + w.1 ∧ w.2.size = w.1 ∧ Fresh c c.start.val w.2) ?_ ?_
  · refine Meets.then (count_meets r) ?_ (by rintro _ ⟨e,s,rfl⟩; revert e s; quits)
    rintro _ r1 _ same ⟨n,rfl,rfl,stop⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass rfl _)
    have at_ : (UScalar.cast .U32 r1.pos).val = r1.pos.val := u32_cast _ (by rw [same] at stop; simp at stop; omega)
    rw [← index_val n]
    refine Meets.then (take_reads r1 (UScalar.cast .Usize n)).read.meets ?_ (by rintro _ ⟨e,s,rfl⟩; revert e s; quits)
    rintro _ r2 w same2 ⟨⟨v,rfl,vw,len⟩,read⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    have made : bald_wasm_object.object.Chunk.new v (UScalar.cast .U32 r1.pos) =
        ok ⟨v,UScalar.cast .U32 r1.pos,0#u8,false,{ start := 0#usize, «end» := 0#usize },false,false,false⟩ := Straight.pass rfl _
    refine (Meets.pure ?_).as (Straight.pass made _)
    refine ⟨_,rfl,?_,by rw [← vw]; simp [len],rfl,rfl,vw⟩
    rw [bytes_moves read,at_]
  · intro w q read
    obtain ⟨start,w⟩ := w
    obtain ⟨read2,rfl⟩ := located_ok read
    obtain ⟨n,q1,h1,h2⟩ := WasmLink.Parse.get_bind.1 read2
    refine ⟨(n,w),WasmLink.Parse.get_bind.2 ⟨n,q1,h1,WasmLink.Parse.get_bind.2 ⟨w,q,h2,rfl⟩⟩,?_⟩
    rintro _ r' at_ ⟨c,rfl,pos,size,fresh,-,is⟩
    refine ⟨c,rfl,fresh,?_,is⟩
    simp only [id] at size ⊢
    omega

/-! ## Bodies -/

theorem body_total (l : Slice Std.U8) : Returns (bald_wasm_object_sections.check_body l) := by
  have count (r : Reader) : ∃ x r', bald_wasm_binary.binary.Reader.u32 r = ok (x,r') := by
    obtain ⟨⟨x,r'⟩,run,-⟩ := u32_reads r; exact ⟨x,r',run⟩
  have value (r : Reader) : ∃ x r', bald_wasm_value_types.read_value r = ok (x,r') := by
    obtain ⟨⟨x,r'⟩,run,-⟩ := value_reads r; exact ⟨x,r',run⟩
  unfold bald_wasm_object_sections.check_body
  refine Returns.as ?_ (Straight.pass rfl _)
  obtain ⟨x,r1,run⟩ := count ⟨l,0#usize⟩
  refine Returns.as ?_ (Straight.pass run _)
  cases x with
  | Err e => exact Returns.as (.ok _) ((Straight.pass rfl _).trans (passed e))
  | Ok n =>
  refine Returns.as ?_ (Straight.pass rfl _)
  dsimp only
  unfold bald_wasm_object_sections.check_body_loop
  have loop_ (m : Nat) : ∀ (lo : Std.U32) (r : Reader), lo.val + m = n.val →
      Returns (loop (fun (iter1,r1) => bald_wasm_object_sections.check_body_loop.body iter1 r1) (⟨lo,n⟩,r)) := by
    induction m with
    | zero =>
      intro lo r left
      rw [loop.eq_def]
      have : bald_wasm_object_sections.check_body_loop.body ⟨lo,n⟩ r = ok (.done (.Ok ())) := Straight.pass (next32_none lo n (by omega)) _
      exact Returns.as (.ok _) (Straight.pass this _)
    | succ m ih =>
      intro lo r left
      rw [loop.eq_def]
      obtain ⟨j,next,jv⟩ := next32_some lo n (by omega)
      have step : (∃ r', bald_wasm_object_sections.check_body_loop.body ⟨lo,n⟩ r = ok (.cont (⟨j,n⟩,r'))) ∨ ∃ y, bald_wasm_object_sections.check_body_loop.body ⟨lo,n⟩ r = ok (.done y) := by
        unfold bald_wasm_object_sections.check_body_loop.body
        obtain ⟨x,r1,run1⟩ := count r
        cases x with
        | Err e =>
          exact .inr ⟨_,(Straight.pass next _).trans ((Straight.pass run1 _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)))⟩
        | Ok v =>
          obtain ⟨y,r2,run2⟩ := value r1
          cases y with
          | Err e =>
            exact .inr ⟨_,(Straight.pass next _).trans ((Straight.pass run1 _).trans ((Straight.pass rfl _).trans ((Straight.pass run2 _).trans
              ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)))))⟩
          | Ok w =>
            exact .inl ⟨r2,(Straight.pass next _).trans ((Straight.pass run1 _).trans ((Straight.pass rfl _).trans ((Straight.pass run2 _).trans
              ((Straight.pass rfl _).trans rfl))))⟩
      rcases step with ⟨r',run⟩ | ⟨y,run⟩
      · exact Returns.as (ih j r' (by omega)) (Straight.pass run _)
      · exact Returns.as (.ok _) (Straight.pass run _)
  exact loop_ n.val 0#u32 r1 (by simp)

/-- **The bodies of the functions**, and where they start. -/
theorem bodies_read (r : Reader) (short : r.bytes.val.length < 2^32) :
    Meets r (WasmLink.vec (located Codec.blob.get id))
      (Gives fun v (ws : Array (Nat × ByteArray)) => List.Forall₂ (fun c w => Fresh c w.1 w.2) v.val ws.toList) Fails (bald_wasm_object_sections.bodies r) := by
  unfold bald_wasm_object_sections.bodies
  refine Meets.then (g := Codec.u32.get) (f := fun n => (located Codec.blob.get id).many n #[]) (count_meets r) ?_ (by rintro _ ⟨e,s,rfl⟩; revert e s; quits)
  rintro _ r1 _ same ⟨n,rfl,rfl,stop⟩
  obtain ⟨a,sub,wsub,-⟩ := Straight.minusSize _ _ stop
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass rfl _)
  first
    | refine Meets.as ?_ (Straight.pass sub _)
    | refine Meets.as ?_ (Straight.pass (congrArg ok wsub) _)
  refine Meets.as ?_ (Straight.pass rfl _)
  rw [← index_val n]
  refine vec_meets (fun x : Std.Usize => x.val) (by have := (UScalar.cast .Usize n).hBounds; scalar_tac) r1 ?_ ?_ 0#usize rfl _ rfl
  · intro lo r v lt room same'
    obtain ⟨j,next,jv⟩ := next_some lo (UScalar.cast .Usize n) lt
    unfold bald_wasm_object_sections.bodies_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.whole ?_
    gets (item_meets r (by rw [same',same]; exact short)) with c r1 w same1 is1
    obtain ⟨x,run⟩ := body_total c.bytes
    refine Meets.as ?_ (Straight.pass run _)
    refine Meets.as ?_ (Straight.pass rfl _)
    cases x with
    | Err e => exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl),_,rfl,_,_,rfl⟩
    | Ok _ =>
      obtain ⟨v',push,pv⟩ := pushes v c room
      exact (Meets.pure ⟨j,v',_,rfl,jv,pv,is1⟩).as ((Straight.pass rfl _).trans (Straight.pass push _))
  · intro lo r v h
    unfold bald_wasm_object_sections.bodies_loop.body
    exact Straight.pass (next_none lo _ h) _

/-! ## Data segments -/

theorem placement_meets (r : Reader) {v : Std.U32} (small : v.val < 3) (wide : Bool) : Meets r (WasmLink.Tables.placement v.val).get
    (Gives fun _ w => v = 1#u32 ↔ w = .passive) Fails (bald_wasm_object_sections.placement r v wide) := by
  have refused {α : Type} {g : Get α} {good : Answer Unit × Reader → Reader → α → Prop} {r r' : Reader} {run : Result anyhow.Error} (h : Returns run) :
      Meets r g good Fails (do let e ← run; ok (core.result.Result.Err e,r')) := by
    obtain ⟨e,run⟩ := h
    exact Meets.stop ⟨_,(Straight.pass run _).trans rfl,_,_,rfl⟩
  have three : v = 0#u32 ∨ v = 1#u32 ∨ v = 2#u32 := by
    have : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
    exact this.imp (fun h => UScalar.eq_of_val_eq h) (Or.imp (fun h => UScalar.eq_of_val_eq h) (fun h => UScalar.eq_of_val_eq h))
  unfold bald_wasm_object_sections.placement
  rcases three with rfl | rfl | rfl
  · refine (offset_meets r wide).weaken fun w q h => ?_
    obtain ⟨e,_,read,h⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    refine ⟨e,read,?_⟩
    rintro _ r' ⟨x,rfl,-⟩
    exact ⟨x,rfl,by simp⟩
  · refine Meets.weaken (g := Pure.pure WasmLink.Placement.passive) (good := Gives fun _ w => w = .passive) (Meets.pure ⟨_,rfl,rfl⟩) fun w q h => ?_
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    refine ⟨_,rfl,?_⟩
    rintro _ r' ⟨x,rfl,-⟩
    exact ⟨x,rfl,by simp⟩
  · refine Meets.weaken (g := do let i ← Codec.u32.get; let e ← WasmLink.Tables.expr.get; return (i,e)) (good := Gives fun _ _ => True) ?_ fun w q h => ?_
    · gets_last ((u32_reads r).meets) with i r1 w same1 is1
      refine Meets.as ?_ (Straight.pass (not_ok _) _)
      split
      · exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,_,rfl⟩
      · refine Meets.weaken (offset_meets r1 wide) fun w q h => ?_
        obtain ⟨e,_,read,h⟩ := WasmLink.Parse.get_bind.1 h
        obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
        exact ⟨e,read,fun _ _ h => h⟩
    · obtain ⟨e,_,read,h⟩ := WasmLink.Parse.get_bind.1 h
      obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
      refine ⟨e,read,?_⟩
      rintro _ r' ⟨x,rfl,-⟩
      exact ⟨x,rfl,by simp⟩

/-- What Bald holds of the segments after their section. Their names and flags come later. -/
structure SegmentsHeld (o : bald_wasm_object_sections.Segments) (ws : List (Nat × WasmLink.Data)) : Prop where
  chunks : List.Forall₂ (fun c w => Fresh c w.1 w.2.bytes) o.chunks.val ws
  passive : List.Forall₂ (fun p w => p = true ↔ w.2.placement = .passive) o.passive.val ws
  names : o.names.val.map named = ws.map fun _ => ""
  strings : o.strings.val = ws.map fun _ => false

theorem data_split {b : ByteArray} {p q : Nat} {w : Nat × WasmLink.Data} (h : located WasmLink.Tables.dataEntry.get (·.bytes) b p = .ok (w,q)) :
    (do
      let f ← Codec.u32.get
      Get.check (f < 3) ""
      let x ← (WasmLink.Tables.placement f).get
      let y ← located Codec.blob.get id
      return (y.1,(⟨x,y.2⟩ : WasmLink.Data))) b p = .ok (w,q) := by
  obtain ⟨start,w⟩ := w
  obtain ⟨read,rfl⟩ := located_ok h
  obtain ⟨f,q1,h1,h2⟩ := WasmLink.Parse.get_bind.1 read
  beta_reduce at h2
  by_cases small : f < 3
  · rw [ite_eq_left small] at h2
    obtain ⟨⟨x,y⟩,_,k,e0⟩ := WasmLink.Parse.get_bind.1 h2
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 e0
    obtain ⟨x',q2,hx,k2⟩ := WasmLink.Parse.get_bind.1 k
    obtain ⟨y',q3,hy,k3⟩ := WasmLink.Parse.get_bind.1 k2
    obtain ⟨e1,rfl⟩ := WasmLink.Parse.get_pure.1 k3
    cases e1
    refine WasmLink.Parse.get_bind.2 ⟨f,q1,h1,WasmLink.Parse.get_check.2 ⟨decide_eq_true small,WasmLink.Parse.get_bind.2 ⟨_,_,hx,
      WasmLink.Parse.get_bind.2 ⟨(q3-y.size,y),q3,?_,rfl⟩⟩⟩⟩
    unfold located
    rw [hy]; rfl
  · rw [ite_eq_right small] at h2
    exact absurd h2 (WasmLink.Parse.get_fail (b := b))

/-- **The data segments**, and where their bytes start. -/
theorem segments_read (r : Reader) (short : r.bytes.val.length < 2^32) (wide : Bool) :
    Meets r (WasmLink.vec (located WasmLink.Tables.dataEntry.get (·.bytes))) (Gives fun o ws => SegmentsHeld o ws.toList) Fails (bald_wasm_object_sections.segments r wide) := by
  unfold bald_wasm_object_sections.segments
  refine Meets.then (g := Codec.u32.get) (f := fun n => (located WasmLink.Tables.dataEntry.get (·.bytes)).many n #[]) (count_meets r) ?_
    (by rintro _ ⟨e,s,rfl⟩; revert e s; quits)
  rintro _ r1 _ same ⟨n,rfl,rfl,stop⟩
  obtain ⟨a,sub,wsub,-⟩ := Straight.minusSize _ _ stop
  obtain ⟨b,div,-⟩ : ∃ b, a / 2#usize = ok b ∧ True := by
    obtain ⟨b,run,-⟩ := UScalar.div_spec a (y := 2#usize) (by decide)
    exact ⟨b,run,trivial⟩
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass rfl _)
  first
    | refine Meets.as ?_ (Straight.pass sub _)
    | refine Meets.as ?_ (Straight.pass (congrArg ok wsub) _)
  refine Meets.as ?_ (Straight.pass div _)
  refine Meets.as ?_ (Straight.pass rfl _)
  rw [← index_val n]
  have most : (UScalar.cast .Usize n).val ≤ Std.Usize.max := by have := (UScalar.cast .Usize n).hBounds; scalar_tac
  have run := loop_meets (g := located WasmLink.Tables.dataEntry.get (·.bytes))
    (step := fun (iter1,s1,v4,v5,v6,v7) => bald_wasm_object_sections.segments_loop.body wide iter1 s1 v4 v5 v6 v7)
    (st := fun (lo : Std.Usize) (r : Reader) (o : bald_wasm_object_sections.Segments) =>
      ((⟨lo,UScalar.cast .Usize n⟩ : Span),r,o.chunks,o.names,o.strings,o.passive))
    (fun x => x.val) (UScalar.cast .Usize n).val (fun o r => ((.Ok o,r) : Answer bald_wasm_object_sections.Segments × Reader))
    (fun found o r' => SegmentsHeld o found ∧ r'.bytes = r1.bytes) (bad := Fails) ?_ ?_ (UScalar.cast .Usize n).val 0#usize #[]
    ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ r1
    (by simp) (by simp) ⟨⟨by simp,by simp,by simp,by simp⟩,rfl⟩
  · intro w q read
    obtain ⟨x,run,⟨r',e1,e2,o,rfl,-,held,-⟩ | no⟩ := run w q read
    · exact ⟨_,run,.inl ⟨r',e1,e2,o,rfl,held⟩⟩
    · exact ⟨_,run,.inr no⟩
  · intro lo found o r lt len ⟨held,same'⟩
    obtain ⟨j,next,jv⟩ := next_some lo (UScalar.cast .Usize n) lt
    beta_reduce
    unfold bald_wasm_object_sections.segments_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.weaken (g := do
      let f ← Codec.u32.get
      Get.check (f < 3) ""
      let x ← (WasmLink.Tables.placement f).get
      let y ← located Codec.blob.get id
      return (y.1,(⟨x,y.2⟩ : WasmLink.Data))) ?_ (fun w q h => ⟨w,data_split h,fun _ _ h => h⟩)
    gets ((u32_reads r).meets) with f r1 w1 e1 is1
    subst is1
    refine Meets.check fun small => ?_
    have small : f.val < 3 := by simpa using small
    gets (placement_meets r1 small wide) with u r2 w2 e2 is2
    gets (item_meets r2 (by rw [e2,e1,same',same]; exact short)) with c r3 w3 e3 is3
    have l1 := held.chunks.length_eq
    have l2 := held.passive.length_eq
    have l3 := congrArg List.length held.names
    have l4 := congrArg List.length held.strings
    simp only [List.length_map] at l3 l4
    obtain ⟨v1,p1,h1⟩ := pushes o.chunks c (by omega)
    obtain ⟨v2,p2,h2⟩ := pushes o.names (toStr "") (by omega)
    obtain ⟨v3,p3,h3⟩ := pushes o.strings false (by omega)
    obtain ⟨v4,p4,h4⟩ := pushes o.passive (decide (f = 1#u32)) (by omega)
    refine (Meets.pure ?_).as ((Straight.pass p1 _).trans ((Straight.pass p2 _).trans ((Straight.pass p3 _).trans (Straight.pass p4 _))))
    refine ⟨j,⟨v1,v2,v3,v4⟩,rfl,jv,⟨?_,?_,?_,?_⟩,by rw [e3,e2,e1,same']⟩
    · simp only [h1]; exact List.rel_append held.chunks (.cons is3 .nil)
    · simp only [h4]; exact List.rel_append held.passive (.cons (by simpa using is2) .nil)
    · simp only [h2,List.map_append,held.names,List.map_cons,List.map_nil,nameless]
    · simp only [h3,List.map_append,held.strings]; rfl
  · intro lo o r h
    beta_reduce
    unfold bald_wasm_object_sections.segments_loop.body
    exact Straight.pass (next_none lo _ h) _

/-! ## Names and flags of the segments -/

/-- Bald takes a segment with such a name for one of thread-local variables, as wasm-ld does. The Lean linker asks for the flag. -/
def threadName (s : Str) : Bool := (toStr ".tdata").val.isPrefixOf s.val || (toStr ".tbss").val.isPrefixOf s.val

structure InfoHeld (i : bald_wasm_object_sections.Info) (w : WasmLink.Segment) : Prop where
  called : named i.name = w.name
  align : i.alignment.val = w.align
  flags : i.flags.val = w.flags
  tls : i.tls = (w.flags.testBit 1 || threadName i.name)
  small : w.align < 64

theorem bit_ne (v : Std.U32) (k : Nat) (m : Std.U32) (is : m.val = 2^k) : (v &&& m != 0#u32) = v.val.testBit k := by
  rw [bne,bit_test v k is,Bool.not_not]

theorem starts (s p : Str) : core.str.Str.starts_with core.str.pattern.PatternStr s p = ok (p.val.isPrefixOf s.val) := by
  unfold core.str.Str.starts_with core.str.pattern.width
  change ok (Option.isSome ((List.find? (fun p => p.isPrefixOf s.val) [p.val]).map List.length)) = _
  cases h : p.val.isPrefixOf s.val <;> simp [h]

theorem info_meets (r : Reader) (wide : Bool) : Meets r WasmLink.segmentEntry (Gives InfoHeld) Fails (bald_wasm_object_sections.info r wide) := by
  unfold bald_wasm_object_sections.info
  refine Meets.weaken (g := do
    let n ← Codec.name.get
    let a ← Codec.u32.get
    let f ← Codec.u32.get
    return (⟨n,a,f⟩ : WasmLink.Segment)) (good := Gives InfoHeld) ?_ (fun w q h => ⟨w,?_,fun _ _ h => h⟩)
  · gets_last (name_meets r) with n r1 w1 e1 is1
    gets_last ((u32_reads r1).meets) with a r2 w2 e2 is2
    have aligned : (∃ m : Std.U8, bald_wasm_object.object.ChunkMeta.aligned a wide = ok (.Ok m) ∧ m.val = a.val ∧ a.val < 64) ∨
        bald_wasm_object.object.ChunkMeta.aligned a wide = ok (.Err ()) := by
      unfold bald_wasm_object.object.ChunkMeta.aligned
      obtain ⟨m,run,mv⟩ : ∃ m : Std.U32, (if wide then ok 64#u32 else ok 32#u32 : Result Std.U32) = ok m ∧ m.val ≤ 64 := by
        cases wide <;> exact ⟨_,rfl,by decide⟩
      by_cases small : a.val < m.val
      · refine .inl ⟨UScalar.cast .U8 a,?_,?_,by omega⟩
        · refine (Straight.pass run _).trans ((Straight.pass (not_ok _) _).trans ?_)
          refine (ite_eq_right (by rw [show decide (a < m) = true from decide_eq_true small]; simp)).trans ?_
          exact (Straight.pass rfl _).trans rfl
        · rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by change a.val < 2^8; omega)
      · refine .inr ((Straight.pass run _).trans ((Straight.pass (not_ok _) _).trans ?_))
        refine (ite_eq_left (by rw [show decide (a < m) = false from decide_eq_false small]; rfl)).trans ?_
        exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)
    rcases aligned with ⟨m,run,mv,small⟩ | run
    case inr => exact Meets.stop ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl)),_,_,rfl⟩
    refine Meets.as ?_ ((Straight.pass run _).trans (Straight.pass rfl _))
    dsimp only
    gets_last ((u32_reads r2).meets) with f r3 w3 e3 is3
    refine Meets.as ?_ (Straight.pass rfl _)
    subst is1 is2 is3
    rw [bit_ne f 1 2#u32 rfl]
    cases t : f.val.testBit 1 with
    | true => exact Meets.pure ⟨_,rfl,⟨rfl,mv,rfl,by simp [t],small⟩⟩
    | false =>
      refine Meets.as ?_ (ite_eq_right (by simp))
      refine Meets.as ?_ (Straight.pass (starts _ _) _)
      cases d : (toStr ".tdata").val.isPrefixOf n.val with
      | true => exact Meets.pure ⟨_,rfl,⟨rfl,mv,rfl,by simp [threadName,d],small⟩⟩
      | false =>
        refine Meets.as ?_ (ite_eq_right (by simp))
        refine Meets.as ?_ (Straight.pass (starts _ _) _)
        exact Meets.pure ⟨_,rfl,⟨rfl,mv,rfl,by simp [threadName,d,t],small⟩⟩
  · obtain ⟨n,_,h1,h⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨a,_,h2,h⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨f,_,h3,h⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨_,h⟩ := WasmLink.Parse.get_check.1 h
    exact WasmLink.Parse.get_bind.2 ⟨n,_,h1,WasmLink.Parse.get_bind.2 ⟨a,_,h2,WasmLink.Parse.get_bind.2 ⟨f,_,h3,h⟩⟩⟩

/-- What the name and flags of a segment add to its chunk. -/
def Described (c c' : Part) (n : Str) (text : Bool) (w : WasmLink.Segment) : Prop :=
  ∃ i : bald_wasm_object_sections.Info, InfoHeld i w ∧ n = i.name ∧ text = w.flags.testBit 0 ∧
    c' = { c with alignment_and_flags := i.alignment, retain := w.flags.testBit 2, tls := i.tls }

/-- All segments, of which the first ones have their names. -/
structure InfosHeld (old new : List Part) (names : List Str) (texts : List Bool) (ws : List WasmLink.Segment) : Prop where
  count : new.length = old.length
  named_ : names.length = ws.length
  texted : texts.length = ws.length
  done_ : ∀ (i : Nat) w c, ws[i]? = some w → old[i]? = some c → ∃ c' n t, new[i]? = some c' ∧ names[i]? = some n ∧ texts[i]? = some t ∧ Described c c' n t w
  rest : ∀ (i : Nat), ws.length ≤ i → new[i]? = old[i]?

abbrev InfoState := Span × Reader × Slice Part × alloc.vec.Vec Str × alloc.vec.Vec Bool

/-- **The names and flags of the segments.** -/
theorem infos_read (r : Reader) (chunks : Slice Part) (wide : Bool) :
    Meets r (WasmLink.vec WasmLink.segmentEntry)
      (fun x r' ws => ∃ names texts new, x = (.Ok (names,texts),r',new) ∧ ws.size = chunks.val.length ∧ InfosHeld chunks.val new.val names.val texts.val ws.toList)
      (fun x => ∃ e, x.1 = .Err e) (bald_wasm_object_sections.segment_info r chunks wide) := by
  have cap := chunks.property
  unfold bald_wasm_object_sections.segment_info
  refine Meets.then (g := Codec.u32.get) (f := fun n => WasmLink.segmentEntry.many n #[]) (u32_reads r).meets ?_ (by
    rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl⟩)
  rintro _ r1 _ same ⟨n,rfl,rfl⟩
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  have size : (Slice.len chunks).val = chunks.val.length := by simp
  by_cases all : UScalar.cast .Usize n = Slice.len chunks
  case neg =>
    refine Meets.as ?_ (ite_eq_left (by rw [decide_eq_false all]; rfl))
    exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,rfl⟩
  refine Meets.as ?_ (ite_eq_right (by rw [decide_eq_true all]; simp))
  have nv : n.val = (Slice.len chunks).val := by rw [← all,index_val]
  rw [nv]
  have run := loop_meets (g := WasmLink.segmentEntry)
    (step := fun ((iter1,sub1,chunks1,names1,strings1) : InfoState) => bald_wasm_object_sections.segment_info_loop.body wide iter1 sub1 chunks1 names1 strings1)
    (st := fun (lo : Std.Usize) (r : Reader) (o : Slice Part × alloc.vec.Vec Str × alloc.vec.Vec Bool) => ((⟨lo,Slice.len chunks⟩ : Span),r,o))
    (fun x => x.val) (Slice.len chunks).val (fun o r => ((.Ok (o.2.1,o.2.2),r,o.1) : Answer (alloc.vec.Vec Str × alloc.vec.Vec Bool) × Reader × Slice Part))
    (fun found o _ => InfosHeld chunks.val o.1.val o.2.1.val o.2.2.val found) (bad := fun x => ∃ e, x.1 = .Err e) ?_ ?_ (Slice.len chunks).val 0#usize #[]
    ⟨chunks,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ r1 (by simp) (by simp) ⟨rfl,by simp,by simp,by simp,by simp⟩
  · intro w q read
    obtain ⟨x,run,⟨r',e1,e2,o,rfl,len,held⟩ | no⟩ := run w q read
    · exact ⟨_,run,.inl ⟨r',e1,e2,_,_,_,rfl,len.trans size,held⟩⟩
    · exact ⟨_,run,.inr no⟩
  · intro lo found ⟨new,names,texts⟩ r lt len held
    simp only at held
    obtain ⟨j,next,jv⟩ := next_some lo (Slice.len chunks) lt
    beta_reduce
    unfold bald_wasm_object_sections.segment_info_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    dsimp only
    refine Meets.whole ?_
    refine Meets.bind (info_meets r wide) ?_ (by
      intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,rfl⟩)
    intro i r1 w e1 is1
    refine Meets.as ?_ (Straight.pass rfl _)
    have l1 := held.named_
    have l2 := held.texted
    have l3 := held.count
    obtain ⟨v1,p1,h1⟩ := pushes names i.name (by omega)
    obtain ⟨v2,p2,h2⟩ := pushes texts (i.flags &&& 1#u32 != 0#u32) (by omega)
    have within : lo.val < new.val.length := by omega
    have borrow : Slice.index_mut_usize new lo = ok (new.val[lo.val],Slice.set new lo) := by
      have at_ : new[lo]? = some new.val[lo.val] := List.getElem?_eq_getElem within
      simp [Slice.index_mut_usize,Slice.index_usize,at_]
    have there : new.val[lo.val]? = chunks.val[lo.val]? := held.rest lo.val (by omega)
    have made : bald_wasm_object_sections.describe new.val[lo.val] i = ok { new.val[lo.val] with alignment_and_flags := i.alignment, retain := w.flags.testBit 2, tls := i.tls } := by
      refine (Straight.pass rfl _).trans ?_
      rw [bit_ne i.flags 2 4#u32 rfl,is1.flags]
    refine Meets.as ?_ (Straight.pass p1 _)
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.as ?_ (Straight.pass p2 _)
    refine Meets.as ?_ (Straight.pass borrow _)
    refine (Meets.pure ?_).as (Straight.pass made _)
    refine ⟨j,⟨_,v1,v2⟩,rfl,jv,?_⟩
    simp only [h1,h2,Slice.set_val_eq]
    refine ⟨by simp [l3],by simp [l1],by simp [l2],?_,?_⟩
    · intro k w' c hw hc
      rcases Nat.lt_trichotomy k found.length with lt' | eq | gt
      · rw [List.getElem?_append_left lt'] at hw
        obtain ⟨c',n',t',a,b,c1,d⟩ := held.done_ k w' c hw hc
        refine ⟨c',n',t',?_,by rw [List.getElem?_append_left (by omega)]; exact b,by rw [List.getElem?_append_left (by omega)]; exact c1,d⟩
        rw [List.getElem?_set_ne (by omega)]; exact a
      · subst eq
        rw [List.getElem?_append_right (by omega)] at hw
        have hw : w = w' := by simpa using hw
        subst hw
        have old : new.val[lo.val] = c := by
          have := there.symm.trans (List.getElem?_eq_getElem within)
          rw [len] at hc; exact Option.some.inj (this.symm.trans hc)
        refine ⟨_,i.name,(i.flags &&& 1#u32 != 0#u32),by rw [len,List.getElem?_set_self (by omega)],by rw [List.getElem?_append_right (by omega)]; simp [l1],
          by rw [List.getElem?_append_right (by omega)]; simp [l2],i,is1,rfl,?_,by rw [old]⟩
        rw [bit_ne i.flags 0 1#u32 rfl,is1.flags]
      · rw [List.getElem?_eq_none (by simp; omega)] at hw; cases hw
    · intro k ge
      simp only [List.length_append,List.length_cons,List.length_nil] at ge
      rw [List.getElem?_set_ne (by omega)]
      exact held.rest k (by omega)
  · intro lo o r h
    beta_reduce
    unfold bald_wasm_object_sections.segment_info_loop.body
    exact Straight.pass (next_none lo _ h) _

#print axioms bodies_read
#print axioms segments_read
#print axioms infos_read
end WasmParse
