import WasmParseNames
import WasmParseSteps
import WasmParseModule

/-! The names under which an object exports its functions, as `export_name` asks. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse
set_option linter.unusedSimpArgs false

theorem name_owned (r : Reader) : Meets r Codec.name.get (Gives fun v w => CoreLink.named v = w) Fails (bald_wasm_binary.binary.Reader.name r) := by
  opened
  intro w q read
  obtain ⟨_,run,⟨r',_,same,text,v,rfl,is⟩ | ⟨-,e,s,rfl⟩⟩ := name_ref_reads r
  swap
  · exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),.inr ⟨_,_,rfl⟩⟩
  cases (WasmLink.Parse.text_name text).symm.trans read
  unfold WasmLink.Parse.text at text
  obtain ⟨b,p,-,text⟩ := WasmLink.Parse.get_bind.1 text
  obtain ⟨valid,text⟩ := WasmLink.Parse.get_check.1 text
  have bv : bytes v.val = b := by
    have := congrArg CoreLink.plain (is.trans (congrArg Prod.fst (Except.ok.inj text)).symm)
    simpa only [named,CoreLink.plain_spell] using this
  have u : Str.utf8 v = bytes v.val := by
    apply ByteArray.ext
    simp only [Str.utf8,bytes,List.data_toByteArray]
    congr 1
    apply List.map_congr_left
    intro b _
    apply UInt8.toNat.inj
    have := b.hBounds
    simp [raw]
  obtain ⟨s,own,sv⟩ := Straight.result (Str.Insts.AllocBorrowToOwnedString.to_owned.spec v (by rw [u,bv]; exact ByteArray.validateUTF8_eq_true_iff.mp valid))
  exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans (Straight.pass own _)),.inl ⟨r',same,rfl,s,rfl,by show CoreLink.spell s.toByteArray = _; rw [sv,u]; exact is⟩⟩

/-- An export of Bald's and one of the file. Bald takes no others than functions. -/
def Exported (e : String × Std.U32) (w : WasmLink.Export) : Prop := CoreLink.named e.1 = w.name ∧ e.2.val = w.index ∧ w.space = .func

def spaceOf (c : UInt8) : Get WasmLink.Space :=
  match [(0,.func),(1,.table),(2,.memory),(3,.global),(4,.tag)].lookup c with
  | some s => pure s
  | none => .fail "unsupported kind of export"

theorem export_flat : WasmLink.Tables.exportEntry.get =
    Codec.name.get >>= fun n => Get.byte >>= fun c => spaceOf c >>= fun k => Codec.u32.get >>= fun i => pure (⟨n,k,i⟩ : WasmLink.Export) := by
  funext b p
  simp only [WasmLink.Tables.exportEntry,WasmLink.Tables.space,Codec.map,Codec.pair,Codec.enum,Bind.bind]
  cases Codec.name.get b p with
  | error e => rfl
  | ok x =>
    obtain ⟨n,q⟩ := x
    dsimp only
    cases Get.byte b q with
    | error e => rfl
    | ok x =>
      obtain ⟨c,q⟩ := x
      dsimp only [spaceOf]
      cases [((0 : UInt8),WasmLink.Space.func),(1,.table),(2,.memory),(3,.global),(4,.tag)].lookup c with
      | none => rfl
      | some k =>
        simp only [Pure.pure]
        cases Codec.u32.get b q <;> rfl

theorem yields_numbered {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) :
    ∀ c : Std.Usize, c.val + xs.length ≤ Std.Usize.max → ∃ ps, (core.iter.traits.iterator.IteratorEnumerate it).Yields ⟨i,c⟩ ps ∧ ∀ p ∈ ps, p.1.val < c.val + xs.length := by
  induction h with
  | @nil s t stop =>
    intro c _
    exact ⟨[],.nil (t := ⟨t,c⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop]),nofun⟩
  | @cons s t x xs step rest ih =>
    intro c room
    simp only [List.length_cons] at room
    obtain ⟨d,add,-,dv⟩ := Straight.plusSize c 1#usize (by simp; omega)
    simp at dv
    obtain ⟨ps,yields,small⟩ := ih d (by omega)
    refine ⟨(c,x)::ps,.cons (t := ⟨t,d⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]) yields,?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have := small p mem; simp only [List.length_cons]; omega

/-- Bald looks for a linking section to say what the file is. Whatever it finds, it returns. -/
theorem has_linking_ran (frames : bald_wasm_object_sections.Frames) (even : frames.ids.val.length = frames.bodies.val.length) :
    Ran (fun _ => True) (parse.has_linking frames) := by
  opened
  refine Ran.step (x := ⟨⟨⟨⟨alloc.vec.Vec.deref frames.bodies,0⟩⟩,0#usize⟩,frames⟩) ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))) ?_
  have base := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref frames.bodies) 0).copied (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))
  obtain ⟨ps,yields,small⟩ := yields_numbered base 0#usize (by simp)
  have kept := yields.filter bald_wasm_object_sections.Frames.custom.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeShared1SliceU8Bool frames
    (fun p => decide (frames.ids.val[p.1.val]? = some 0#u8)) (by
      rintro ⟨i,s⟩ mem
      have lt : i.val < frames.ids.val.length := by rw [even]; simpa [alloc.vec.Vec.deref] using small _ mem
      obtain ⟨x,run,xv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec frames.ids i lt)
      refine (Straight.pass ((alloc.vec.Vec.index_slice_index _ _).trans run) _).trans ?_
      rw [xv,List.getElem?_eq_getElem lt]; simp)
  revert kept
  generalize (⟨_,frames⟩ : core.iter.adapters.filter.Filter _ _) = fm
  generalize ps.filter _ = l
  intro kept
  opened
  induction kept with
  | @nil fm fm' stop =>
    rw [loop.eq_def]
    refine Ran.then (P := fun x => x = done (.Ok false)) ?_ ?_
    · opened
      exact Ran.step stop ⟨_,rfl,rfl⟩
    · rintro _ rfl
      exact ⟨_,rfl,trivial⟩
  | @cons fm fm' p l step _ ih =>
    rw [loop.eq_def]
    obtain ⟨i,s⟩ := p
    refine Ran.then (P := fun x => x = cont fm' ∨ ∃ y, x = done y) ?_ ?_
    · opened
      refine Ran.step step (Ran.step (x := (⟨s,0#usize⟩ : Reader)) rfl ?_)
      obtain ⟨_,run,⟨r',_,-,-,v,rfl,-⟩ | ⟨-,e,r',rfl⟩⟩ := name_ref_reads (⟨s,0#usize⟩ : Reader)
      · refine Ran.step run (Ran.step rfl (Ran.step rfl ?_))
        split
        · exact ⟨_,rfl,.inr ⟨_,rfl⟩⟩
        · exact ⟨_,rfl,.inl rfl⟩
      · exact Ran.step run (Ran.step rfl (Ran.step (passed e) ⟨_,rfl,.inr ⟨_,rfl⟩⟩))
    · rintro _ (rfl | ⟨y,rfl⟩)
      · exact ih
      · exact ⟨_,rfl,trivial⟩

/-- **The exports of an object** are those of its file, in the same order. -/
theorem exports_read (s : Slice Std.U8) (frames : bald_wasm_object_sections.Frames) (even : frames.ids.val.length = frames.bodies.val.length) :
    Meets ⟨s,0#usize⟩ WasmLink.Tables.exportEntry.vec.get (fun x _ (ws : Array WasmLink.Export) => ∃ v, x = .Ok v ∧ List.Forall₂ Exported v.val ws.toList)
      (fun x => ∃ e, x = .Err e) (parse.exports s frames) := by
  refine Meets.as ?_ (show parse.exports s frames = _ by unfold parse.exports; rfl)
  refine Meets.as ?_ (Straight.pass (x := (⟨s,0#usize⟩ : Reader)) rfl _)
  refine Meets.bind (g := Codec.u32.get) (f := fun n => WasmLink.Tables.exportEntry.get.many n #[]) (u32_reads (⟨s,0#usize⟩ : Reader)).meets ?_ ?_
  swap
  · intro e s
    exact ⟨_,(Straight.pass rfl _).trans (passed e),_,rfl⟩
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  opened
  refine Meets.whole ?_
  refine loop_then (k := fun ws => pure ws) (fun (lo : Std.U32) (r : Reader) (v : alloc.vec.Vec (String × Std.U32)) => ((⟨lo,n⟩ : core.ops.range.Range Std.U32),r,v)) (·.val) n.val
    (fun ws v _ => List.Forall₂ Exported v.val ws) ?_ ?_ n.val 0#u32 #[] (alloc.vec.Vec.new _) r1 (by simp) rfl .nil
  · intro lo found v r lt len inv
    opened
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    refine Meets.as ?_ (Straight.pass next _)
    rw [export_flat]
    refine Meets.bind (name_owned r) ?_ ?_
    swap
    · intro e s
      exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,rfl⟩
    intro a r1 w same1 isa
    refine Meets.as ?_ (Straight.pass rfl _)
    refine Meets.bind (byte_reads r1).meets ?_ ?_
    swap
    · intro e s
      exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,rfl⟩
    intro c r2 _ same2 rfl
    refine Meets.as ?_ (Straight.pass rfl _)
    by_cases zero : c = 0#u8
    · subst zero
      refine Meets.as ?_ (ite_eq_right (by decide))
      change Meets r2 (Codec.u32.get >>= fun i => pure (⟨w,.func,i⟩ : WasmLink.Export)) _ _ _
      refine Meets.bind (u32_reads r2).meets ?_ ?_
      swap
      · intro e s
        exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,rfl⟩
      intro i r3 wi same3 isi
      refine Meets.as ?_ (Straight.pass rfl _)
      obtain ⟨v',push,pv⟩ := pushes v (a,i) (by rw [inv.length_eq,len]; have := n.hBounds; scalar_tac)
      exact (Meets.pure ⟨j,v',rfl,jv,by rw [pv]; exact List.rel_append inv (.cons ⟨isa,isi,rfl⟩ .nil)⟩).as (Straight.pass push _)
    · refine Meets.as ?_ (ite_eq_left (by simpa using zero))
      apply Meets.stop
      obtain ⟨x,run,-⟩ := has_linking_ran frames even
      cases x with
      | Err e => exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans (Straight.pass (passed e) _)),_,rfl,_,rfl⟩
      | Ok b =>
        cases b with
        | true => exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (not_ok _) _).trans (quit rfl))),_,rfl,_,rfl⟩
        | false => exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (not_ok _) _).trans ((Straight.pass rfl _).trans
            ((Straight.pass rfl _).trans rfl)))),_,rfl,_,rfl⟩
  · intro lo ws v r stop size inv
    opened
    refine Meets.as ?_ (Straight.pass (next32_none lo n stop) _)
    obtain ⟨x,run,is⟩ : ∃ x, bald_wasm_binary.binary.Reader.finish r = ok x ∧ (x = .Ok () ∨ x = .Err ()) := by
      by_cases over : r.pos.val = r.bytes.val.length
      · exact ⟨_,finish_ok r over,.inl rfl⟩
      · unfold bald_wasm_binary.binary.Reader.finish
        refine ⟨_,(Straight.pass (done_ok r) _).trans ((Straight.pass (not_ok _) _).trans ?_),.inr rfl⟩
        rw [decide_eq_false over]; exact quit rfl
    refine Meets.as ?_ (Straight.pass run _)
    rcases is with rfl | rfl
    · exact (Meets.pure (x := done (.Ok v)) ⟨_,rfl,v,rfl,inv⟩).as (Straight.pass rfl _)
    · exact Meets.stop ⟨_,(Straight.pass rfl _).trans (Straight.pass (passed _) _),_,rfl,_,rfl⟩

/-- Bald refuses an export of a function that isn't there. -/
theorem exports_checked (v : Slice (String × Std.U32)) (count : Std.Usize) :
    Ran (fun x => x = .Ok () → ∀ e ∈ v.val, e.2.val < count.val) (parse.validate_exports v count) := by
  opened
  refine Ran.step (x := ⟨v,0⟩) rfl ?_
  have yields := core.iter.traits.iterator.Iterator.Yields.ofSlice v 0
  rw [List.drop_zero] at yields
  opened
  generalize (⟨v,0⟩ : core.slice.iter.Iter (String × Std.U32)) = it at yields ⊢
  generalize v.val = all at yields ⊢
  induction yields with
  | @nil it it' stop =>
    rw [loop.eq_def]
    refine Ran.then (P := fun x => x = done (.Ok ())) ?_ ?_
    · opened
      exact Ran.step stop ⟨_,rfl,rfl⟩
    · rintro _ rfl
      exact ⟨_,rfl,fun _ => nofun⟩
  | @cons it it' p l step _ ih =>
    rw [loop.eq_def]
    obtain ⟨name_,i⟩ := p
    refine Ran.then (P := fun x => i.val < count.val ∧ x = cont it' ∨ x = done (.Err ())) ?_ ?_
    · opened
      refine Ran.step step (Ran.step rfl (Ran.step (not_ok _) ?_))
      by_cases lt : UScalar.cast .Usize i < count
      · simp only [lt,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,.inl ⟨by rw [← index_val i]; exact lt,rfl⟩⟩
      · simp only [lt,decide_false,Bool.not_false,ite_true]
        exact ⟨_,quit rfl,.inr rfl⟩
    · rintro _ (⟨lt,rfl⟩ | rfl)
      · obtain ⟨x,run,all_⟩ := ih
        refine ⟨x,run,fun fine e mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact lt
        · exact all_ fine e mem
      · exact ⟨_,rfl,nofun⟩

#print axioms exports_read
#print axioms exports_checked
end WasmParse
