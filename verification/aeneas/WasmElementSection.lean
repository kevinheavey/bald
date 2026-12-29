import WasmExportList
import WasmSections
import WasmFramed

/-! The section with the segments that fill tables, as the Lean linker's codec writes it. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmFramed
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (elementSection elementEntry functionType functionRef)
open CoreLink (putAll)
namespace WasmElementSection
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Import := bald_wasm_object.object.Import
abbrev Row := Std.Usize × Std.Usize × bald_wasm_const_expr.Element bald_wasm_const_expr.BoundExpression

/-! ### Where the functions go -/

/-- The import that holds the start of a table. -/
def isBase (narrow : Bool) (i : Import) : Bool :=
  if narrow then decide (i.name = toStr "__table_base32") else decide (i.module = toStr "env") && decide (i.name = toStr "__table_base")

/-- The start of the functions: a global that the loader sets, or a number. -/
def base (e : elements.Elements) (imports : List Import) (pic : Bool) (start : Nat) : WasmLink.Tables.Constant :=
  if pic then .global (imports.findIdx (isBase (e.memory64 && !e.table64))) else number e.table64 start

theorem place {pred : core.ops.function.FnMut Unit Import Bool} {key : Import → Bool} {s : Slice Import} {o j} {text : Str} {v : Std.Usize}
    (pure_ : ∀ x, pred.call_mut () x = ok (key x,()))
    (found : core.slice.iter.IteratorSliceIter.position pred ⟨s,0⟩ () = ok (o,j))
    (is : core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o text = ok (.Ok v)) :
    s.val.findIdx key < s.val.length ∧ v.val = s.val.findIdx key := by
  rw [core.slice.iter.IteratorSliceIter.position_eq pred () key pure_] at found
  split at found
  · cases same found
    cases same is
    exact ⟨by assumption,by simp⟩
  · cases same found
    exfalso
    revert is
    simp [core.option.Option.Insts.AnyhowContextTNever.context]

theorem global_exact {n : Nat} {v : Std.Usize} {w : Buffer} (is : v.val = n) (small : n < 2^32)
    (run : bald_wasm_index_sections.global_value (.new Std.U8) (UScalar.cast .U32 v) = ok w) :
    bytes w.val = WasmLink.Tables.expression [.global n] := by
  have cast : (UScalar.cast .U32 v : Std.U32).val = n := by rw [UScalar.cast_val_eq,is]; exact Nat.mod_eq_of_lt small
  obtain ⟨z,made,is⟩ := WasmSections.global_value_put (.new Std.U8) (UScalar.cast .U32 v) (by
    rw [cast]
    have size : (WasmLink.Tables.expression [.global n]).size ≤ 7 := by
      have := unsigned_five small
      simp [WasmLink.Tables.expression,WasmLink.Tables.constants,WasmLink.Tables.constant,CoreLink.Codec.choice,
        WasmLink.Tables.Constant.tag,WasmLink.Tables.constantArm,CoreLink.Codec.form,CoreLink.Codec.byte,CoreLink.Codec.u32,CoreLink.Codec.unsigned]
      omega
    have : (7 : Nat) ≤ Std.Usize.max := by scalar_tac
    simp
    omega)
  cases same (made.symm.trans run)
  rw [is,cast]
  simp [bytes]

omit [Calls σ] in
theorem offset_exact {e : elements.Elements} {imports : Slice Import} {patcher : bald_wasm_patch.Patcher} {v : Buffer} (few : imports.val.length < 2^32)
    (run : elements.Elements.offset e imports patcher = ok (.Ok v)) :
    ∃ pic, bald_wasm_options.Options.pic patcher.opts = ok pic ∧
      (pic = true → ∃ i ∈ imports.val, isBase (e.memory64 && !e.table64) i) ∧
      (pic = false → e.table64 = false → patcher.opts.module.table_base.val < 2^32) ∧
      bytes v.val = WasmLink.Tables.expression [base e imports.val pic patcher.opts.module.table_base.val] := by
  unfold elements.Elements.offset at run
  obtain ⟨pic,hpic,run⟩ := bind_ok.mp run
  refine ⟨pic,hpic,?_⟩
  have narrow (x : Import) : elements.Elements.offset.closure.Insts.CoreOpsFunctionFnMutTupleShared7ImportBool.call_mut () x = ok (isBase true x,()) := by
    simp [elements.Elements.offset.closure.Insts.CoreOpsFunctionFnMutTupleShared7ImportBool.call_mut,isBase,core.str.traits.PartialEqStr.eq]
  have wide (x : Import) : elements.Elements.offset.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7ImportBool.call_mut () x = ok (isBase false x,()) := by
    simp only [elements.Elements.offset.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7ImportBool.call_mut,isBase,core.str.traits.PartialEqStr.eq]
    by_cases h : x.module = toStr "env" <;> simp [h]
  have goal {b : Bool} {o j} {text : Str} {n : Std.Usize} {pred : core.ops.function.FnMut Unit Import Bool}
      (pure_ : ∀ x, pred.call_mut () x = ok (isBase b x,()))
      (found : core.slice.iter.IteratorSliceIter.position pred ⟨imports,0⟩ () = ok (o,j))
      (is : core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o text = ok (.Ok n))
      (made : bald_wasm_index_sections.global_value (.new Std.U8) (UScalar.cast .U32 n) = ok v) (which : (e.memory64 && !e.table64) = b) :
      (true = true → ∃ i ∈ imports.val, isBase (e.memory64 && !e.table64) i) ∧
        (true = false → e.table64 = false → patcher.opts.module.table_base.val < 2^32) ∧
        bytes v.val = WasmLink.Tables.expression [base e imports.val true patcher.opts.module.table_base.val] := by
    obtain ⟨there,at_⟩ := place pure_ found is
    subst which
    exact ⟨fun _ => ⟨_,List.getElem_mem there,List.findIdx_getElem (w := there)⟩,by simp,by
      simpa [base] using global_exact at_ (by omega) made⟩
  cases pic with
  | true =>
    simp only [ite_true] at run
    obtain ⟨i,start,run⟩ := bind_ok.mp run
    cases same start
    obtain ⟨⟨o1,j1⟩,found1,run⟩ := bind_ok.mp run
    split at run
    · split at run
      · obtain ⟨⟨o,j⟩,found,run⟩ := bind_ok.mp run
        obtain ⟨r,is,run⟩ := bind_ok.mp run
        ask r as n from run
        obtain ⟨_,c,run⟩ := bind_ok.mp run
        cases same c
        obtain ⟨_,made,run⟩ := bind_ok.mp run
        cases same run
        exact goal wide found is made (by simp [*])
      · obtain ⟨r,is,run⟩ := bind_ok.mp run
        ask r as n from run
        obtain ⟨_,c,run⟩ := bind_ok.mp run
        cases same c
        obtain ⟨_,made,run⟩ := bind_ok.mp run
        cases same run
        exact goal narrow found1 is made (by simp [*])
    · obtain ⟨⟨o,j⟩,found,run⟩ := bind_ok.mp run
      obtain ⟨r,is,run⟩ := bind_ok.mp run
      ask r as n from run
      obtain ⟨_,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨_,made,run⟩ := bind_ok.mp run
      cases same run
      exact goal wide found is made (by simp [*])
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨r,is,run⟩ := bind_ok.mp run
    ask r as q from run
    obtain ⟨_,made,run⟩ := bind_ok.mp run
    cases same run
    have := pointer_exact is
    exact ⟨by simp,fun _ => this.1,by simpa [base] using this.2 _ made⟩

/-! ### Segments -/

/-- A segment with the functions whose addresses are taken. -/
def active (table : Nat) (offset : ByteArray) (functions : List Std.U64) : WasmLink.Element :=
  ⟨.active table offset,functionType,(functions.map fun f => functionRef f.val).toArray⟩

/-- A segment that says that code may refer to all functions. -/
def declared (count : Nat) : WasmLink.Element := ⟨.declared,functionType,((List.range count).map functionRef).toArray⟩

/-- Numbers collected as long as each fits. -/
theorem collected {s : Slice Std.U64} {xs : alloc.vec.Vec Std.U32}
    (run : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Std.U64)
        elements.Elements.write_active.closure.Insts.CoreOpsFunctionFnMutTupleShared8U64ResultU32TryFromIntError)
      (core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult core.num.error.TryFromIntError
        (core.iter.traits.collect.FromIteratorVec Std.U32)) ⟨⟨s,0⟩,()⟩ = ok (.Ok xs)) : s.val.map (·.val) = xs.val.map (·.val) := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter] at run
  obtain ⟨_,begin,run⟩ := bind_ok.mp run
  cases same begin
  obtain ⟨⟨l,e⟩,went,run⟩ := bind_ok.mp run
  have all := walk (view := fun i : core.iter.adapters.map.Map (core.slice.iter.Iter Std.U64) elements.Elements.write_active.closure => i.iter.slice.val.drop i.iter.i)
    (fun rows (l : List Std.U32) (x : List Std.U32 × Option core.num.error.TryFromIntError) =>
      x.2 = none → x.1.map (·.val) = l.map (·.val) ++ rows.map (·.val)) (by
      rintro ⟨i,⟨⟩⟩ l x here go
      obtain ⟨_,next⟩ := slice_nil here
      obtain ⟨_,step,go⟩ := bind_ok.mp go
      simp [core.iter.adapters.map.Map.next,next] at step
      cases step
      cases same go
      exact ⟨_,rfl,fun _ => by simp⟩) (by
      rintro ⟨i,⟨⟩⟩ l x t ts here go
      obtain ⟨_,next,left⟩ := slice_cons here
      obtain ⟨_,step,go⟩ := bind_ok.mp go
      simp only [core.iter.adapters.map.Map.next,next,Std.bind_ok,elements.Elements.write_active.closure.Insts.CoreOpsFunctionFnMutTupleShared8U64ResultU32TryFromIntError.call_mut] at step
      obtain ⟨⟨r,⟨⟩⟩,called,step⟩ := bind_ok.mp step
      cases same step
      obtain ⟨r',conv,called⟩ := bind_ok.mp called
      cases same called
      rcases to_u32 conv with ⟨y,rfl,is⟩ | rfl
      · cases same go
        refine .inr ⟨_,_,rfl,left,fun x rest good => ?_⟩
        rw [rest good]
        simp [is]
      · cases same go
        exact .inl ⟨_,rfl,nofun⟩) _ _ _ _ rfl went
  cases e with
  | some e => cases same run
  | none =>
    obtain ⟨v,made,run⟩ := bind_ok.mp run
    cases same run
    have all := all rfl
    have all : l.map (·.val) = s.val.map (·.val) := by simpa using all
    rw [← all]
    have listed (l : List Std.U32) : ({ next := fun xs => ok (xs.head?,xs.tail) } : Iterator (List Std.U32) Std.U32).Yields l l := by
      induction l with
      | nil => exact .nil (t := []) rfl
      | cons x l ih => exact .cons rfl ih
    simp only [alloc.vec.FromIteratorVec.from_iter] at made
    obtain ⟨_,begin,made⟩ := bind_ok.mp made
    cases same begin
    rw [(listed _).contents] at made
    simp only [Std.bind_ok,List.reverse_nil,List.nil_append] at made
    split at made
    · cases same made; simp
    · cases failed made

omit [Calls σ] in
theorem write_active_exact {e : elements.Elements} {imports : Slice Import} {patcher : bald_wasm_patch.Patcher} {p w : Buffer}
    (few : e.functions.val.length < 2^32) (run : elements.Elements.write_active e imports patcher p = ok (.Ok (),w)) :
    ∃ t v, e.table = some t ∧ elements.Elements.offset e imports patcher = ok (.Ok v) ∧ (∀ f ∈ e.functions.val, f.val < 2^32) ∧
      Appends p (elementEntry.put (active t.val (bytes v.val) e.functions.val)) (ok w) := by
  unfold elements.Elements.write_active at run
  obtain ⟨t,some_,run⟩ := bind_ok.mp run
  have some_ : e.table = some t := by
    cases h : e.table with
    | none => rw [h] at some_; exact (failed some_).elim
    | some x => rw [h] at some_; cases same some_; rfl
  obtain ⟨r,off,run⟩ := bind_ok.mp run
  ask r as v from run
  obtain ⟨_,begin,run⟩ := bind_ok.mp run
  cases same begin
  obtain ⟨_,begin,run⟩ := bind_ok.mp run
  cases same begin
  obtain ⟨r1,made,run⟩ := bind_ok.mp run
  ask r1 as xs from run
  obtain ⟨_,cast,run⟩ := bind_ok.mp run
  cases same cast
  obtain ⟨i,begin,run⟩ := bind_ok.mp run
  obtain ⟨p1,wrote,run⟩ := bind_ok.mp run
  cases same run
  have xs_ : e.functions.val.map (·.val) = xs.val.map (·.val) := collected made
  have length : e.functions.val.length = xs.val.length := by simpa using congrArg List.length xs_
  refine ⟨t,v,some_,off,fun f m => ?_,?_⟩
  · have : f.val ∈ xs.val.map (·.val) := xs_ ▸ List.mem_map_of_mem m
    obtain ⟨x,_,is⟩ := List.mem_map.mp this
    have := x.hBounds
    simp at this
    omega
  · cases same begin
    have put := WasmSections.table_functions_put _ _ _ (Iterator.Yields.ofVec (show alloc.vec.into_iter.IntoIter Std.U32 from xs)) (UScalar.cast .U32 (alloc.vec.Vec.len xs)) (by
      rw [UScalar.cast_val_eq]
      simp
      omega) t (alloc.vec.Vec.deref v) p
    have : (e.functions.val.map fun f => functionRef f.val) = xs.val.map fun x => functionRef x.val := by
      have := congrArg (List.map functionRef) xs_
      rwa [List.map_map,List.map_map] at this
    unfold active
    rw [this]
    refine Appends.of ?_
    have same_ {I : Type} (it : Iterator I Std.U32) (p : Buffer) (t : Std.U32) (s : Slice Std.U8) (n : Std.U32) (i : I) :
        bald_wasm_image_sections.bald_wasm_index_sections.table_functions it p t s n i = _root_.bald_wasm_index_sections.table_functions it p t s n i := rfl
    rw [← wrote]
    have put := put.as (same_ (IteratorVecIntoIter Std.U32) p t (alloc.vec.Vec.deref v) _ xs).symm
    rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]] at put
    exact put

/-- Bald writes a segment of an input as `c`. -/
def Copies (patcher : bald_wasm_patch.Patcher) (x : Row) (c : WasmLink.Element) : Prop :=
  ∀ p w, elements.write_passive x.1 x.2.2 patcher p = ok (.Ok (),w) → Appends p (elementEntry.put c) (ok w)

theorem write_passives_exact {e : elements.Elements} {patcher : bald_wasm_patch.Patcher} {p w : Buffer} {cs : List WasmLink.Element}
    (each : List.Forall₂ (Copies patcher) e.passive.val cs) (run : elements.Elements.write_passives e patcher p = ok (.Ok (),w)) :
    Appends p (putAll elementEntry.put cs) (ok w) := by
  unfold elements.Elements.write_passives at run
  obtain ⟨i,begin,run⟩ := bind_ok.mp run
  cases same begin
  unfold elements.Elements.write_passives_loop at run
  refine walk (view := fun i : core.slice.iter.Iter Row => i.slice.val.drop i.i)
    (fun rows (p : Buffer) (x : core.result.Result Unit anyhow.Error × Buffer) => x.1 = .Ok () →
      ∀ cs, List.Forall₂ (Copies patcher) rows cs → Appends p (putAll elementEntry.put cs) (ok x.2))
    ?_ ?_ _ _ _ _ rfl run rfl _ (by simpa using each)
  · intro j b x here go
    obtain ⟨_,next⟩ := slice_nil here
    unfold elements.Elements.write_passives_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    refine ⟨_,rfl,fun _ cs both => ?_⟩
    cases both
    exact .done _
  · rintro j b x ⟨oi,di,e⟩ ts here go
    obtain ⟨_,next,left⟩ := slice_cons here
    unfold elements.Elements.write_passives_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨⟨r,p1⟩,wrote,go⟩ := bind_ok.mp go
    rcases r with ⟨⟩ | err
    · obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      cases same go
      refine .inr ⟨_,_,rfl,left,fun x rest good cs both => ?_⟩
      cases both with
      | cons first both =>
        rw [CoreLink.putAll_cons]
        exact (first _ _ wrote).next (rest good _ both)
    · obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      obtain ⟨_,rfl⟩ := refused e
      cases same go
      exact .inl ⟨_,rfl,nofun⟩

/-! ### The section -/

/-- The segment for the functions whose addresses are taken, if there are any. -/
def Taken (e : elements.Elements) (imports : Slice Import) (patcher : bald_wasm_patch.Patcher) (a : List WasmLink.Element) : Prop :=
  (e.functions.val = [] ∧ a = []) ∨ (e.functions.val ≠ [] ∧ ∃ t v, e.table = some t ∧ elements.Elements.offset e imports patcher = ok (.Ok v) ∧
    (∀ f ∈ e.functions.val, f.val < 2^32) ∧ a = [active t.val (bytes v.val) e.functions.val])

omit [Calls σ] in
theorem count_exact {e : elements.Elements} {d : Bool} {n : Std.U32} (few : e.passive.val.length+2 < 2^32) (run : elements.Elements.count e d = ok n) :
    n.val = e.passive.val.length+(if e.functions.val = [] then 0 else 1)+(if d then 1 else 0) := by
  have one (b : Bool) : (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by cases b <;> rfl
  have size : (UScalar.cast .U32 (Slice.len e.passive)).val = e.passive.val.length := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp; omega)
  unfold elements.Elements.count at run
  obtain ⟨a,ha,run⟩ := bind_ok.mp run
  cases same ha
  obtain ⟨b,hb,run⟩ := bind_ok.mp run
  have hb : b = decide (e.functions.val = []) := by
    cases same hb
    cases h : e.functions.val <;> simp [Slice.length,h]
  subst hb
  obtain ⟨c,hc,run⟩ := bind_ok.mp run
  cases same hc
  obtain ⟨m,hm,run⟩ := bind_ok.mp run
  obtain ⟨c,hc,run⟩ := bind_ok.mp run
  cases same hc
  have hm := summed (m := e.passive.val.length) (n := if e.functions.val = [] then 0 else 1) (by first | exact .inl hm | exact .inr hm) size (by
    rw [one]; by_cases h : e.functions.val = [] <;> simp [h]) (by split <;> omega)
  exact summed (by first | exact .inl run | exact .inr run) hm (one d) (by split <;> split <;> omega)

theorem write_exact {e : elements.Elements} {imports : Slice Import} {total : Std.U32} {patcher : bald_wasm_patch.Patcher} {out p out' p' : Buffer}
    (few : e.passive.val.length+2 < 2^32) (few2 : e.functions.val.length < 2^32)
    (run : elements.Elements.write e imports total patcher out p = ok (.Ok (),out',p')) :
    ∃ d a, elements.declares_functions patcher = ok d ∧ Taken e imports patcher a ∧
      ∀ cs, List.Forall₂ (Copies patcher) e.passive.val cs → ∀ rows, rows = cs ++ (a ++ if d = true then [declared total.val] else []) →
        (elementSection.put rows.toArray).size < 2^32 → out.val.length+(elementSection.put rows.toArray).size+6 ≤ Std.Usize.max →
        bytes out'.val = bytes out.val ++ filled rows.isEmpty 9 (elementSection.put rows.toArray) := by
  unfold elements.Elements.write at run
  obtain ⟨d,hd,run⟩ := bind_ok.mp run
  obtain ⟨n,hn,run⟩ := bind_ok.mp run
  have hn := count_exact few hn
  have added {w w' : Buffer} (h : (if d = true then bald_wasm_index_sections.declared_functions w total else ok w) = ok w') :
      Appends w (putAll elementEntry.put (if d = true then [declared total.val] else [])) (ok w') := by
    cases d with
    | true => simpa [putAll] using (h ▸ Appends.of (WasmSections.declared_functions_put total w) : Appends _ _ (ok w'))
    | false => cases same h; exact .done _
  have close {p1 p2 p3 out2 : Buffer} {a : List WasmLink.Element} (clear : alloc.vec.Vec.clear p = ok p1) (num : bald_wasm_binary.binary.uint p1 n = ok p2)
      (rest : ∀ cs, List.Forall₂ (Copies patcher) e.passive.val cs → Appends p2 (putAll elementEntry.put (cs ++ (a ++ if d = true then [declared total.val] else []))) (ok p3))
      (sec : bald_wasm_binary.binary.section out 9#u8 (alloc.vec.Vec.deref p3) = ok out2) (count : a.length = if e.functions.val = [] then 0 else 1) (some_ : n ≠ 0#u32) :
      ∀ cs, List.Forall₂ (Copies patcher) e.passive.val cs → ∀ rows, rows = cs ++ (a ++ if d = true then [declared total.val] else []) →
        (elementSection.put rows.toArray).size < 2^32 → out.val.length+(elementSection.put rows.toArray).size+6 ≤ Std.Usize.max →
        bytes out2.val = bytes out.val ++ filled rows.isEmpty 9 (elementSection.put rows.toArray) := by
    rintro cs each rows rfl small room
    have length : (cs ++ (a ++ if d = true then [declared total.val] else [])).length = n.val := by
      rw [hn,each.length_eq,← count]; cases d <;> simp [Nat.add_assoc]
    cases same clear
    have first : Appends (alloc.vec.Vec.from [] (by simp)) (CoreLink.Codec.u32.put n.val) (ok p2) := num ▸ Appends.of (WasmBytes.uint_put _ n)
    have code : elementSection.put (cs ++ (a ++ if d = true then [declared total.val] else [])).toArray =
        CoreLink.Codec.u32.put n.val ++ putAll elementEntry.put (cs ++ (a ++ if d = true then [declared total.val] else [])) := by
      rw [← length]
      simp [elementSection,CoreLink.Codec.block,CoreLink.Codec.vec,CoreLink.Codec.u32,CoreLink.Codec.unsigned]
    have whole := (first.next (rest cs each)) (by rw [← code]; simp; omega) _ rfl
    rw [← code] at whole
    have none_ : (cs ++ (a ++ if d = true then [declared total.val] else [])).isEmpty = false := by
      cases h : cs ++ (a ++ if d = true then [declared total.val] else []) with
      | nil => rw [h] at length; exact absurd (UScalar.eq_of_val_eq length.symm) some_
      | cons => rfl
    rw [none_]
    exact finished (by simpa [bytes] using whole) small room sec
  by_cases zero : n = 0#u32
  · rw [ite_eq_left zero] at run
    cases same run
    subst zero
    have hn : 0 = e.passive.val.length+(if e.functions.val = [] then 0 else 1)+(if d = true then 1 else 0) := hn
    have none_ : e.functions.val = [] := by by_contra h; simp [h] at hn
    rw [ite_eq_left none_] at hn
    have d_ : d = false := by
      cases d with
      | false => rfl
      | true => rw [ite_eq_left rfl] at hn; omega
    have p_ : e.passive.val = [] := List.length_eq_zero_iff.mp (by omega)
    subst d_
    refine ⟨false,[],hd,.inl ⟨none_,rfl⟩,?_⟩
    rintro cs each rows rfl - -
    rw [p_] at each
    cases each
    simp [filled]
  · rw [ite_eq_right zero] at run
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨p2,num,run⟩ := bind_ok.mp run
    obtain ⟨⟨r,p3⟩,passives,run⟩ := bind_ok.mp run
    ask r as ⟨⟩ from run
    obtain ⟨b,hb,run⟩ := bind_ok.mp run
    have hb : b = decide (e.functions.val = []) := by
      cases same hb
      cases h : e.functions.val <;> simp [Slice.length,h]
    subst hb
    by_cases none_ : e.functions.val = []
    · rw [ite_eq_left (by simpa using none_)] at run
      obtain ⟨p4,last,run⟩ := bind_ok.mp run
      obtain ⟨out2,sec,run⟩ := bind_ok.mp run
      cases same run
      refine ⟨d,[],hd,.inl ⟨none_,rfl⟩,close clear num (fun cs each => ?_) sec (by simp [none_]) zero⟩
      rw [WasmTypeGroups.putAll_append]
      exact (write_passives_exact each passives).next (added last)
    · rw [ite_eq_right (by simpa using none_)] at run
      obtain ⟨⟨r,p4⟩,taken,run⟩ := bind_ok.mp run
      ask r as ⟨⟩ from run
      obtain ⟨p5,last,run⟩ := bind_ok.mp run
      obtain ⟨out2,sec,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨t,v,ht,hv,fit,wrote⟩ := write_active_exact few2 taken
      refine ⟨d,_,hd,.inr ⟨none_,t,v,ht,hv,fit,rfl⟩,close clear num (fun cs each => ?_) sec (by simp [none_]) zero⟩
      rw [WasmTypeGroups.putAll_append,WasmTypeGroups.putAll_append]
      refine (write_passives_exact each passives).next (Appends.next ?_ (added last))
      simpa [putAll] using wrote

#print axioms offset_exact
#print axioms count_exact
#print axioms write_exact
end WasmElementSection
