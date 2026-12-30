import WasmParseRelocs
import WasmParseModule
import WasmParseObject

/-! Which function, segment or custom section a list of relocations is for. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Fixup SymbolKind)
open WasmLink.Parse (Increasing)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev CustomPart := bald_wasm_object.object.Custom
abbrev Decoded := bald_wasm_input_relocs.input_relocs.Decoded

theorem index_mut_ok {α : Type} (s : Slice α) (i : Std.Usize) (x : α) (at_ : s.val[i.val]? = some x) :
    Slice.index_mut_usize s i = ok (x,Slice.set s i) := by
  have at_ : s[i]? = some x := at_
  simp [Slice.index_mut_usize,Slice.index_usize,at_]

theorem get_ok {α : Type} (s : Slice α) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  by_cases h : i.val < s.val.length <;> simp [core.slice.Slice.get,core.slice.index.Usize.get,h]

/-- The chunks of an object that a list for a section of kind `n` applies to, before and after. -/
def Changed (customs : List (Option Std.Usize)) (target : Nat) (o o' : Object) (n : Std.U8) (P : Slice Part → Slice Part → Prop) : Prop :=
  (n = 10#u8 ∧ ∃ v, o' = { o with code := v } ∧ P (alloc.vec.Vec.deref o.code) (alloc.vec.Vec.deref v)) ∨
  (n = 11#u8 ∧ ∃ v, o' = { o with data := v } ∧ P (alloc.vec.Vec.deref o.data) (alloc.vec.Vec.deref v)) ∨
  (n = 0#u8 ∧ ∃ i c c' v one one', customs[target]? = some (some i) ∧ o.custom.val[i.val]? = some c ∧ o' = { o with custom := v } ∧
    v.val = o.custom.val.set i.val { c with chunk := c' } ∧ one.val = [c.chunk] ∧ one'.val = [c'] ∧ P one one')

/-- The chunks can take relocations. -/
structure Ready (chunks : Slice Part) : Prop where
  laid : Laid chunks
  fresh : ∀ c ∈ chunks.val, ¬ c.relocs.start.val < c.relocs.end.val

/-- `decode_list` returns. What it leaves is as `good` says, or Bald refuses the file, or needs wide records and leaves an object as `halt` says. -/
def Ends {T : Type} (run : Result (Answer Bool × Object × Slice Bool × Decoded T)) (good : Object → Slice Bool → Decoded T → Prop) (halt : Object → Prop) : Prop :=
  ∃ x o seen out, run = ok (x,o,seen,out) ∧ ((x = .Ok true ∧ good o seen out) ∨ (∃ e, x = .Err e) ∨ x = .Ok false ∧ halt o)

theorem Ends.as {T : Type} {run run' : Result (Answer Bool × Object × Slice Bool × Decoded T)} {good : Object → Slice Bool → Decoded T → Prop} {halt : Object → Prop}
    (h : Ends run good halt) (e : run' = run) : Ends run' good halt := e ▸ h

/-- A branch of `decode_list`, whose list `h` describes. -/
macro "branch" h:ident run:ident held:ident full:ident set_:ident good:term:max halt:term:max : tactic => `(tactic| (
  refine Ends.as ?_ (Straight.pass $run _)
  rcases $h:ident with ⟨x_,bytes_,pos_,$held:ident⟩ | ⟨e,x_⟩ | ⟨x_,halted⟩ <;> subst x_
  · refine Ends.as ?_ (Straight.pass rfl _)
    refine Ends.as ?_ (ite_eq_left rfl)
    refine Ends.as ?_ (Straight.pass (finish_ok _ (by rw [pos_,bytes_]; exact $full)) _)
    refine Ends.as ?_ (Straight.pass rfl _)
    exact ⟨_,_,_,_,rfl,.inl ⟨rfl,$set_,$good⟩⟩
  · exact ⟨_,_,_,_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),.inr (.inl ⟨_,rfl⟩)⟩
  · exact ⟨_,_,_,_,(Straight.pass rfl _).trans (ite_eq_right (by decide)),.inr (.inr ⟨rfl,$halt halted⟩)⟩))

theorem deref_mut_ok {T : Type} (v : alloc.vec.Vec T) : ∃ back, alloc.vec.Vec.deref_mut v = (alloc.vec.Vec.deref v,back) ∧
    ∀ s, alloc.vec.Vec.deref (back s) = s := by
  refine ⟨fun s => { slice := s },?_,fun s => Slice.ext _ _ (deref_val _)⟩
  unfold alloc.vec.Vec.deref_mut alloc.vec.Vec.deref
  exact congrArg (fun x => (x,fun s => ({ slice := s } : alloc.vec.Vec T))) (Slice.ext _ _ (Slice.from_val _ _)).symm

theorem index_mut_vec {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T) (at_ : v.val[i.val]? = some x) :
    ∃ back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x,back) ∧ ∀ y, (back y).val = v.val.set i.val y := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.1 at_
  obtain ⟨⟨x',put⟩,write,at_,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v.slice i inside)
  obtain rfl : x' = x := at_.trans is
  refine ⟨fun k => ⟨v.slice.set i k⟩,?_,fun k => ?_⟩
  · simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,write]
    erw [bind_tc_ok]
    rfl
  · exact Slice.set_val_eq ..

theorem one_place {a b : Slice Part} {c : Part} (h : places b = places a) (one : a.val = [c]) (d : Part) : b.val = [b.val.headD d] := by
  have : b.val.length = 1 := by simpa [places,one] using congrArg List.length h
  match e : b.val, this with
  | [x], _ => rfl

theorem list_meet {R T : Type} {inst : bald_wasm_object.object.relocations.Representation R T} {fits : Int → Bool}
    {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop} (encodes : Encodes inst fits means) {o : Object} {sections_ b : Slice Std.U8}
    {customs : Slice (Option Std.Usize)} {seen : Slice Bool} {out : Decoded T} {kinds : List SymbolKind} (kinds_ : Kinds (alloc.vec.Vec.deref o.symbols) kinds)
    {target p : Nat} (h1 : Codec.u32.get (bytes b.val) 0 = .ok (target,p)) {ys : _root_.Array Fixup}
    (h2 : WasmLink.vec WasmLink.relocEntry (bytes b.val) p = .ok (ys,(bytes b.val).size)) (up : Increasing ys.toList)
    {n : Std.U8} (sect : sections_.val[target]? = some n) {known : Bool} (seen_ : seen.val[target]? = some known)
    (code : n = 10#u8 → Ready (alloc.vec.Vec.deref o.code)) (data : n = 11#u8 → Ready (alloc.vec.Vec.deref o.data))
    (custom : n = 0#u8 → ∃ found, customs.val[target]? = some found ∧ ∀ i, found = some i → ∃ c, o.custom.val[i.val]? = some c ∧ ∀ s : Slice Part, s.val = [c.chunk] → Ready s)
    (which : n = 10#u8 ∨ n = 11#u8 ∨ n = 0#u8) {types : Std.Usize} (types_ : bald_wasm_types.types.InputTypes.len o.type_info = ok types)
    (few : o.code.val.length + o.data.val.length + o.defined_globals.val.length + o.custom.val.length ≤ Std.Usize.max)
    (room : out.records.val.length + b.val.length ≤ Std.Usize.max) (room' : out.extra_runs.val.length + b.val.length ≤ Std.Usize.max) :
    Ends (bald_wasm_input_relocs.input_relocs.decode_list inst o sections_ customs b seen out) (fun o' seen' out' => seen'.val = seen.val.set target true ∧
      (Changed customs.val target o o' n (fun chunks chunks' => ListHeld means n chunks { out with overlap := out.overlap || known } ys.toList chunks' out' (bytes b.val).size) ∨
        n = 0#u8 ∧ customs.val[target]? = some none ∧ ys = #[] ∧ o' = o ∧ out' = { out with overlap := out.overlap || known }))
      fun o' => Changed customs.val target o o' n fun chunks chunks' => ∃ ws, ws <+: ys.toList ∧ (∃ f ∈ ws, fits f.addend = false) ∧ Marked chunks ws chunks' := by
  unfold bald_wasm_input_relocs.input_relocs.decode_list
  obtain ⟨x,run,⟨r1,same,at_,v,rfl,is⟩ | ⟨e,s,rfl⟩⟩ := (u32_reads ⟨b,0#usize⟩).meets target p h1
  swap
  · exact ⟨_,_,_,_,(Straight.pass rfl _).trans ((Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl))),.inr (.inl ⟨_,rfl⟩)⟩
  have vt : (UScalar.cast .Usize v).val = target := by rw [index_val]; exact is
  have fetch : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) sections_ (UScalar.cast .Usize v) = ok (some n) := by
    rw [get_ok,vt,sect]
  have mark := index_mut_ok seen (UScalar.cast .Usize v) known (by rw [vt]; exact seen_)
  have set_ : (Slice.set seen (UScalar.cast .Usize v) true).val = seen.val.set target true := by simp [vt]
  obtain ⟨global,sum1,wsum1,g1⟩ := Straight.plusSize (alloc.vec.Vec.len o.code) (alloc.vec.Vec.len o.data) (by simp; omega)
  obtain ⟨custom_,sum2,wsum2,g2⟩ := Straight.plusSize global (alloc.vec.Vec.len o.defined_globals) (by rw [g1]; simp; omega)
  refine Ends.as ?_ (Straight.pass rfl _)
  refine Ends.as ?_ (Straight.pass run _)
  refine Ends.as ?_ (Straight.pass rfl _)
  refine Ends.as ?_ (Straight.pass rfl _)
  refine Ends.as ?_ (Straight.pass fetch _)
  refine Ends.as ?_ (Straight.pass rfl _)
  refine Ends.as ?_ (Straight.pass rfl _)
  refine Ends.as ?_ (Straight.pass mark _)
  dsimp only
  first
    | refine Ends.as ?_ (Straight.pass sum1 _)
      refine Ends.as ?_ (Straight.pass sum2 _)
    | refine Ends.as ?_ (Straight.pass (congrArg ok wsum1) _)
      refine Ends.as ?_ (Straight.pass (congrArg ok wsum2) _)
  refine Ends.as ?_ (Straight.pass types_ _)
  have full : (bytes b.val).size = r1.bytes.val.length := (bytes_size _).trans (by rw [same])
  have reads : WasmLink.vec WasmLink.relocEntry (input r1) r1.pos.val = .ok (ys,(bytes b.val).size) := by rw [input,same,at_]; exact h2
  have rooms : ({ out with overlap := out.overlap || known } : Decoded T).records.val.length + r1.bytes.val.length ≤ Std.Usize.max ∧
      ({ out with overlap := out.overlap || known } : Decoded T).extra_runs.val.length + r1.bytes.val.length ≤ Std.Usize.max := by rw [same]; exact ⟨room,room'⟩
  rcases which with rfl | rfl | rfl
  · have ready := code rfl
    obtain ⟨x,r2,ch,out1,run2,h⟩ := relocs_meet (z := ⟨inst,alloc.vec.Vec.deref o.symbols,types,10#u8,0#usize⟩) encodes kinds_ ready.laid ready.fresh
      (by simp) rooms.1 rooms.2 reads up
    obtain ⟨back,split,is_⟩ := deref_mut_ok o.code
    refine Ends.as ?_ (Straight.pass (x := alloc.vec.Vec.deref_mut o.code) rfl _)
    rw [split]
    branch h run2 held full set_ (.inl (.inl ⟨rfl,_,rfl,by rw [is_]; exact held⟩)) (fun h => .inl ⟨rfl,_,rfl,by rw [is_]; exact h⟩)
  · have ready := data rfl
    obtain ⟨x,r2,ch,out1,run2,h⟩ := relocs_meet (z := ⟨inst,alloc.vec.Vec.deref o.symbols,types,11#u8,alloc.vec.Vec.len o.code⟩) encodes kinds_ ready.laid ready.fresh
      (by rw [deref_val]; simp; omega) rooms.1 rooms.2 reads up
    obtain ⟨back,split,is_⟩ := deref_mut_ok o.data
    refine Ends.as ?_ (Straight.pass (x := alloc.vec.Vec.deref_mut o.data) rfl _)
    rw [split]
    branch h run2 held full set_ (.inl (.inr (.inl ⟨rfl,_,rfl,by rw [is_]; exact held⟩))) (fun h => .inr (.inl ⟨rfl,_,rfl,by rw [is_]; exact h⟩))
  · obtain ⟨found,at2,each_⟩ := custom rfl
    have look : Slice.index_usize customs (UScalar.cast .Usize v) = ok found := by
      have : customs[UScalar.cast .Usize v]? = some found := by change customs.val[(UScalar.cast .Usize v).val]? = _; rw [vt]; exact at2
      simp [Slice.index_usize,this]
    refine Ends.as ?_ (Straight.pass look _)
    cases found with
    | none =>
      dsimp only
      obtain ⟨count,q,first,rest⟩ := WasmLink.Parse.get_bind.1 reads
      obtain ⟨x,run2,⟨r2,_,_,c,rfl,ic⟩ | ⟨e,s,rfl⟩⟩ := (u32_reads r1).meets count q first
      swap
      · exact ⟨_,_,_,_,(Straight.pass run2 _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),.inr (.inl ⟨_,rfl⟩)⟩
      refine Ends.as ?_ (Straight.pass run2 _)
      refine Ends.as ?_ (Straight.pass rfl _)
      dsimp only
      refine Ends.as ?_ (Straight.pass (not_ok _) _)
      by_cases zero : c = 0#u32
      · refine Ends.as ?_ (ite_eq_right (by simp [zero]))
        have none_ : ys = #[] := by
          have : count = 0 := by rw [← ic,zero]; rfl
          subst this
          cases rest; rfl
        exact ⟨_,_,_,_,rfl,.inl ⟨rfl,set_,.inr ⟨rfl,at2,none_,rfl,rfl⟩⟩⟩
      · refine Ends.as ?_ (ite_eq_left (by simp [zero]))
        exact ⟨_,_,_,_,(Straight.pass rfl _).trans (Straight.pass rfl _),.inr (.inl ⟨_,rfl⟩)⟩
    | some i =>
      dsimp only
      obtain ⟨c,at3,ready⟩ := each_ i rfl
      have small : i.val < o.custom.val.length := (List.getElem?_eq_some_iff.mp at3).1
      obtain ⟨back,borrow,is_⟩ := index_mut_vec o.custom i c at3
      refine Ends.as ?_ (Straight.pass borrow _)
      obtain ⟨one,single,wrap⟩ : ∃ one : Slice Part, one.val = [c.chunk] ∧ core.slice.raw.from_mut c.chunk = ok (one,fun s => s.val.headD c.chunk) := ⟨_,rfl,rfl⟩
      refine Ends.as ?_ (Straight.pass wrap _)
      obtain ⟨base,sum3,wsum3,g3⟩ := Straight.plusSize custom_ i (by rw [g2,g1]; simp; omega)
      first
        | refine Ends.as ?_ (Straight.pass sum3 _)
        | refine Ends.as ?_ (Straight.pass (congrArg ok wsum3) _)
      have ready := ready one single
      obtain ⟨x,r2,ch,out1,run2,h⟩ := relocs_meet (z := ⟨inst,alloc.vec.Vec.deref o.symbols,types,0#u8,base⟩) encodes kinds_ ready.laid ready.fresh
        (by rw [single,g3,g2,g1]; simp; omega) rooms.1 rooms.2 reads up
      branch h run2 held full set_ (.inl (.inr (.inr ⟨rfl,i,c,_,_,one,ch,at2,at3,rfl,is_ _,single,one_place held.places_ single _,held⟩))) (fun h => .inr (.inr ⟨rfl,i,c,_,_,one,ch,at2,at3,rfl,is_ _,single,one_place h.choose_spec.2.2.same single _,h⟩))

#print axioms list_meet
end WasmParse
