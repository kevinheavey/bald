import TraceOwn

/-! All rows of the joined table, in the order of their functions. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceStore TraceRow TraceMove TraceWrite TraceOwn
open SystemLink (Machine)
namespace TraceLoop
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Starts := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.U64 × Std.Usize))

/-- The bytes of a row's input. -/
noncomputable def dataOf (files : Slice bald_input_types.ObjectFile) (own : bald_input_types.InputSectionId) : Result (core.result.Result (Slice Std.U8) anyhow.Error) := do
  let fi ← bald_input_types.InputSectionId.impl.file own
  let i ← bald_input_types.FileId.index fi
  let of ← Slice.index_usize files i
  let si ← bald_input_types.InputSectionId.impl.section own
  let j ← bald_input_types.SectionId.index si
  bald_input_types.ObjectFile.section_bytes of j

theorem enumerated {iter next : Starts} {o}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.Usize)) iter = ok (o,next)) :
    (o = none ∧ iter.iter.slice.val.length ≤ iter.iter.i) ∨ ∃ x, o = some (iter.count,x) ∧
      iter.iter.slice.val[iter.iter.i]? = some x ∧ next.iter = ⟨iter.iter.slice,iter.iter.i+1⟩ ∧ (iter.count.val < Std.Usize.max → next.count.val = iter.count.val+1) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨x,rest⟩,took,run⟩ := bound run
  replace took : core.slice.iter.IteratorSliceIter.next iter.iter = ok (x,rest) := took
  unfold core.slice.iter.IteratorSliceIter.next at took
  split at took
  · rename_i inside
    cases ok_inj took
    obtain ⟨c,plus,run⟩ := bound run
    cases ok_inj run
    refine .inr ⟨_,rfl,?_,rfl,fun small => ?_⟩
    · simp only [Slice.len_val] at inside
      exact List.getElem?_eq_getElem inside
    · obtain ⟨z,s1,_,v⟩ := Straight.plusSize iter.count 1#usize (by show _+1 ≤ _; omega)
      rw [ok_inj (s1.symm.trans plus)] at v
      exact v
  · rename_i outside
    cases ok_inj took
    cases ok_inj run
    exact .inl ⟨rfl,by simpa using outside⟩

/-- What a row says about a function, apart from where it starts. -/
structure Tells where
  size : Nat
  count : Nat
  form : List Nat
  length : Nat
  steps : List Std.U8

/-- The rows that Bald has collected, and what they say. -/
structure Rows (m : Machine) (version front : Nat) (files : Slice bald_input_types.ObjectFile) (be : Bool) (fdes : List Fde) (made : List Synthetic) (tells : Nat → Tells) : Prop where
  input : ∀ i f, fdes[i]? = some f → f.at.val+32 ≤ Std.Usize.max ∧ f.fres.val+f.fre_len.val ≤ Std.Usize.max ∧ f.fre_len.val ≤ 2^40 ∧ f.fre_len.val = (tells i).length+front ∧
    ∀ data, dataOf files f.section = ok (.Ok data) →
      Reads m (file ⟨data,be⟩) version f.at.val f.fres.val (tells i).size (tells i).count (tells i).form (tells i).length ∧
        Stub.field data.val (f.fres.val+front) (tells i).length = (tells i).steps
  own : ∀ i f, made[i]? = some f → Proper version f ∧ tells (fdes.length+i) = ⟨f.size.val,f.fres.val.length/3,TraceOwn.own version f,f.fres.val.length,f.fres.val⟩

/-- A row is in the table, and says what it should about the function at `start`. -/
structure Put (m : Machine) (x : Reader) (version front base steps k offset start : Nat) (d : Tells) : Prop where
  place : SystemLink.Traces.signed (8*sizeAt version) (num x (28+k*SystemLink.Traces.stride version) (sizeAt version)) =
    (start : Int)-(if version = 3 then base+(28+k*SystemLink.Traces.stride version) else base : Nat)
  told : num x (28+k*SystemLink.Traces.stride version+sizeAt version+4) 4 = offset
  reads : Reads m (file x) version (28+k*SystemLink.Traces.stride version) (steps+offset) d.size d.count d.form d.length
  text : Stub.field x.bytes.val (steps+offset+front) d.length = d.steps
  inside : 28+k*SystemLink.Traces.stride version+SystemLink.Traces.stride version ≤ steps
  fit : steps+offset+d.length+front ≤ (file x).size

/-- The same table after a change elsewhere. -/
theorem Put.keep {m : Machine} {x y : Reader} {version front base steps k offset start : Nat} {d : Tells} (mix : version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5)
    (order : m.format.big = x.big_endian) (orders : y.big_endian = x.big_endian) (h : Put m x version front base steps k offset start d) {p q n : Nat}
    (rest : Else x.bytes.val y.bytes.val p (SystemLink.Traces.stride version) q n)
    (before : 28+k*SystemLink.Traces.stride version+SystemLink.Traces.stride version ≤ p) (less : p+SystemLink.Traces.stride version ≤ steps)
    (after : steps+offset+d.length+front ≤ q) : Put m y version front base steps k offset start d := by
  have size : (file y).size = (file x).size := by rw [file_size,file_size]; exact rest.long
  have size1 := h.fit
  have size2 := h.inside
  have like : ∀ a l, (a+l ≤ p ∨ steps ≤ a) → (a+l ≤ q) → a+l ≤ (file x).size → Alike y x a a l := by
    intro a l h1 h2 h3
    exact ⟨orders,by omega,h3,rest.same a l (by omega) (.inl h2)⟩
  have small : sizeAt version ≤ 8 ∧ 16 ≤ SystemLink.Traces.stride version := by
    rcases mix with ⟨e,_⟩ | ⟨e,_⟩ <;> subst e <;> decide
  have twenty_ : version = 2 → SystemLink.Traces.stride version = 20 := by intro e; subst e; rfl
  refine ⟨?_,?_,?_,?_,h.inside,by rw [size]; exact h.fit⟩
  · have := (like (28+k*SystemLink.Traces.stride version) (sizeAt version) (by omega) (by omega) (by omega)).num (i := 0) (k := sizeAt version) (by omega)
    rw [Nat.add_zero] at this
    rw [this]; exact h.place
  · have := (like (28+k*SystemLink.Traces.stride version+sizeAt version+4) 4 (by omega) (by omega) (by omega)).num (i := 0) (k := 4) (by omega)
    rw [Nat.add_zero] at this
    rw [this]; exact h.told
  · refine reads_move (order.trans orders.symm) (like _ 4 (by omega) (by omega) (by omega)) (fun e => ?_) ?_ h.reads
    · have := twenty_ e
      exact like _ 8 (by omega) (by omega) (by omega)
    · refine like _ _ (.inr (by omega)) ?_ ?_ <;> rcases mix with ⟨e,f⟩ | ⟨e,f⟩ <;> subst e f <;> simp at after size1 ⊢ <;> omega
  · rw [rest.same _ _ (.inr (by omega)) (.inl (by omega))]; exact h.text

theorem got {T : Type} {s : Slice T} {i : Std.Usize} {x} (run : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · rename_i y eq
    rw [← ok_inj run]; simpa using eq

theorem Else.trans {a b c : List Std.U8} {p s w q n : Nat} (inside : s ≤ w) (one : Else a b p s q 0) (two_ : Else b c (p+s) (w-s) q n) : Else a c p w q n :=
  ⟨two_.long.trans one.long,fun x k h1 h2 => by rw [two_.same x k (by omega) h2,one.same x k (by omega) (by omega)]⟩

theorem asked2 {α ε β : Type} {r : core.result.Result α ε} {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result β}
    {c : β} {P : Prop} (ran : (core.result.Result.Insts.CoreOpsTry.branch r >>= k) = ok c) (stop : ∀ e, k (.Break e) = ok c → P) : P ∨ ∃ v, r = .Ok v ∧ k (.Continue v) = ok c := by
  cases r with
  | Ok v => exact .inr ⟨v,rfl,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran⟩
  | Err e => exact .inl (stop _ (by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran))

theorem broken2 {F G β σ τ : Type} {f : core.convert.From G F} {e : core.result.Result Never F} {t : τ} {c : ControlFlow σ (core.result.Result β G × τ)}
    (ran : (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β f e >>= fun r => ok (.done (r,t))) = ok c) :
    ∃ e t', c = .done (.Err e,t') := by
  cases e with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
    obtain ⟨r,h,ran⟩ := bound ran
    obtain ⟨g,_,h⟩ := bound h
    cases ok_inj h
    exact ⟨g,t,(ok_inj ran).symm⟩

/-- One round: Bald writes the next row behind the others. -/
theorem written_round {m : Machine} {version front : Nat} {stride : Std.Usize} (shape : Shape version stride front) {files : Slice bald_input_types.ObjectFile} {be : Bool} (order : m.format.big = be)
    {v : alloc.vec.Vec Fde} {v1 : alloc.vec.Vec Synthetic} {tells : Nat → Tells} (rows : Rows m version front files be v.val v1.val tells) {base : Std.U64} {steps at_ : Std.Usize} {it : Starts}
    {t : Slice Std.U8} {count : Nat} (room : t.val.length+2^40 ≤ Std.Usize.max) (high : base.val+t.val.length < 2^63) (small : at_.val < 2^32) (begins : steps.val = 28+count*stride.val)
    (more : it.count.val < count) (inside : steps.val+at_.val ≤ t.val.length)
    {start : Std.U64} {index : Std.Usize} (next : it.iter.slice.val[it.iter.i]? = some (start,index)) (far : start.val < 2^63) {c}
    (ran : write_sorted_loop.body stride v v1 base files be steps it t at_ = ok c) :
    (∃ e t', c = .done (.Err e,t')) ∨ ∃ (it' : Starts) (t' : Slice Std.U8) (at' : Std.Usize), c = .cont (it',t',at') ∧ it'.iter = ⟨it.iter.slice,it.iter.i+1⟩ ∧ it'.count.val = it.count.val+1 ∧
      at'.val = at_.val+(tells index.val).length+front ∧ Else t.val t'.val (28+it.count.val*stride.val) stride.val (steps.val+at_.val) ((tells index.val).length+front) ∧
      Put m ⟨t',be⟩ version front base.val steps.val it.count.val at_.val start.val (tells index.val) := by
  unfold write_sorted_loop.body at ran
  obtain ⟨⟨o,it'⟩,step,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases enumerated step with ⟨_,out⟩ | ⟨x,is,got_,isIter,counts⟩
  · rw [List.getElem?_eq_none out] at next; cases next
  rw [next] at got_
  cases Option.some.inj got_
  subst is
  have strides : stride.val = SystemLink.Traces.stride version ∧ 16 ≤ stride.val ∧ stride.val ≤ 20 := by
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> decide
  have below : it.count.val*stride.val+stride.val ≤ count*stride.val := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ more
  have wide : count ≤ count*stride.val := Nat.le_mul_of_pos_right _ (by omega)
  have counts := counts (by omega)
  obtain ⟨i,s1,w1,v1_⟩ := Straight.timesSize it.count stride (by omega)
  obtain ⟨p,s2,w2,v2⟩ := Straight.plusSize HEADER i (by rw [show HEADER.val = 28 by unfold HEADER; rfl]; omega)
  rw [show HEADER.val = 28 by unfold HEADER; rfl,v1_] at v2
  dsimp only at ran
  take ran as s1 w1
  take ran as s2 w2
  obtain ⟨⟨r0,t1⟩,first,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked2 ran fun _ => broken2 with no | ⟨⟨⟩,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨xs,long,_,puts,far_⟩ := write_start_ok shape (by omega) far (by omega) first
  have small_ : sizeAt version ≤ 8 := by unfold sizeAt; split <;> decide
  have len1 : t1.val.length = t.val.length := by rw [puts]; exact put_length (by omega)
  have else1 : Else t.val t1.val p.val (sizeAt version) (steps.val+at_.val) 0 :=
    ⟨len1,fun a k h1 _ => by rw [puts]; exact put_other (by omega) (by omega)⟩
  have here : Stub.field t1.val p.val (sizeAt version) = xs := by rw [puts]; exact put_here (by omega) long
  obtain ⟨to_,s3,w3,v3⟩ := Straight.plusSize steps at_ (by omega)
  take ran as s3 w3
  replace ran := peel (m := lift _) rfl ran
  have offset : (UScalar.cast .U32 at_).val = at_.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  have mix : version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5 := by
    rcases shape with ⟨e1,_,e3⟩ | ⟨e1,_,e3⟩ <;> subst e1 e3 <;> simp
  -- What follows from the rest of the row.
  have finish : ∀ (n : Std.Usize) (t' : Slice Std.U8) (d : Tells), n.val = d.length+front → to_.val+n.val ≤ t1.val.length →
      Else t1.val t'.val (p.val+sizeAt version) (stride.val-sizeAt version) to_.val n.val →
      value be (Stub.field t'.val (p.val+sizeAt version+4) 4) = at_.val →
      Reads m (file ⟨t',be⟩) version p.val to_.val d.size d.count d.form d.length → Stub.field t'.val (to_.val+front) d.length = d.steps →
      Else t.val t'.val (28+it.count.val*stride.val) stride.val (steps.val+at_.val) (d.length+front) ∧ Put m ⟨t',be⟩ version front base.val steps.val it.count.val at_.val start.val d := by
    intro n t' d isN fit else2 told reads text
    have len2 : t'.val.length = t.val.length := else2.long.trans len1
    have size2 : (file ⟨t',be⟩).size = t.val.length := by rw [file_size]; exact len2
    have both : Else t.val t'.val p.val stride.val to_.val n.val := Else.trans (by omega) (by rw [v3]; exact else1) else2
    have pos : 28+it.count.val*SystemLink.Traces.stride version = p.val := by rw [v2,strides.1]
    refine ⟨by rw [← v2,← v3,← isN]; exact both,?_,?_,?_,?_,?_,?_⟩
    · rw [pos,num_value (by omega)]
      show SystemLink.Traces.signed _ (value be (Stub.field t'.val p.val (sizeAt version))) = _
      rw [else2.same p.val (sizeAt version) (.inl (by omega)) (.inl (by omega)),here]
      exact far_
    · rw [pos,num_value (by omega)]; exact told
    · rw [pos,← v3]; exact reads
    · rw [← v3]; exact text
    · rw [← strides.1]; omega
    · omega
  obtain ⟨o,found,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have found : v.val[index.val]? = o := by
    rw [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fde) v.deref index = ok v.val[index.val]? by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]] at found
    exact ok_inj found
  cases o with
  | some f =>
    obtain ⟨room1,room2,room3,long1,tell⟩ := rows.input _ _ found
    obtain ⟨fi,h1,ran⟩ := bound ran
    obtain ⟨i3,h2,ran⟩ := bound ran
    obtain ⟨of,h3,ran⟩ := bound ran
    obtain ⟨si,h4,ran⟩ := bound ran
    obtain ⟨i4,h5,ran⟩ := bound ran
    obtain ⟨r1,h6,ran⟩ := bound ran
    rcases asked2 ran fun _ => broken2 with no | ⟨data,is,rest⟩
    · exact .inl no
    clear ran; rename' rest => ran
    subst is
    obtain ⟨tell,text_⟩ := tell data (by unfold dataOf; simp only [h1,h2,h3,h4,h5,bind_ok]; exact h6)
    obtain ⟨⟨n,t'⟩,wrote,rest⟩ := bound ran
    clear ran; rename' rest => ran
    obtain ⟨isN,fit1,fit2,fit3,fit4,else2,same4,told,rest4,all4⟩ := write_input_ok shape (by omega) room1 (by omega) (by omega) room2 wrote
    have total : n.val = (tells index.val).length+front := by rw [isN]; exact long1
    have reads : Reads m (file ⟨t',be⟩) version p.val to_.val (tells index.val).size (tells index.val).count (tells index.val).form (tells index.val).length := by
      have datas : (file ⟨data,be⟩).size = data.val.length := by rw [file_size]
      have size2 : (file ⟨t',be⟩).size = t'.val.length := by rw [file_size]
      have len2 := else2.long
      refine reads_move (y := ⟨data,be⟩) order ⟨rfl,by omega,by omega,same4⟩ (fun e => ?_) ?_ tell
      · have wide_ : stride.val = 20 := by rw [strides.1,e]; rfl
        have := fit4 e
        exact ⟨rfl,by omega,by omega,rest4 e⟩
      · have : (tells index.val).length+(if version = 3 then 5 else 0) = n.val := by
          rw [total]; rcases mix with ⟨e,g⟩ | ⟨e,g⟩ <;> rw [e,g] <;> rfl
        rw [this]
        exact ⟨rfl,by omega,by omega,all4⟩
    have text : Stub.field t'.val (to_.val+front) (tells index.val).length = (tells index.val).steps := by
      rw [← text_,field_part (n := n.val) (by omega),field_part (l := data.val) (n := n.val) (by omega),all4]
    obtain ⟨last1,last2⟩ := finish n t' _ total fit1 else2 (told.trans offset) reads text
    obtain ⟨at',s4,w4,v4⟩ := Straight.plusSize at_ n (by omega)
    take ran as s4 w4
    exact .inr ⟨it',t',at',(ok_inj ran).symm,isIter,counts,by rw [v4,total]; omega,last1,last2⟩
  | none =>
    have behind : v.val.length ≤ index.val := by simpa using found
    have lens : (alloc.vec.Vec.len v).val = v.val.length := by simp
    obtain ⟨j,s4,w4,v4⟩ := Straight.minusSize index (alloc.vec.Vec.len v) (by omega)
    take ran as s4 w4
    obtain ⟨f,h1,rest⟩ := bound ran
    clear ran; rename' rest => ran
    have own_ : v1.val[j.val]? = some f := by
      rw [alloc.vec.Vec.index_slice_index] at h1
      unfold alloc.vec.Vec.index_usize at h1
      split at h1
      · simp at h1
      · rename_i y eq
        rw [← ok_inj h1]; simpa using eq
    obtain ⟨proper,tell⟩ := rows.own _ _ own_
    rw [show v.val.length+j.val = index.val by omega] at tell
    have few := proper.few
    obtain ⟨⟨n,t'⟩,wrote,rest⟩ := bound ran
    clear ran; rename' rest => ran
    have result : n.val = f.fres.val.length+front ∧ to_.val+n.val ≤ t1.val.length ∧ Else t1.val t'.val (p.val+sizeAt version) (stride.val-sizeAt version) to_.val n.val ∧
        value be (Stub.field t'.val (p.val+sizeAt version+4) 4) = (UScalar.cast .U32 at_).val ∧
        Reads m (file ⟨t',be⟩) version p.val to_.val f.size.val (f.fres.val.length/3) (own version f) f.fres.val.length ∧ Stub.field t'.val (to_.val+front) f.fres.val.length = f.fres.val := by
      rcases shape with ⟨e1,e2,e3⟩ | ⟨e1,e2,e3⟩ <;> subst e1 e2 e3
      · exact write_synthetic2_ok order (by omega) (by rw [twenty] at *; omega) (by omega) proper wrote
      · exact write_synthetic3_ok order (by omega) (by rw [sixteen] at *; omega) (by omega) proper wrote
    obtain ⟨total,fit1,else2,told,reads,text⟩ := result
    have total : n.val = (tells index.val).length+front := by rw [tell]; exact total
    obtain ⟨last1,last2⟩ := finish n t' (tells index.val) total fit1 else2 (told.trans offset) (by rw [tell]; exact reads) (by rw [tell]; exact text)
    obtain ⟨at',s5,w5,v5⟩ := Straight.plusSize at_ n (by omega)
    take ran as s5 w5
    exact .inr ⟨it',t',at',(ok_inj ran).symm,isIter,counts,by rw [v5,total]; omega,last1,last2⟩

/-- Bytes in front of row `k`'s steps, among all steps. -/
def before (front : Nat) (tells : Nat → Tells) (starts : List (Std.U64 × Std.Usize)) (k : Nat) : Nat :=
  ((starts.take k).map fun s => (tells s.2.val).length+front).sum

theorem before_next {front : Nat} {tells : Nat → Tells} {starts : List (Std.U64 × Std.Usize)} {k : Nat} {s} (h : starts[k]? = some s) :
    before front tells starts (k+1) = before front tells starts k+((tells s.2.val).length+front) := by
  unfold before
  rw [List.take_add_one,h]; simp

theorem before_mono {front : Nat} {tells : Nat → Tells} {starts : List (Std.U64 × Std.Usize)} {j k : Nat} (h : j ≤ k) :
    before front tells starts j ≤ before front tells starts k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold before
  rw [List.take_add]; simp

/-- All rows are in the table that Bald writes, in the order of `starts`, and the header stays. -/
theorem written_loop {m : Machine} {version front : Nat} {stride : Std.Usize} (shape : Shape version stride front) {files : Slice bald_input_types.ObjectFile} {be : Bool} (order : m.format.big = be)
    {v : alloc.vec.Vec Fde} {v1 : alloc.vec.Vec Synthetic} {tells : Nat → Tells} (rows : Rows m version front files be v.val v1.val tells) {base : Std.U64} {steps : Std.Usize}
    {starts : Slice (Std.U64 × Std.Usize)} {size : Nat} (room : size+2^40 ≤ Std.Usize.max) (high : base.val+size < 2^63) (begins : steps.val = 28+starts.val.length*stride.val)
    (whole : steps.val+before front tells starts.val starts.val.length = size) (small : before front tells starts.val starts.val.length < 2^32)
    (far : ∀ s ∈ starts.val, s.1.val < 2^63) {t' : Slice Std.U8} :
    ∀ (n k : Nat) (it : Starts) (t : Slice Std.U8) (at_ : Std.Usize), starts.val.length = k+n → it.iter = ⟨starts,k⟩ → it.count.val = k → t.val.length = size →
      at_.val = before front tells starts.val k →
      (∀ j s, j < k → starts.val[j]? = some s → Put m ⟨t,be⟩ version front base.val steps.val j (before front tells starts.val j) s.1.val (tells s.2.val)) →
      loop (fun (x : Starts × Slice Std.U8 × Std.Usize) => write_sorted_loop.body stride v v1 base files be steps x.1 x.2.1 x.2.2) (it,t,at_) = ok (.Ok (),t') →
      t'.val.length = size ∧ Stub.field t'.val 0 28 = Stub.field t.val 0 28 ∧
      ∀ j s, starts.val[j]? = some s → Put m ⟨t',be⟩ version front base.val steps.val j (before front tells starts.val j) s.1.val (tells s.2.val) := by
  have mix : version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5 := by
    rcases shape with ⟨e1,_,e3⟩ | ⟨e1,_,e3⟩ <;> subst e1 e3 <;> simp
  have strides : stride.val = SystemLink.Traces.stride version := by
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> decide
  intro n
  induction n with
  | zero =>
    intro k it t at_ len isIter count long at_is done_ ran
    have body : write_sorted_loop.body stride v v1 base files be steps it t at_ = ok (.done (.Ok (),t)) := by
      have none_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.Usize)) it = ok (none,it) := by
        have out : ¬it.iter.i < it.iter.slice.val.length := by rw [isIter]; dsimp only; omega
        have inner : core.slice.iter.IteratorSliceIter.next it.iter = ok (none,it.iter) := by
          unfold core.slice.iter.IteratorSliceIter.next
          rw [dite_eq_right (by simpa using out)]
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        show (core.slice.iter.IteratorSliceIter.next it.iter >>= _) = _
        rw [inner]; simp
      unfold write_sorted_loop.body
      rw [none_,bind_ok]; rfl
    rw [LoopRounds.last body] at ran
    cases ok_inj ran
    refine ⟨long,rfl,fun j s h => done_ j s ?_ h⟩
    have := (List.getElem?_eq_some_iff.mp h).1; omega
  | succ n ih =>
    intro k it t at_ len isIter count long at_is done_ ran
    have lt : k < starts.val.length := by omega
    obtain ⟨⟨start,index⟩,here⟩ : ∃ s, starts.val[k]? = some s := ⟨_,List.getElem?_eq_getElem lt⟩
    have next : it.iter.slice.val[it.iter.i]? = some (start,index) := by rw [isIter]; exact here
    have mono := before_mono (front := front) (tells := tells) (starts := starts.val) (show k ≤ starts.val.length by omega)
    have one : ∀ c, write_sorted_loop.body stride v v1 base files be steps it t at_ = ok c → _ := fun c =>
      written_round shape order rows (count := starts.val.length) (by omega) (by omega) (by omega) begins (by omega) (by omega) next (far _ (List.mem_of_getElem? here))
    rcases round ran with body | ⟨⟨it2,t2,at2⟩,body,rest⟩ <;>
      rcases one _ body with ⟨_,_,no⟩ | ⟨it3,t3,at3,is,isIter3,count3,at3is,else3,put⟩
    · cases no
    · cases is
    · cases no
    cases is
    have after := before_next (front := front) (tells := tells) here
    dsimp only at after
    rw [count] at else3 put count3
    have below : k*stride.val+stride.val ≤ starts.val.length*stride.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
    have keep_ : ∀ j s, j < k+1 → starts.val[j]? = some s → Put m ⟨t2,be⟩ version front base.val steps.val j (before front tells starts.val j) s.1.val (tells s.2.val) := by
      intro j s h g
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · have old := done_ j s h g
        refine Put.keep (x := ⟨t,be⟩) mix order rfl old (by rw [strides] at else3; exact else3) ?_ ?_ ?_
        · have := Nat.mul_le_mul_right (SystemLink.Traces.stride version) (show j+1 ≤ k from h)
          rw [Nat.add_mul,Nat.one_mul] at this
          omega
        · rw [← strides]; omega
        · have := before_mono (front := front) (tells := tells) (starts := starts.val) (show j+1 ≤ k from h)
          rw [before_next g] at this; omega
      · rw [here] at g; cases g
        rw [← at_is]; exact put
    obtain ⟨a1,a2,a3⟩ := ih (k+1) it2 t2 at2 (by omega) (by rw [isIter3,isIter]) count3 (else3.long.trans long) (by omega) keep_ rest
    exact ⟨a1,a2.trans (else3.same 0 28 (.inl (by omega)) (.inl (by omega))),a3⟩

#print axioms written_round
#print axioms written_loop
end TraceLoop
