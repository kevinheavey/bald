import WasmShortenFill
import ParLaws
import WasmRun
import WasmFieldCopy

/-! `rewrite` as a whole for `--compress-relocations`: it finds the padded number of each field, and returns the body that the Lean linker writes
with short ones. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_compress LinkBytes WasmLink WasmRun
namespace WasmShorten
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {T I : Type} (inst : core.iter.traits.collect.IntoIterator T bald_wasm_object.object.Reloc I)

/-- The place of a relocation, as far as shortening is concerned. -/
def spot (r : bald_wasm_object.object.Reloc) : Fixup := ⟨r.offset.val, r.kind.val, .symbol 0, 0⟩

/-- One more relocation, and what is found in its field. -/
theorem Reads.append {b : Slice Std.U8} {fs gs : List Fixup} {l m : List Edit} (h : Reads b fs l) (more : Reads b gs m) : Reads b (fs ++ gs) (l ++ m) := by
  induction h with
  | nil => exact more
  | fixed known leb _ ih => exact .fixed known leb ih
  | leb known leb same start stop cut read _ ih => exact .leb known leb same start stop cut read ih

/-- Ordered edits begin in order. -/
theorem Ordered.sorted {n : Nat} : ∀ {l : List Edit} {p}, Ordered n p l → (∀ e ∈ l, p ≤ e.1.val) ∧ l.Pairwise fun a b => a.1.val ≤ b.1.val
  | [], _, _ => ⟨nofun, .nil⟩
  | (s, e, x) :: l, p, h => by
    obtain ⟨here, later⟩ := h
    obtain ⟨after, sorted⟩ := later.sorted
    have one : p ≤ s.val := here.1
    have two : s.val ≤ e.val := here.2.1
    refine ⟨List.forall_mem_cons.mpr ⟨one, fun y mem => by have := after y mem; omega⟩, .cons (fun y mem => ?_) sorted⟩
    have := after y mem
    show s.val ≤ y.1.val
    omega

/-- The sort by start leaves them as they are. -/
theorem sort_run {s : Slice Edit} (h : s.val.Pairwise fun a b => a.1.val ≤ b.1.val) :
    alloc.slice.Slice.sort_by_key (compress.rewrite.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TupleUsizeUsizeEncodingUsize inst)
      core.cmp.OrdUsize s () = ok s := by
  obtain ⟨t, run, is⟩ := ParLaws.stable_ok (s := s) (ParLaws.order_nat (fun e : Edit => e.1.val) (cmp := fun a b => do
    let (x, _) ← compress.rewrite.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TupleUsizeUsizeEncodingUsize.call_mut inst () a
    let (y, _) ← compress.rewrite.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TupleUsizeUsizeEncodingUsize.call_mut inst () b
    core.cmp.OrdUsize.cmp x y) (xs := s.val) fun a _ b _ => by
      obtain ⟨a, _, _⟩ := a
      obtain ⟨b, _, _⟩ := b
      change Std.bind (ok (a, _)) (fun x => Std.bind (ok (b, _)) fun y => core.cmp.OrdUsize.cmp x.1 y.1) = _
      simp only [bind_ok])
  refine Eq.trans run (congrArg ok ((Slice.eq_iff ..).mpr ?_))
  rw [is]
  refine List.mergeSort_of_pairwise (h.imp fun {a_ b_} le => ?_)
  show (!decide (b_.1.val < a_.1.val)) = true
  rw [decide_eq_false (Nat.not_lt.mpr le)]
  rfl

theorem unsigned_short : ∀ {k n : Nat}, n < 128^(k+1) → (CoreLink.putUnsigned n).size ≤ k+1
  | 0, n, h => by rw [CoreLink.putUnsigned, ite_eq_left (by omega)]; simp
  | k+1, n, h => by
    rw [CoreLink.putUnsigned]
    split
    · simp
    · have := unsigned_short (k := k) (n := n/128) (by rw [Nat.pow_succ] at h; omega)
      rw [ByteArray.size_append, CoreLink.size_single]; omega

theorem signed_short : ∀ {k : Nat} {n : Int}, -64*128^k ≤ n → n < 64*128^k → (CoreLink.putSigned n).size ≤ k+1
  | 0, n, low, high => by rw [CoreLink.putSigned, ite_eq_left (by omega)]; simp
  | k+1, n, low, high => by
    rw [CoreLink.putSigned]
    split
    · simp
    · rw [Int.pow_succ] at low high
      have := signed_short (k := k) (n := n/128) (by omega) (by omega)
      rw [ByteArray.size_append, CoreLink.size_single]; omega

/-- A short number takes at most ten bytes. -/
theorem code_small (x : _root_.bald_wasm_reloc_field.Number) : (code (number x)).size ≤ 10 := by
  cases x with
  | Unsigned v => exact unsigned_short (k := 9) (by have := v.hBounds; simp at this; omega)
  | Signed v =>
    have := v.hBounds
    exact signed_short (k := 9) (n := v.val) (by simp at this; omega) (by simp at this; omega)

/-- Each field has at least half as many bytes as its short number. -/
theorem Reads.growth {b : Slice Std.U8} {fs : List Fixup} {l : List Edit} {n : Nat} (h : Reads b fs l) :
    ∀ {p}, p ≤ n → Ordered n p l → WasmShorten.growth l + l.length + 3*p ≤ 3*n := by
  induction h with
  | nil => intro p le _; simp [WasmShorten.growth]; omega
  | fixed _ _ _ ih => exact ih
  | @leb fx r rest l kind field s e m known leb _ start stop _ _ _ ih =>
    intro p le ⟨⟨a, c, d⟩, later⟩
    have := ih d later
    have small := code_small m
    have wide : 5 ≤ r.field.width := by unfold Field.width; rw [leb]; cases r.field.wide <;> simp
    simp only [WasmShorten.growth, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem context_ok {α : Type} {o : Option α} {m : Str} {r} (h : core.option.Option.Insts.AnyhowContextTNever.context
    (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o m = ok r) : (∃ x, o = some x ∧ r = .Ok x) ∨ ∃ e, r = .Err e := by
  cases same h
  cases o with
  | none => exact .inr ⟨_, rfl⟩
  | some x => exact .inl ⟨x, rfl, rfl⟩

/-- The loop that reads the fields, and all that follows it. -/
theorem gather_ok {b0 : ByteArray} {b : Slice Std.U8} {value : Fixup → CoreLink.Result Int} (small : b.val.length < 2^32)
    (bits : 2^34 ≤ Std.Usize.max) {i} {rs : List bald_wasm_object.object.Reloc}
    (all : (core.iter.traits.iterator.IteratorFilter inst.iteratorInst
      (compress.rewrite.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelocBool inst)).Yields i rs)
    (known : ∀ r ∈ rs, (rule r.kind.val).isSome = true) {edits : alloc.vec.Vec Edit} {before : List Fixup}
    (filled : Filled b0 (bytes b.val) value 0 (before ++ rs.map spot)) (reads : Reads b before edits.val)
    {out : Buffer} {loc} (run : compress.rewrite_loop0 inst i b edits = ok (.Ok (out, loc))) :
    fillFields true b0 (before ++ rs.map spot).toArray value = .ok (bytes out.val) := by
  induction all generalizing edits before with
  | @nil s t stop =>
    unfold compress.rewrite_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold compress.rewrite_loop0.body at hx
    rw [show core.iter.adapters.filter.Filter.next inst.iteratorInst _ s = _ from stop, bind_ok] at hx
    dsimp only at hx
    rw [List.map_nil, List.append_nil] at filled ⊢
    have order := (fill b0 b value reads 0 0 ByteArray.empty (Nat.le_refl _) (Nat.zero_le _) filled).1
    unbind hx with ⟨sl, back⟩, h1
    simp only [alloc.vec.Vec.deref_mut] at h1
    cases same h1
    unbind hx with s1, h2
    cases same ((sort_run inst (by exact order.sorted.2)).symm.trans h2)
    unbind hx with it, h3
    have size : b.val.length ≤ Std.Usize.max := b.property
    have total := reads.growth (Nat.zero_le _) order
    have here : it.val = edits.val := by
      cases same h3; rfl
    unbind hx with ⟨o1, removed1, previous, r1⟩, h4
    obtain ⟨o', r', q, loop_, last, all_⟩ := rewrite_fill b0 b value before edits.val it (alloc.vec.Vec.with_capacity Std.U8 b.len)
      (alloc.vec.Vec.with_capacity (Std.Usize × Std.I64) _) here filled reads rfl (by omega) (by omega) (by
        simp [alloc.vec.Vec.with_capacity])
    cases same (loop_.symm.trans h4)
    simp only [uncurry_apply_pair] at hx
    unbind hx with s2, h5
    unbind hx with o2, h6
    unbind hx with s3, h7
    cases same hx
    cases same run
    rw [all_, extended h6]
    have tail : s2.val = b.val.drop previous.val := by
      change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ b = _ at h5
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h5
      split at h5
      · cases same h5; first | exact Slice.from_val _ _ | rfl
      · next bad => exact absurd last bad
    rw [tail, ← extract]
    refine congrArg Except.ok ?_
    simp [List.slice, bytes, ByteArray.ext_iff]
  | @cons s t r rs step _ ih =>
    unfold compress.rewrite_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold compress.rewrite_loop0.body at hx
    rw [show core.iter.adapters.filter.Filter.next inst.iteratorInst _ s = _ from step, bind_ok] at hx
    dsimp only at hx
    obtain ⟨row, hr⟩ := Option.isSome_iff_exists.mp (known r (.head _))
    unbind hx with enc, henc
    have henc : enc = WasmFieldCopy.encoding (WasmField.encoding row.field) := by
      unfold bald_wasm_object.object.Reloc.encoding at henc
      obtain ⟨e, one, two⟩ := WasmFieldCopy.kind_same henc
      cases same (one.symm.trans (WasmField.encoding_ok hr))
      exact two
    have spots : before ++ (r :: rs).map spot = (before ++ [spot r]) ++ rs.map spot := by simp
    rw [spots] at filled ⊢
    have more : ∀ q ∈ rs, (rule q.kind.val).isSome = true := fun q m => known q (.tail _ m)
    cases leb : row.field.leb with
    | false =>
      have fixed : enc = .Fixed32 ∨ enc = .Fixed64 := by
        subst henc
        unfold WasmField.encoding
        rw [leb]
        cases row.field.wide <;> simp [WasmFieldCopy.encoding]
      have go : x = cont (t, edits) := by
        rcases fixed with rfl | rfl <;> (simp only [bind_ok, ite_true] at hx; exact (same hx).symm)
      subst go
      exact ih more filled (by simpa using reads.append (.fixed (r := row) hr leb .nil)) run
    | true =>
      have leb_ : enc = .Leb32 ∧ row.field.width = 5 ∨ enc = .Leb64 ∧ row.field.width = 10 := by
        subst henc
        unfold WasmField.encoding Field.width
        rw [leb]
        cases row.field.wide <;> simp [WasmFieldCopy.encoding]
      obtain ⟨w, wide, hw⟩ : ∃ w : Std.Usize, bald_wasm_compress.bald_wasm_reloc_field.RelocEncoding.width enc = ok w ∧ w.val = row.field.width := by
        rcases leb_ with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · exact ⟨5#usize, rfl, e.symm⟩
        · exact ⟨10#usize, rfl, e.symm⟩
      have go : ∃ edits' : alloc.vec.Vec Edit, x = cont (t, edits') ∧ ∃ (e : Std.Usize) (m : _root_.bald_wasm_reloc_field.Number) (field : Slice Std.U8),
          edits'.val = edits.val ++ [(r.offset, e, number m)] ∧ e.val = r.offset.val+row.field.width ∧
          field.val = b.val.slice r.offset.val e.val ∧ _root_.bald_wasm_reloc_field.read_leb r.kind field = ok (some m) := by
        have again : ∀ {e : core.result.Result (Buffer × compress.Location) anyhow.Error}, x = done e → e = .Ok (out, loc) := by
          rintro e rfl; exact same run
        -- An error would be the result.
        have refused : ∀ {e : anyhow.Error} {r'}, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Buffer × compress.Location) (core.convert.FromSame anyhow.Error) (.Err e) = ok r' → x = done r' → False := by
          intro e r' h1 h2
          obtain ⟨_, eq⟩ := residual_err h1
          have := again h2
          rw [eq] at this; cases this
        unbind hx with flag, hflag
        have : flag = false := by rcases leb_ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact (same hflag).symm
        subst this
        simp only [Bool.false_eq_true, ite_false] at hx
        unbind hx with w', h1
        cases same (h1.symm.trans wide)
        unbind hx with o1, h2
        cases lifted h2
        unbind hx with r1, h3
        rcases context_ok h3 with ⟨e, he, rfl⟩ | ⟨_, rfl⟩
        rotate_left
        · rw [branch_err, bind_ok] at hx
          dsimp only at hx
          unbind hx with r2, h4
          exact (refused h4 (same hx).symm).elim
        rw [branch_ok, bind_ok] at hx
        dsimp only at hx
        unbind hx with o2, h4
        unbind hx with r2, h5
        rcases context_ok h5 with ⟨field, hf, rfl⟩ | ⟨_, rfl⟩
        rotate_left
        · rw [branch_err, bind_ok] at hx
          dsimp only at hx
          unbind hx with r2, h4
          exact (refused h4 (same hx).symm).elim
        rw [branch_ok, bind_ok] at hx
        dsimp only at hx
        unbind hx with o3, h6
        unbind hx with r3, h7
        rcases context_ok h7 with ⟨m', hm, rfl⟩ | ⟨_, rfl⟩
        rotate_left
        · rw [branch_err, bind_ok] at hx
          dsimp only at hx
          unbind hx with r2, h4
          exact (refused h4 (same hx).symm).elim
        rw [branch_ok, bind_ok] at hx
        dsimp only at hx
        unbind hx with edits', h8
        subst hf
        subst hm
        obtain ⟨n, read, copied⟩ := (WasmFieldCopy.read_same r.kind field).elim h6
        obtain ⟨m, rfl, rfl⟩ : ∃ m, n = some m ∧ m' = WasmFieldCopy.copy m := by
          cases n with
          | none => cases copied
          | some m => exact ⟨m, rfl, Option.some.inj copied⟩
        have cut : field.val = b.val.slice r.offset.val e.val := by
          unfold core.slice.Slice.get at h4
          change core.slice.index.SliceIndexRangeUsizeSlice.get _ b = _ at h4
          unfold core.slice.index.SliceIndexRangeUsizeSlice.get at h4
          split at h4
          · cases same h4; exact Slice.from_val _ _
          · cases same h4
        have stop : e.val = r.offset.val+row.field.width := by
          have spec := core.num.checked_add_UScalar_bv_spec r.offset w
          rw [show core.num.checked_add_UScalar r.offset w = some e from he] at spec
          rw [← hw]
          exact spec.2.1
        exact ⟨edits', (same hx).symm, e, m, field, by rw [pushed h8]; cases m <;> rfl, stop, cut, read⟩
      obtain ⟨edits', rfl, e, m, field, pushed, stop, cut, found⟩ := go
      exact ih more filled (by rw [pushed]; exact reads.append (.leb (r := row) hr leb rfl rfl stop cut found .nil)) run

/-- What a list of relocations yields if none is left out. -/
theorem filter_all {i : I} {rs : List bald_wasm_object.object.Reloc} (all : inst.iteratorInst.Yields i rs) :
    (core.iter.traits.iterator.IteratorFilter inst.iteratorInst
      (compress.rewrite.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelocBool inst)).Yields ⟨i, true⟩ rs := by
  have := all.filter (compress.rewrite.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelocBool inst) true (fun _ => true) fun _ _ => rfl
  rwa [List.filter_eq_self.mpr fun _ _ => rfl] at this

/-- **`rewrite` writes short numbers.** Of a body with the padded number of each field, and without other edits, it returns the one that the Lean
linker writes with short numbers. -/
theorem rewrite_ok {b0 : ByteArray} {b : Slice Std.U8} {value : Fixup → CoreLink.Result Int} (small : b.val.length < 2^32)
    (bits : 2^34 ≤ Std.Usize.max) {relocs : T} {i : I} (start : inst.into_iter relocs = ok i) {rs : List bald_wasm_object.object.Reloc}
    (all : inst.iteratorInst.Yields i rs) (known : ∀ r ∈ rs, (rule r.kind.val).isSome = true) (filled : Filled b0 (bytes b.val) value 0 (rs.map spot))
    {out : Buffer} {loc} (run : compress.rewrite inst b relocs (alloc.vec.Vec.new _) true = ok (.Ok (out, loc))) :
    fillFields true b0 (rs.map spot).toArray value = .ok (bytes out.val) := by
  unfold compress.rewrite at run
  unbind run with ii, h1
  unbind run with m, h2
  unbind run with edits, h3
  unbind run with t, h4
  unbind run with iter, h5
  cases same (start.symm.trans h4)
  cases same h5
  have none_ : edits.val = [] := by
    cases same h1
    cases same h2
    have mapped := (core.iter.traits.iterator.Iterator.Yields.ofVec (alloc.vec.Vec.new (Std.Usize × Std.Usize × alloc.vec.Vec Std.U8))).map
      (compress.rewrite.closure.Insts.CoreOpsFunctionFnMutTupleTupleUsizeUsizeVecU8TupleUsizeUsizeEncoding inst) ()
      (fun x => (x.1, x.2.1, .Bytes x.2.2)) fun _ _ => rfl
    obtain ⟨v, collected, is⟩ := mapped.collect (by simp)
    cases same (collected.symm.trans h3)
    rw [is]; rfl
  exact gather_ok inst (before := []) small bits (filter_all inst all) known filled (by rw [none_]; exact .nil) run

#print axioms rewrite_ok
end WasmShorten
