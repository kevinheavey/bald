import ThreadTargets
import ParLaws
/-! `tls_globals` marks every global whose words `tls::retain` leaves out, however the threads share the work. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths bald_par
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile GlobalId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

omit [ForeignCalls σ] in
/-- One bit goes into the word, and those that are in it stay. -/
theorem marked_bit (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (word : Std.Usize) (acc : Std.U64) (b : Std.Usize)
    (small : b.val < 64) (room : word.val * 64 + b.val ≤ Std.Usize.max) :
    Every (bald_reloc_recovery.tls.tls_globals.closure.closure.Insts.CoreOpsFunctionFnMutPairU64UsizeU64.call_mut (files,res,flags,word) (acc,b)) fun r =>
      r.2 = (files,res,flags,word) ∧ (∀ i, acc.bv.getLsbD i = true → r.1.bv.getLsbD i = true) ∧
        ∀ j : Std.Usize, j.val = word.val * 64 + b.val → bald_reloc_recovery.tls.tls_global files res flags j = ok true → r.1.bv.getLsbD b.val = true := by
  unfold bald_reloc_recovery.tls.tls_globals.closure.closure.Insts.CoreOpsFunctionFnMutPairU64UsizeU64.call_mut
  obtain ⟨p,p1,p2,pv⟩ := Straight.timesSize word 64#usize (by simp; omega)
  have pv : p.val = word.val * 64 := by simpa using pv
  obtain ⟨q,q1,q2,qv⟩ := Straight.plusSize p b (by omega)
  refine Every.known (x := p) (by first | exact p1 | simp only [lift,p2]) (Every.known (x := q) (by first | exact q1 | simp only [lift,q2]) (Every.step fun t e1 => Every.known rfl ?_))
  have shift : ∀ x : Std.U64, x <<< b = ok ⟨x.bv <<< b.val⟩ ∧ lift (Std.U64.wrapping_shl x (UScalar.cast .U32 b)) = ok ⟨x.bv <<< b.val⟩ := by
    intro x
    constructor
    · change UScalar.shiftLeft x b.val = _
      simp only [UScalar.shiftLeft,show b.val < UScalarTy.U64.numBits from small,ite_true]
      rfl
    · have c : (UScalar.cast .U32 b : Std.U32).val = b.val := by simp; omega
      rw [Straight.shlU64By _ _ (by rw [c]; exact small),c]; rfl
  refine Every.known (x := ⟨(core.convert.num.FromU64Bool.from t).bv <<< b.val⟩) (by first | exact (shift _).1 | exact (shift _).2) (Every.known rfl (Every.value ⟨rfl,fun i h => ?_,fun j jv yes => ?_⟩))
  · show (acc ||| _ : Std.U64).bv.getLsbD i = true
    rw [Straight.bvOr,BitVec.getLsbD_or,h]; rfl
  · have : j = q := UScalar.eq_of_val_eq (by omega)
    subst this
    rw [yes,ok.injEq] at e1
    subst e1
    show (acc ||| _ : Std.U64).bv.getLsbD b.val = true
    rw [Straight.bvOr,BitVec.getLsbD_or]
    have : ((core.convert.num.FromU64Bool.from true).bv <<< b.val).getLsbD b.val = true := by
      rw [BitVec.getLsbD_shiftLeft]; simp [show b.val < 64 from small]; rfl
    rw [this]; simp

omit [ForeignCalls σ] in
/-- A word has the bits of its names. -/
theorem marked_word (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (word e : Std.Usize) (few : e.val ≤ 64)
    (room : word.val * 64 + e.val ≤ Std.Usize.max) : ∀ (left : Nat) (a : Std.Usize) (acc : Std.U64), a.val + left = e.val →
    Every (core.iter.traits.iterator.Iterator.fold.default (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      bald_reloc_recovery.tls.tls_globals.closure.closure.Insts.CoreOpsFunctionFnMutPairU64UsizeU64 ⟨a,e⟩ acc (files,res,flags,word)) fun r =>
      (∀ i, acc.bv.getLsbD i = true → r.bv.getLsbD i = true) ∧ ∀ j : Std.Usize, ∀ b, a.val ≤ b → b < e.val → j.val = word.val * 64 + b →
        bald_reloc_recovery.tls.tls_global files res flags j = ok true → r.bv.getLsbD b = true := by
  intro left
  induction left with
  | zero =>
    intro a acc len
    unfold core.iter.traits.iterator.Iterator.fold.default
    exact looped_ (Every.known (LoopRounds.noNumber a e (by omega)) (Every.value ⟨fun _ h => h,fun _ _ _ _ => by omega⟩))
  | succ left ih =>
    intro a acc len
    unfold core.iter.traits.iterator.Iterator.fold.default
    obtain ⟨n,nv,step⟩ := LoopRounds.number a e (by omega)
    refine looped_ (Every.known step (Every.step fun (acc',k) run => ?_))
    obtain ⟨own,keep,one⟩ := marked_bit files res flags word acc a (by omega) (by omega) _ run
    have own : k = (files,res,flags,word) := own
    subst own
    refine Every.value ((ih n acc' (by omega)).imp fun r h => ⟨fun i x => h.1 i (keep i x),fun j b lo hi jv yes => ?_⟩)
    by_cases here : b = a.val
    · subst here; exact h.1 _ (one j jv yes)
    · exact h.2 j b (by omega) hi jv yes

private theorem each_get {α β : Type} (f : α → Result β) : ∀ {xs ys}, each f xs = ok ys → ∀ (k : Nat) x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f x = ok y
  | [],_,_ => by simp
  | x :: xs,ys,h => by
    intro k z get
    unfold each at h
    cases a : f x <;> rw [a] at h <;> simp at h
    rename_i y
    cases b : each f xs <;> rw [b] at h <;> simp at h
    rename_i ys'
    subst h
    cases k with
    | zero => obtain rfl : x = z := by simpa using get
              exact ⟨y,rfl,a⟩
    | succ k => exact each_get f b k z get

omit [ForeignCalls σ] in
/-- **`tls_globals` marks every global that is the link's own thread-local variable.** -/
theorem marks (par : Par) (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) :
    Every (bald_reloc_recovery.tls.tls_globals par files res flags) fun bits => ∀ (id : GlobalId) j, GlobalId.index id = ok j → bald_reloc_recovery.tls.tls_global files res flags j = ok true →
      bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnTupleShared6GlobalIdBool.call (alloc.vec.Vec.deref bits) id ≠ ok false := by
  unfold bald_reloc_recovery.tls.tls_globals
  have fits : res.globals.val.length ≤ Std.Usize.max := res.globals.property
  obtain ⟨out,run,items,places⟩ := ParLaws.numbered_ok (pieces 64 (alloc.vec.Vec.deref res.globals)) 0 (by
    rw [ParLaws.pieces_length]; simp only [alloc.vec.Vec.deref,Slice.from_val]; omega)
  refine Every.known (ParLaws.chunks_ok par (alloc.vec.Vec.deref res.globals) (n := 64#usize) (by simp)) ?_
  refine Every.known rfl (Every.known rfl fun bits made => ?_)
  have all := ParLaws.collect_map (ParLaws.gives_enumerate (ParLaws.gives_chunks par (alloc.vec.Vec.deref res.globals) 64#usize) run) _ _ made
  intro id j e yes no
  -- The name is one of the globals.
  have inside : j.val < res.globals.val.length := by
    by_contra out_
    unfold bald_reloc_recovery.tls.tls_global at yes
    rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) res.globals j = fail .arrayOutOfBounds from by
      simp [alloc.vec.Vec.index_usize,List.getElem?_eq_none (by omega : res.globals.val.length ≤ j.val)]] at yes
    simp at yes
  have size : (pieces 64 (alloc.vec.Vec.deref res.globals)).length = (res.globals.val.length + 63) / 64 := by rw [ParLaws.pieces_length]; simp [alloc.vec.Vec.deref]
  have part_ : j.val / 64 < (pieces 64 (alloc.vec.Vec.deref res.globals)).length := by omega
  have len : out.length = (pieces 64 (alloc.vec.Vec.deref res.globals)).length := by rw [← items,List.length_map]
  obtain ⟨y,yget,call⟩ := each_get _ all (j.val / 64) _ (List.getElem?_eq_getElem (by omega))
  have idx : (out[j.val / 64]'(by omega)).1.val = j.val / 64 := by
    have := congrArg (·[j.val / 64]?) places
    simpa [List.getElem?_range' part_,List.getElem?_eq_getElem (show j.val / 64 < out.length by omega)] using this
  have piece : ((out[j.val / 64]'(by omega)).2.val).length = min 64 (res.globals.val.length - j.val / 64 * 64) := by
    have := congrArg (·[j.val / 64]?) items
    simp only [List.getElem?_map,List.getElem?_eq_getElem (show j.val / 64 < out.length by omega),List.getElem?_eq_getElem part_,Option.map_some,Option.some.injEq] at this
    rw [this,ParLaws.pieces_get]; simp [alloc.vec.Vec.deref]
  obtain ⟨word,globals,same_⟩ : ∃ w g, out[j.val / 64]'(by omega) = (w,g) := ⟨_,_,rfl⟩
  rw [same_] at call idx piece
  simp only at idx piece
  have bit : y.bv.getLsbD (j.val % 64) = true := by
    have w := marked_word files res flags word (Slice.len globals) (by simp; omega) (by simp; omega) globals.val.length 0#usize 0#u64 (by simp) y call
    exact w.2 j (j.val % 64) (by simp) (by simp; omega) (by omega) yes
  -- `keeps_all` reads this bit.
  unfold bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnTupleShared6GlobalIdBool.call at no
  have same_ : (UScalar.cast .Usize id : Std.Usize) = j := by simpa [GlobalId.index] using e
  obtain ⟨a,a1,av⟩ := Straight.result (Std.Usize.div_spec (x := j) (y := 64#usize) (by simp))
  obtain ⟨b,b1,bv⟩ := Straight.result (Std.Usize.rem_spec (x := j) (y := 64#usize) (by simp))
  have av : a.val = j.val / 64 := by simpa using av
  have bv : b.val = j.val % 64 := by simpa using bv
  have get : Slice.index_usize (alloc.vec.Vec.deref bits) a = ok y := by
    simp [Slice.index_usize,alloc.vec.Vec.deref,av,yget]
  have small : b.val < 64 := by omega
  have shift : y >>> b = ok ⟨y.bv >>> b.val⟩ ∧ lift (Std.U64.wrapping_shr y (UScalar.cast .U32 b)) = ok ⟨y.bv >>> b.val⟩ := by
    constructor
    · change UScalar.shiftRight y b.val = _
      simp only [UScalar.shiftRight,show b.val < UScalarTy.U64.numBits from small,ite_true]
      rfl
    · have c : (UScalar.cast .U32 b : Std.U32).val = b.val := by simp; omega
      have : Std.U64.wrapping_shr y (UScalar.cast .U32 b) = ⟨y.bv >>> (UScalar.cast .U32 b : Std.U32).val⟩ :=
        (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg y.bv.ushiftRight (Nat.mod_eq_of_lt (by rw [c]; exact small)))
      rw [this,c]; rfl
  simp only [GlobalId.index,same_,a1,get,b1,bind_ok,shift.1,shift.2] at no
  have low : ((⟨y.bv >>> b.val⟩ : Std.U64) &&& 1#u64).bv.getLsbD 0 = true := by
    rw [Straight.bvAnd,BitVec.getLsbD_and]
    have : (y.bv >>> b.val).getLsbD 0 = true := by rw [BitVec.getLsbD_ushiftRight]; simpa [bv] using bit
    rw [show ((⟨y.bv >>> b.val⟩ : Std.U64).bv.getLsbD 0) = true from this]; rfl
  have zero : ((⟨y.bv >>> b.val⟩ : Std.U64) &&& 1#u64) = 0#u64 := by
    by_contra other
    simp only [lift,bind_ok,bind_tc_ok,ok.injEq] at no
    simp [bne,other] at no
  rw [zero] at low
  simp at low
/-- **A file that skips the last step has no word that it would leave out**: `keeps_all` reads the marks of `tls_globals`. What `features` says of the file's own symbols
is what its reader noted. -/
theorem skipped (par : Par) (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (file : Std.Usize) (o : ObjectFile (σ := σ))
    (is : Slice.index_usize files file = ok o)
    (features : bald_input_facts.symbol_features.SymbolFeatures.tls_symbols o.symbol_features = ok (some false) → ∀ y ∈ o.symbols.val, bald_elf_abi.Sym.sym_type y ≠ ok bald_elf_types.STT_TLS) :
    Every (bald_reloc_recovery.tls.tls_globals par files res flags) fun bits =>
      Every (bald_reloc_recovery.tls.keeps_all files res (alloc.vec.Vec.deref bits) file) fun yes => yes = true → ∀ n, ¬ Own files res flags file o n :=
  fun bits run => kept_all files res flags _ file o is features (marks par files res flags bits run)
#print axioms skipped
#print axioms marks
#print axioms marked_bit
end DroppedSites
