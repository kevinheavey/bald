import TbdScan
import RustLines

/-! The lists and scalars of a text stub: Bald takes the same words from them as the Lean linker. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml
open bald_macho_tbd_syntax.schema (SymbolKey)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

/-- From `i`, the rest of the line has this value, and the next line starts at `n`. -/
def Whole (t : Slice Std.U8) (i : Std.Usize) (v : Node) (n : Std.Usize) : Prop :=
  i.val < n.val ∧ n.val ≤ t.val.length ∧
    ∀ size > t.val.length, readWhole size (raw ((t.val.drop i.val).dropWhile sp)) = .ok (v,raw (t.val.drop n.val))

theorem list_ok {t : Slice Std.U8} {i j : Std.Usize} (le : i.val ≤ t.val.length) (h : scan.list t i = ok (some j)) :
    i.val < j.val ∧ j.val ≤ t.val.length ∧ (t.val.drop i.val).dropWhile sp = 91#u8::t.val.drop j.val := by
  unfold scan.list at h
  obtain ⟨m,run,m1,m2,_,m3⟩ := spaces_run t i le
  simp only [run,bind_ok,bind_tc_ok] at h
  peel h with o got
  pick h with b e
  subst e
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [b]) at_ (by simp)
  simp only [List.length_singleton] at lt
  rcases ParseRun.tested h with ⟨yes,h⟩ | ⟨_,h⟩
  swap; · simp at h
  peel h with k e1
  have e2 := one e1 lt
  obtain rfl := Option.some.inj (ParseRun.same h)
  refine ⟨by omega,by omega,?_⟩
  rw [← m3,at_,yes,drop_past (s := [b]) at_ e2]

/-- A loop over a list that starts at `i`. `fin` says what the loop returns after its last item, given the start of the next line. -/
theorem list_walk {t : Slice Std.U8} (clean : Clean t.val) {S R : Type} {body : S → Result (ControlFlow S R)} (pos : S → Std.Usize) (good : R → Prop)
    (next : S → String → S → Prop) (fin : S → Std.Usize → R → Prop)
    (step : ∀ s x, (pos s).val ≤ t.val.length → body s = ok x → (∃ r, x = .done r ∧ ¬ good r) ∨ ∃ p, scan.item t (pos s) = ok (some p) ∧
      (p.start = p.end ∧ (∃ r, x = .done r ∧ ∃ n, scan.line_end t p.next = ok (some n) ∧ fin s n r) ∨ p.start ≠ p.end ∧ ∃ s', x = .cont s' ∧ pos s' = p.next ∧ next s (word t p) s'))
    {i : Std.Usize} (le : i.val ≤ t.val.length) {s : S} {r : R} (h : scan.list t i = ok (some (pos s))) (run : loop body s = ok r) (ok_ : good r) :
    ∃ ws s' n, Steps next s ws s' ∧ Whole t i (.list (ws.map .text)) n ∧ fin s' n r := by
  obtain ⟨j1,j2,j3⟩ := list_ok le h
  obtain ⟨ws,s',e,st,⟨n,l1,l2⟩,e1,e2,lean⟩ := items_ok clean (d := 6) pos good next (fun s e r => ∃ n, scan.line_end t e = ok (some n) ∧ fin s n r) step
    (t.val.length+1) s r (by omega) j2 run ok_
  obtain ⟨n1,n2,n3⟩ := line_end_ok clean e2 l1
  refine ⟨ws,s',n,st,⟨by omega,n2,fun size big => ?_⟩,l2⟩
  rw [j3,raw_cons,readWhole,readValue]
  simp only [show (toU 91#u8 == 39 || toU 91#u8 == 34) = false from by decide,show (toU 91#u8 == 91) = true from by decide,Bool.false_eq_true,ite_false,ite_true,
    lean size size big false []]
  simp only [bind_ok_,n3]
  rfl

theorem cut_ok {text s : Str} {a b : Std.Usize}
    (h : core.str.traits.Str.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text { start := a, «end» := b } = ok s) :
    a.val ≤ b.val ∧ s.val = part text.val a.val b.val ∧ b.val ≤ text.val.length := by
  simp only [core.str.traits.Str.index,core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index] at h
  split at h
  · rename_i le
    refine ⟨le.1,by rw [← ParseRun.same h,Slice.from_val]; rfl,?_⟩
    have := le.2.2
    unfold Str.boundary at this
    by_contra big
    rw [List.getElem?_eq_none (by omega)] at this
    simp at this
    omega
  · simp at h

theorem bytes_named (w : String) : spelled (raw (bytes w)) = CoreLink.named w := by
  unfold CoreLink.named spelled raw bytes
  congr 1
  apply ByteArray.ext
  have : (toU ∘ fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) = id := rfl
  simp [this,String.toUTF8]

theorem owned_ok {s : Str} {w : String} (h : Str.Insts.AllocBorrowToOwnedString.to_owned s = ok w) : CoreLink.named w = spelled (raw s.val) := by
  have t : Text s w := h
  rw [text_iff.mp t,bytes_named]

theorem pushed_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rw [← ParseRun.same h]; simp
  · simp at h

/-- What a word is in Bald's lists. -/
def sp_ (v : alloc.vec.Vec Std.U8) : String := spelled (raw v.val)

/-- What the loop adds for each word. -/
theorem Steps.add {S α : Type} {next : S → String → S → Prop} (f : S → List α) (g : String → List α) (one : ∀ {s w s'}, next s w s' → f s' = f s ++ g w) :
    ∀ {ws s s'}, Steps next s ws s' → f s' = f s ++ ws.flatMap g
  | [], s, s', h => by cases h; simp
  | w::ws, s, s', ⟨m,h,t⟩ => by
    have a := Steps.add f g one t
    have b := one h
    rw [a,b]; simp

theorem copied {s : Slice Std.U8} {v} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  have := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
  rw [h] at this
  simp only [WP.spec_ok] at this
  rw [this]; rfl

theorem extended {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) : w.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · peel h with l e
    have := List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (fun _ _ => rfl)
    rw [e] at this
    simp only [WP.spec_ok] at this
    rw [← ParseRun.same h]
    simp [this.1]
  · simp at h

theorem strings_ok {t : Str} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length) {wanted : Bool} {words words' : alloc.vec.Vec String} {n : Std.Usize}
    (h : names.strings t i wanted words = ok (some n,words')) :
    ∃ ws, Whole t i (.list (ws.map .text)) n ∧ words'.val.map CoreLink.named = words.val.map CoreLink.named ++ if wanted then ws else [] := by
  unfold names.strings at h
  peel h with b eb
  obtain rfl : t = b := ParseRun.same eb
  peel h with o got
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨j,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at h
  unfold names.strings_loop at h
  obtain ⟨ws,s',m,st,w,f2⟩ := list_walk clean (S := alloc.vec.Vec String × Std.Usize) (·.2) (fun r => r.1.isSome = true)
    (fun s w s' => s'.1.val.map CoreLink.named = s.1.val.map CoreLink.named ++ if wanted then [w] else []) (fun s n r => r = (some n,s.1)) (fun s x _ hx => by
      obtain ⟨words,i⟩ := s
      dsimp only at hx
      unfold names.strings_loop.body at hx
      peel hx with o got
      peel hx with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
      rcases ParseRun.tested hx with ⟨same_,hx⟩ | ⟨ne,hx⟩
      · peel hx with e l
        cases e with
        | none => exact .inl ⟨_,(ParseRun.same hx).symm,by simp⟩
        | some e => exact .inr ⟨p,got,.inl ⟨same_,_,(ParseRun.same hx).symm,e,l,rfl⟩⟩
      · refine .inr ⟨p,got,.inr ⟨ne,?_⟩⟩
        cases wanted with
        | false => exact ⟨_,(ParseRun.same hx).symm,rfl,by simp⟩
        | true =>
          simp only [ite_true] at hx
          peel hx with s1 h1
          peel hx with s2 h2
          peel hx with s3 h3
          refine ⟨_,(ParseRun.same hx).symm,rfl,?_⟩
          simp only [ite_true]
          rw [pushed_ok h3,List.map_append,List.map_singleton,owned_ok h2,(cut_ok h1).2.1]
          rfl) le got h rfl
  simp only [Prod.mk.injEq,Option.some.injEq] at f2
  obtain ⟨rfl,rfl⟩ := f2
  refine ⟨ws,w,?_⟩
  have := st.add (fun s : alloc.vec.Vec String × Std.Usize => s.1.val.map CoreLink.named) (fun w => if wanted then [w] else []) (fun h => h)
  rw [this]
  cases wanted <;> simp

/-! Exported names -/

/-- `asked` are the names that the caller wants. -/
structure Asks {K : Type} (keeper : Keep K) (keep : K) (asked : String → Bool) (runtime : Bool) : Prop where
  one : ∀ s : Slice Std.U8, keeper.keep keep s = ok (asked (spelled (raw s.val)))
  runtime : keeper.runtime keep = ok runtime

def names_ (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : List String := v.val.map sp_

theorem names_push {v w : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {x} (h : alloc.vec.Vec.push v x = ok w) : names_ w = names_ v ++ [sp_ x] := by
  unfold names_; rw [pushed_ok h]; simp

def isWeak : SymbolKey → Bool | .Weak => true | _ => false
def isTls : SymbolKey → Bool | .Tls => true | _ => false

/-- `b` has the names of `a` and those of `ws`, in the lists for this kind of symbol. -/
structure Added (a : Lists) (kind : SymbolKey) (asked : String → Bool) (ws : List String) (b : Lists) : Prop where
  exports : names_ b.exports = names_ a.exports ++ ws.filter asked
  weak : names_ b.weak_exports = names_ a.weak_exports ++ if isWeak kind then ws else []
  threads : names_ b.thread_local_exports = names_ a.thread_local_exports ++ if isTls kind then ws.filter asked else []
  reexported : b.reexported = a.reexported

theorem symbol_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) {s : Slice Std.U8} {a b : Lists} {kind : SymbolKey}
    (h : names.symbol keeper s keep a kind = ok b) : Added a kind asked [spelled (raw s.val)] b := by
  unfold names.symbol at h
  peel h with w hw
  have hw : w = isWeak kind := by cases kind <;> exact (ParseRun.same hw).symm
  peel h with a1 h1
  have m : names_ a1.weak_exports = names_ a.weak_exports ++ (if isWeak kind then [spelled (raw s.val)] else []) ∧ a1.exports = a.exports ∧
      a1.thread_local_exports = a.thread_local_exports ∧ a1.reexported = a.reexported := by
    rw [hw] at h1
    cases e : isWeak kind with
    | false => rw [e] at h1; cases ParseRun.same h1; simp
    | true =>
      rw [e] at h1
      simp only [ite_true] at h1
      peel h1 with v hv
      peel h1 with v1 hp
      cases ParseRun.same h1
      exact ⟨by simp only [ite_true]; rw [names_push hp,sp_,copied hv],rfl,rfl,rfl⟩
  rw [asks.one] at h
  simp only [bind_ok,bind_tc_ok] at h
  cases k : asked (spelled (raw s.val)) with
  | false =>
    rw [k] at h
    cases ParseRun.same h
    exact ⟨by rw [m.2.1]; simp [k],m.1,by rw [m.2.2.1]; simp [k],m.2.2.2⟩
  | true =>
    rw [k] at h
    simp only [ite_true] at h
    peel h with t ht
    have ht : t = isTls kind := by cases kind <;> exact (ParseRun.same ht).symm
    peel h with a2 h2
    have m2 : names_ a2.thread_local_exports = names_ a.thread_local_exports ++ (if isTls kind then [spelled (raw s.val)] else []) ∧ a2.exports = a.exports ∧
        a2.weak_exports = a1.weak_exports ∧ a2.reexported = a.reexported := by
      rw [ht] at h2
      cases e : isTls kind with
      | false => rw [e] at h2; cases ParseRun.same h2; simp [m]
      | true =>
        rw [e] at h2
        simp only [ite_true] at h2
        peel h2 with v hv
        peel h2 with v1 hp
        cases ParseRun.same h2
        exact ⟨by simp only [ite_true]; rw [names_push hp,sp_,copied hv,m.2.2.1],m.2.1,rfl,m.2.2.2⟩
    peel h with v hv
    peel h with v1 hp
    cases ParseRun.same h
    exact ⟨by simp only [names_push hp,sp_,copied hv,m2.2.1]; simp [k],by simp only [m2.2.2.1]; exact m.1,by simp only [m2.1]; simp [k],m2.2.2.2⟩

theorem symbols_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) {t : Slice Std.U8} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length)
    {wanted : Bool} {a b : Lists} {kind : SymbolKey} {n : Std.Usize} (h : names.symbols keeper t i wanted keep a kind = ok (some n,b)) :
    ∃ ws, Whole t i (.list (ws.map .text)) n ∧ Added a kind asked (if wanted then ws else []) b := by
  unfold names.symbols at h
  peel h with o got
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨j,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at h
  unfold names.symbols_loop at h
  obtain ⟨ws,s',m,st,w,f2⟩ := list_walk clean (S := Lists × Std.Usize) (·.2) (fun r => r.1.isSome = true)
    (fun s w s' => Added s.1 kind asked (if wanted then [w] else []) s'.1) (fun s n r => r = (some n,s.1)) (fun s x _ hx => by
      obtain ⟨l,i⟩ := s
      dsimp only at hx
      unfold names.symbols_loop.body at hx
      peel hx with o got
      peel hx with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
      rcases ParseRun.tested hx with ⟨same_,hx⟩ | ⟨ne,hx⟩
      · peel hx with e l
        cases e with
        | none => exact .inl ⟨_,(ParseRun.same hx).symm,by simp⟩
        | some e => exact .inr ⟨p,got,.inl ⟨same_,_,(ParseRun.same hx).symm,e,l,rfl⟩⟩
      · refine .inr ⟨p,got,.inr ⟨ne,?_⟩⟩
        cases wanted with
        | false => exact ⟨_,(ParseRun.same hx).symm,rfl,⟨by simp,by simp,by simp,rfl⟩⟩
        | true =>
          simp only [ite_true] at hx
          peel hx with s1 h1
          peel hx with s2 h2
          refine ⟨_,(ParseRun.same hx).symm,rfl,?_⟩
          have := symbol_ok asks h2
          rw [(range_ok h1).2.2] at this
          exact this) le got h rfl
  simp only [Prod.mk.injEq,Option.some.injEq] at f2
  obtain ⟨rfl,rfl⟩ := f2
  refine ⟨ws,w,?_⟩
  have e1 := st.add (fun s : Lists × Std.Usize => names_ s.1.exports) (fun w => (if wanted then [w] else []).filter asked) (fun h => h.exports)
  have e2 := st.add (fun s : Lists × Std.Usize => names_ s.1.weak_exports) (fun w => if isWeak kind then (if wanted then [w] else []) else []) (fun h => h.weak)
  have e3 := st.add (fun s : Lists × Std.Usize => names_ s.1.thread_local_exports) (fun w => if isTls kind then (if wanted then [w] else []).filter asked else []) (fun h => h.threads)
  have e4 : ∀ {ws s s'}, Steps (fun (s : Lists × Std.Usize) w s' => Added s.1 kind asked (if wanted then [w] else []) s'.1) s ws s' → s'.1.reexported = s.1.reexported := by
    intro ws
    induction ws with
    | nil => intro s s' h; cases h; rfl
    | cons w ws ih => rintro s s' ⟨m,h,t⟩; rw [ih t,h.reexported]
  have single (ws : List String) : (ws.flatMap fun w => [w].filter asked) = ws.filter asked := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.flatMap_cons,ih,← List.filter_append]; rfl
  refine ⟨?_,?_,?_,e4 st⟩
  · rw [e1]; cases wanted <;> simp [single]
  · rw [e2]; cases wanted <;> cases isWeak kind <;> simp
  · rw [e3]; cases wanted <;> cases isTls kind <;> simp [single]

theorem has_ok {t w : Str} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length) {b : Bool} {n : Std.Usize}
    (h : names.has t i w = ok (some (b,n))) : ∃ ws : List String, Whole t i (.list (ws.map .text)) n := by
  unfold names.has at h
  peel h with b eb
  obtain rfl : t = b := ParseRun.same eb
  peel h with o got
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨j,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at h
  unfold names.has_loop at h
  obtain ⟨ws,s',m,st,w,f2⟩ := list_walk clean (S := Std.Usize × Bool) (·.1) (fun r => r.isSome = true)
    (fun _ _ _ => True) (fun s n r => r = some (s.2,n)) (fun s x _ hx => by
      obtain ⟨i,found_⟩ := s
      dsimp only at hx
      unfold names.has_loop.body at hx
      peel hx with o got
      peel hx with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
      rcases ParseRun.tested hx with ⟨same_,hx⟩ | ⟨ne,hx⟩
      · peel hx with e l
        peel hx with cf cfe
        rcases ParseRun.tried.mp cfe with ⟨e,rfl,rfl⟩ | ⟨_,rfl⟩
        swap
        · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
        exact .inr ⟨p,got,.inl ⟨same_,_,(ParseRun.same hx).symm,e,l,rfl⟩⟩
      · refine .inr ⟨p,got,.inr ⟨ne,?_⟩⟩
        cases found_ with
        | true => exact ⟨_,(ParseRun.same hx).symm,rfl,trivial⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at hx
          peel hx with s1 h1
          peel hx with s2 h2
          exact ⟨_,(ParseRun.same hx).symm,rfl,trivial⟩) le got h rfl
  simp only [Prod.mk.injEq,Option.some.injEq] at f2
  obtain ⟨_,rfl⟩ := f2
  exact ⟨ws,w⟩

/-- A scalar that ends its line. -/
theorem scalar_ok {t : Slice Std.U8} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length) {p} (h : scan.scalar t i = ok (some p)) :
    p.start.val < p.end.val ∧ Whole t i (.text (word t p)) p.next := by
  have room := t.property
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  obtain ⟨n,run,n1,n2,_,n3⟩ := spaces_run t i le
  unfold scan.scalar at h
  simp only [run,bind_ok,bind_tc_ok] at h
  peel h with o got
  pick h with c oc
  subst oc
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [c]) at_ (by simp)
  simp only [List.length_singleton] at lt
  have quote (isq : c = 39#u8 ∨ c = 34#u8) {n' a e m : Std.Usize} (hq : scan.quoted t n = ok (some n')) (ha : a.val = n.val+1) (he : e.val = n'.val-1)
      (hl : scan.line_end t n' = ok (some m)) : a.val < e.val ∧ Whole t i (.text (word t ⟨a,e,m⟩)) m := by
    obtain ⟨q,s,r',hq,hn,ne,q1,q2,q3⟩ := quoted_ok hq
    obtain rfl : c = q := by rw [at_] at hq; injection hq
    have pos : 0 < s.length := List.length_pos_iff.mpr ne
    have at1 : t.val.drop (n.val+1) = s++c::r' := drop_past (s := [c]) hq (by simp)
    have rest_ : t.val.drop n'.val = r' := drop_past (s := s++[c]) (i := n.val+1) (by rw [at1]; simp) (by simp; omega)
    have fits := room_ (s := s++[c]) (r := r') (i := n.val+1) (by rw [at1]; simp) (by simp)
    simp only [List.length_append,List.length_singleton] at fits
    obtain ⟨l1,l2,l3⟩ := line_end_ok clean (by omega) hl
    refine ⟨by omega,by omega,l2,fun size big => ?_⟩
    have other : r'.head? ≠ some c := by
      intro e
      rw [rest_,ends_is (by rw [← rest_]; exact clean.drop _)] at l3
      cases r' with
      | nil => cases e
      | cons x xs =>
        cases e
        have : sp c = false := by rcases isq with rfl | rfl <;> decide
        rw [List.dropWhile_cons,this] at l3
        have : c ≠ 10#u8 := by rcases isq with rfl | rfl <;> decide
        simp [this] at l3
    rw [← n3,hq,readWhole,value_quoted isq q1 q2 q3 other]
    simp only [bind_ok_]
    rw [← rest_,l3]
    unfold word
    rw [ha,part_is at1 (by show e.val = _; omega)]
    rfl
  rcases ParseRun.tested h with ⟨isq,h⟩ | ⟨c2,h⟩
  · peel h with o1 e1
    pick h with n' e2
    subst e2
    peel h with a ha
    peel h with e he
    peel h with o2 e3
    pick h with m e4
    subst e4
    obtain ⟨q,s,r',hq,hn,_⟩ := quoted_ok e1
    have fits := room_ (s := q::(s++[q])) (r := r') (i := n.val) (by rw [hq]; simp) (by simp)
    simp only [List.length_cons,List.length_append,List.length_nil] at fits
    obtain rfl := Option.some.inj (ParseRun.same h)
    exact quote (.inl isq) e1 (one ha lt) (less he (by omega)) e3
  rcases ParseRun.tested h with ⟨isq,h⟩ | ⟨c3,h⟩
  · peel h with o1 e1
    pick h with n' e2
    subst e2
    peel h with a ha
    peel h with e he
    peel h with o2 e3
    pick h with m e4
    subst e4
    obtain ⟨q,s,r',hq,hn,_⟩ := quoted_ok e1
    have fits := room_ (s := q::(s++[q])) (r := r') (i := n.val) (by rw [hq]; simp) (by simp)
    simp only [List.length_cons,List.length_append,List.length_nil] at fits
    obtain rfl := Option.some.inj (ParseRun.same h)
    exact quote (.inr isq) e1 (one ha lt) (less he (by omega)) e3
  peel h with b isp
  rcases ParseRun.tested h with ⟨yes,h⟩ | ⟨_,h⟩
  swap; · simp at h
  subst yes
  peel h with s1 f1
  obtain ⟨_,f1⟩ := from_ok f1
  peel h with o1 m1
  pick h with k e2
  subst e2
  obtain ⟨w,r',m2,m3,m4⟩ := memchr_ok m1
  rw [f1] at m2
  obtain ⟨_,_,_,_,p5,_⟩ := plain_start isp (clean c (List.mem_of_mem_drop (by rw [at_]; simp))).2.1
  rw [← u10,same_byte,beq_eq_false_iff_ne] at p5
  cases w with
  | nil =>
    rw [at_] at m2
    injection m2 with m2 _
    exact absurd m2 p5
  | cons c' w =>
  obtain rfl : c = c' := by rw [at_] at m2; injection m2
  have fits := room_ (s := c::w++[10#u8]) (r := r') (i := n.val) (by rw [m2]; simp) (by simp)
  simp only [List.length_cons,List.length_append,List.length_nil] at fits m3
  peel h with stop s1'
  have s2 : stop.val = n.val+k.val := by sum s1' under Slice.len t
  obtain ⟨e,trun,t1,t2,t3⟩ := trim_run t n stop (by omega) (by omega)
  simp only [trun,bind_ok,bind_tc_ok] at h
  peel h with m e3
  have e4 : m.val = stop.val+1 := one (t := t) e3 (by omega)
  obtain rfl := Option.some.inj (ParseRun.same h)
  have at1 : t.val.drop stop.val = 10#u8::r' := drop_past m2 (by simp only [List.length_cons]; omega)
  have at2 : t.val.drop m.val = r' := drop_past (s := [10#u8]) at1 e4
  have p0 : part t.val n.val stop.val = c::w := part_is m2 (by simp only [List.length_cons]; omega)
  rw [p0] at t3
  have clean' : Clean (c::w) := fun x m => clean x (List.mem_of_mem_drop (by rw [m2]; exact List.mem_append_left _ m))
  have space_ : c ≠ 32#u8 := by
    have := List.head?_dropWhile_not sp (t.val.drop i.val)
    rw [← n3,at_] at this
    simp only [List.head?_cons] at this
    rintro rfl; exact absurd this (by decide)
  have full : n.val < e.val := by
    rcases Nat.lt_or_eq_of_le t1 with h | h
    · exact h
    · rw [← h,part_self] at t3
      have := List.dropWhile_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp t3.symm) c (by simp)
      exact absurd (of_decide_eq_true this) space_
  refine ⟨full,by show i.val < m.val; omega,by show m.val ≤ _; omega,fun size big => ?_⟩
  rw [← n3,m2,readWhole,value_plain isp clean' (fun m => m4 (List.mem_cons_of_mem _ m)) (fun e => by cases e) (.inl rfl)]
  simp only [bind_ok_]
  rw [ends_is (by rw [← at1]; exact clean.drop _)]
  simp only [List.dropWhile_cons,show sp 10#u8 = false from by decide,Bool.false_eq_true,ite_false,ite_true]
  unfold word
  simp only
  rw [t3,at2]
  rfl

/-- What a value that makes no difference is like. -/
theorem skip_ok {d : Document} {t : Str} (clean : Clean t.val) {i n : Std.Usize} (le : i.val ≤ t.val.length) (h : Document.skip d t i = ok (some n)) : ∃ v, Whole t i v n := by
  unfold Document.skip at h
  peel h with b eb
  obtain rfl : t = b := ParseRun.same eb
  peel h with o got
  cases o with
  | none =>
    simp only at h
    peel h with o1 e1
    pick h with p e2
    subst e2
    obtain rfl := Option.some.inj (ParseRun.same h)
    exact ⟨_,(scalar_ok clean le e1).2⟩
  | some j =>
  simp only at h
  unfold Document.skip_loop at h
  obtain ⟨ws,s',m,st,w,f2⟩ := list_walk clean (S := Std.Usize) id (fun r => r.isSome = true)
    (fun _ _ _ => True) (fun s n r => r = some n) (fun s x _ hx => by
      unfold Document.skip_loop.body at hx
      peel hx with o got
      peel hx with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
      rcases ParseRun.tested hx with ⟨same_,hx⟩ | ⟨ne,hx⟩
      · peel hx with e l
        cases e with
        | none => exact .inl ⟨_,(ParseRun.same hx).symm,by simp⟩
        | some e => exact .inr ⟨p,got,.inl ⟨same_,_,(ParseRun.same hx).symm,e,l,rfl⟩⟩
      · exact .inr ⟨p,got,.inr ⟨ne,_,(ParseRun.same hx).symm,rfl,trivial⟩⟩) le got h rfl
  cases f2
  exact ⟨_,w⟩

/-! Keys -/

def keyed (b : Std.U8) : Bool := (97 ≤ b.val && b.val ≤ 122) || decide (b = 45#u8)

theorem plain_key : ∀ {w : List Std.U8} {r : List Std.U8} (acc : Bytes), (∀ b ∈ w, keyed b = true) → (∃ c r', r = c::r' ∧ (c = 32#u8 ∨ c = 10#u8)) →
    plainKey acc (raw (w++58#u8::r)) = some ((raw w).reverse++acc,raw r)
  | [], r, acc, _, ⟨c,r',e,h⟩ => by
    subst e
    rw [List.nil_append,raw_cons,plainKey]
    have : (toU 58#u8 == 58 && (raw (c::r')).head?.all fun d => space d || d == 10) = true := by
      rcases h with rfl | rfl <;> simp [raw] <;> decide
    rw [this]
    simp [raw]
  | b::w, r, acc, h, e => by
    have k := h b (by simp)
    have b1 : (toU b == 58) = false := by
      rw [← u58,same_byte,beq_eq_false_iff_ne]; rintro rfl; exact absurd k (by decide)
    have b2 : (toU b == 10) = false := by
      rw [← u10,same_byte,beq_eq_false_iff_ne]; rintro rfl; exact absurd k (by decide)
    rw [List.cons_append,raw_cons,plainKey,b1,b2]
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    rw [plain_key _ (fun x m => h x (List.mem_cons_of_mem _ m)) e]
    simp [raw]

/-- A key and where its colon is. -/
theorem key_ok {t : Slice Std.U8} {i c : Std.Usize} (le : i.val ≤ t.val.length) (h : scan.key t i = ok (some c)) :
    i.val < c.val ∧ c.val < t.val.length ∧ (∀ b ∈ part t.val i.val c.val, keyed b = true) ∧
      ∀ j : Std.Usize, j.val = c.val+1 → j.val ≤ t.val.length ∧ readKey (raw (t.val.drop i.val)) = .ok (some (spelled (raw (part t.val i.val c.val)),raw (t.val.drop j.val))) := by
  have room := t.property
  have len : (Slice.len t).val = t.val.length := by simp [Slice.len]
  obtain ⟨m,m1,m2,m3,m4,_⟩ := ahead (q := keyed) t.val (Slice.len t) (by omega) (body := scan.key_loop.body t)
    (fun i h k => by
      obtain ⟨j,j1,j2,j3⟩ := adds i 1#usize (by scalar_tac)
      have j2 : Std.Usize.wrapping_add i 1#usize = j := j2
      have h' : i < Slice.len t := h
      refine ⟨j,?_,j3⟩
      simp only [scan.key_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok,j1,j2,lift,core.num.U8.is_ascii_lowercase]
      rcases Bool.or_eq_true _ _ |>.mp k with e | e
      · exact ite_eq_left e
      · by_cases l : (97 ≤ (t.val[i.val]).val && (t.val[i.val]).val ≤ 122) = true
        · exact ite_eq_left l
        · exact (ite_eq_right l).trans (ite_eq_left (of_decide_eq_true e)))
    (fun i h k => by
      have h' : i < Slice.len t := h
      have k := Bool.or_eq_false_iff.mp k
      simp only [scan.key_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok,core.num.U8.is_ascii_lowercase]
      exact (ite_eq_right (Bool.eq_false_iff.mp k.1)).trans (ite_eq_right (of_decide_eq_false k.2)))
    (fun i h => by
      have h' : ¬ i < Slice.len t := h
      simp only [scan.key_loop.body,h',↓reduceIte]) i (by omega)
  have run : scan.key_loop t i = ok m := m1
  unfold scan.key at h
  simp only [run,bind_ok,bind_tc_ok] at h
  rcases ParseRun.tested h with ⟨gt,h⟩ | ⟨_,h⟩
  swap; · simp at h
  have gt : i.val < m.val := gt
  peel h with o got
  pick h with x e
  subst e
  obtain ⟨r,at_⟩ := get_ok got
  have lt := room_ (s := [x]) at_ (by simp)
  simp only [List.length_singleton] at lt
  rcases ParseRun.tested h with ⟨isc,h⟩ | ⟨_,h⟩
  swap; · simp at h
  peel h with j e1
  have e2 := one e1 lt
  peel h with o2 got2
  pick h with y e3
  subst e3
  obtain ⟨r2,at2⟩ := get_ok got2
  have gap_ : y = 32#u8 ∨ y = 10#u8 := by
    peel h with b hb
    split at hb
    · exact .inl rfl
    · exact .inr rfl
    · cases ParseRun.same hb; simp at h
  obtain rfl : m = c := by
    peel h with b hb
    rcases ParseRun.tested h with ⟨_,h⟩ | ⟨_,h⟩
    · exact Option.some.inj (ParseRun.same h)
    · simp at h
  have letters : ∀ b ∈ part t.val i.val m.val, keyed b = true := by rw [m4]; exact fun b h => List.mem_takeWhile_imp h
  refine ⟨gt,by omega,letters,fun j' ej => ?_⟩
  obtain rfl : j' = j := UScalar.eq_of_val_eq (by omega)
  refine ⟨by omega,?_⟩
  have whole : t.val.drop i.val = part t.val i.val m.val ++ 58#u8::t.val.drop j'.val := by
    rw [drop_past (s := [x]) at_ e2,← isc,← at_]
    unfold part
    conv_lhs => rw [← List.take_append_drop (m.val-i.val) (t.val.drop i.val),List.drop_drop]
    congr 2; omega
  have full : part t.val i.val m.val ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [part] at this; omega
  have trimmed : ((raw (part t.val i.val m.val)).reverse.dropWhile space).reverse = raw (part t.val i.val m.val) := by
    cases e : (part t.val i.val m.val).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp e) full
    | cons b bs =>
      have mem : b ∈ part t.val i.val m.val := by rw [← List.mem_reverse,e]; simp
      have k := letters b mem
      have : space (toU b) = false := by
        rw [space_is (by rintro rfl; exact absurd k (by decide))]
        exact decide_eq_false (by rintro rfl; exact absurd k (by decide))
      have r1 : (raw (part t.val i.val m.val)).reverse = toU b::raw bs := by rw [← raw_cons,← e]; simp [raw]
      rw [r1,List.dropWhile_cons,this]
      simp only [Bool.false_eq_true,ite_false]
      rw [← r1,List.reverse_reverse]
  rw [whole]
  cases e : part t.val i.val m.val with
  | nil => exact absurd e full
  | cons b bs =>
    have k := letters b (by rw [e]; simp)
    have ne (x : Std.U8) (h : keyed x = false) : (toU b == toU x) = false := by
      rw [same_byte,beq_eq_false_iff_ne]; rintro rfl; rw [k] at h; cases h
    rw [List.cons_append,raw_cons,readKey]
    simp only [show (toU b == 91) = false from ne 91#u8 (by decide),show (toU b == 39) = false from ne 39#u8 (by decide),show (toU b == 34) = false from ne 34#u8 (by decide),
      Bool.or_self,Bool.false_eq_true,ite_false]
    rw [← raw_cons,← List.cons_append,plain_key [] (fun x m => letters x (by rw [e]; exact m)) ⟨y,r2,at2,gap_⟩]
    rw [e] at trimmed
    simp only [List.append_nil,Option.map_some,trimmed]
    rfl
end bald_macho_tbd_lines
