import WasmImageData
import WasmRun
import ParLaws
import WasmChunks

/-! Data segments that follow each other become one. Each byte of an input stays at its address, and what lies between them is zero. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_data bald_wasm_image_data.bald_wasm_segments WasmRun
namespace WasmSegment
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ### Segments -/

abbrev Bytes := alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)

/-- An input segment: the name of its output segment, its address and bytes, whether it is thread-local, and whether zeros may be left out. -/
abbrev Entry := Str × Std.U64 × Bytes × Bool × Bool

def text : Bytes → List Std.U8
  | .Borrowed b => b.val
  | .Owned v => v.val

def Entry.chunk (e : Entry) : Chunk := (e.2.1.val, text e.2.2.1)

/-- What an output segment fills memory with. One without an index is all zeros, and is not stored. -/
def chunk (o : segments.Output) : Chunk :=
  (o.runtime.address.val, if o.runtime.index = none then List.replicate o.runtime.size.val 0#u8 else text o.bytes)

/-- The size is right, and only a segment without an index lacks its bytes. -/
structure Sized (o : segments.Output) : Prop where
  bytes : o.runtime.index ≠ none → (text o.bytes).length = o.runtime.size.val
  zeros : o.runtime.index = none → text o.bytes = []
  index : ∀ i, o.runtime.index = some i → i = 0#u32

theorem Sized.stop {o : segments.Output} (h : Sized o) : (chunk o).stop = o.runtime.address.val+o.runtime.size.val := by
  unfold Chunk.stop chunk
  by_cases n : o.runtime.index = none
  · simp [n]
  · simp [n, h.bytes n]

/-- An output segment is made of these inputs, one after another. All of them are thread-local, or none is. -/
structure Run (o : segments.Output) (g : List Entry) : Prop where
  local_ : ∀ e ∈ g, e.2.2.2.1 = o.runtime.tls
  first : ∃ e, g.head? = some e ∧ e.chunk.1 = (chunk o).1
  last : ∃ e, g.getLast? = some e ∧ e.chunk.stop = (chunk o).stop

/-- **These output segments have the bytes of these inputs**, are in the order of their addresses, and don't overlap. -/
structure Joined (es : List Entry) (os : List segments.Output) : Prop where
  sized : ∀ o ∈ os, Sized o
  apart : os.Pairwise fun a b => (chunk a).stop ≤ (chunk b).1
  reads : ∀ a, reads (os.map chunk) a = WasmSegment.reads (es.map Entry.chunk) a
  /-- They end where the inputs do. -/
  stop : ∀ n, (∀ e ∈ es, e.chunk.stop ≤ n) → ∀ o ∈ os, (chunk o).stop ≤ n
  /-- Each input is in one of them, which is stored unless zeros may be left out. -/
  covers : ∀ e ∈ es, ∃ o ∈ os, (chunk o).1 ≤ e.chunk.1 ∧ e.chunk.stop ≤ (chunk o).stop ∧ (e.2.2.2.2 = false → o.runtime.index ≠ none)
  runs : ∃ gs : List (List Entry), gs.flatten = es ∧ List.Forall₂ Run os gs

theorem deref_text (b : Bytes) {s : Slice Std.U8}
    (h : alloc.borrow.Cow.deref (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) b = ok s) : s.val = text b := by
  cases b with
  | Borrowed b => cases same h; rfl
  | Owned v =>
    have := same (show ok (alloc.vec.Vec.deref v) = ok s from h)
    rw [← this]; simp [text, alloc.vec.Vec.deref]

theorem zeros_ok {b : Bytes} {s : Slice Std.U8} {z : Bool} (hs : s.val = text b)
    (h : (do
      let i ← core.slice.Slice.iter s
      let (zero1, _) ← core.slice.iter.IteratorSliceIter.all pending.append.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool i ()
      ok zero1) = ok z) : z = true → text b = List.replicate (text b).length 0#u8 := by
  unbind h with i, hi
  cases same hi
  rw [core.slice.iter.IteratorSliceIter.all_eq _ () (fun b => decide (b = 0#u8)) (fun _ => rfl)] at h
  simp only [bind_ok] at h
  have h := same h
  rintro rfl
  rw [List.drop_zero, hs] at h
  exact List.eq_replicate_iff.mpr ⟨rfl, by simpa using h⟩

/-- A segment of its own. -/
theorem Joined.fresh {es : List Entry} {os : List segments.Output} (h : Joined es os) {e : Entry} (order : ∀ x ∈ es, x.chunk.stop ≤ e.2.1.val)
    {o : segments.Output} (sized : Sized o) (is : chunk o = e.chunk) (kept : e.2.2.2.2 = false → o.runtime.index ≠ none) (own : e.2.2.2.1 = o.runtime.tls) :
    Joined (es ++ [e]) (os ++ [o]) := by
  have before := h.stop _ order
  refine ⟨?_, ?_, fun a => ?_, fun n le o' mem => ?_, fun x mem => ?_, ?_⟩
  · simpa [or_imp, forall_and] using ⟨h.sized, sized⟩
  · refine List.pairwise_append.mpr ⟨h.apart, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    rw [is]; exact before a ha
  · rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, is]
    exact reads_snoc h.reads (List.forall_mem_map.mpr before) (List.forall_mem_map.mpr order) a
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.stop n (fun x hx => le x (by simp [hx])) _ mem
    · cases List.mem_singleton.mp mem
      rw [is]; exact le e (by simp)
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o', om, rest⟩ := h.covers x mem
      exact ⟨o', List.mem_append_left _ om, rest⟩
    · cases List.mem_singleton.mp mem
      exact ⟨o, by simp, by rw [is], by rw [is], kept⟩
  · obtain ⟨gs, flat, runs⟩ := h.runs
    refine ⟨gs ++ [[e]], by simp [flat], List.rel_append runs (.cons ⟨fun x mem => ?_, ⟨e, rfl, by rw [is]⟩, ⟨e, rfl, by rw [is]⟩⟩ .nil)⟩
    cases List.mem_singleton.mp mem; exact own

private theorem split_last {α β : Type} {R : α → β → Prop} {x : α} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R (xs ++ [x]) ys →
    ∃ zs y, ys = zs ++ [y] ∧ List.Forall₂ R xs zs ∧ R x y
  | [], _, .cons one .nil => ⟨[], _, rfl, .nil, one⟩
  | _ :: _, _, .cons one rest => by
    obtain ⟨zs, y, rfl, more, last⟩ := split_last rest
    exact ⟨_ :: zs, y, rfl, .cons one more, last⟩

/-- The last segment takes the next input. -/
theorem Joined.extend {es : List Entry} {os : List segments.Output} {o o' : segments.Output} (h : Joined es (os ++ [o])) {e : Entry}
    (order : ∀ x ∈ es, x.chunk.stop ≤ e.2.1.val) (sized : Sized o') (start : (chunk o').1 = (chunk o).1)
    (is : (chunk o').2 = (chunk o).2 ++ List.replicate (e.2.1.val-(chunk o).stop) 0#u8 ++ e.chunk.2)
    (index : o'.runtime.index = o.runtime.index) (kept : e.2.2.2.2 = false → o'.runtime.index ≠ none)
    (same : o'.runtime.tls = o.runtime.tls) (own : e.2.2.2.1 = o.runtime.tls) :
    Joined (es ++ [e]) (os ++ [o']) := by
  have before := h.stop _ order
  have last := before o (by simp)
  have both : chunk o' = ((chunk o).1, (chunk o).2 ++ List.replicate (e.2.1.val-((chunk o).1+(chunk o).2.length)) 0#u8 ++ e.chunk.2) :=
    Prod.ext start is
  have stop : (chunk o').stop = e.chunk.stop := by
    rw [both]
    simp only [Chunk.stop, Entry.chunk, List.length_append, List.length_replicate] at last ⊢
    omega
  obtain ⟨apart, -, one⟩ := List.pairwise_append.mp h.apart
  refine ⟨?_, ?_, fun a => ?_, fun n le o'' mem => ?_, fun x mem => ?_, ?_⟩
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.sized x (by simp [mem])
    · cases List.mem_singleton.mp mem; exact sized
  · refine List.pairwise_append.mpr ⟨apart, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    rw [start]; exact one a ha o (by simp)
  · rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, both, reads_joined _ last]
    have := reads_snoc (c := e.chunk) h.reads (List.forall_mem_map.mpr before) (List.forall_mem_map.mpr order) a
    simpa [Entry.chunk] using this
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.stop n (fun x hx => le x (by simp [hx])) _ (by simp [mem])
    · cases List.mem_singleton.mp mem
      rw [stop]; exact le e (by simp)
  · have low : (chunk o).1 ≤ (chunk o).stop := Nat.le_add_right _ _
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o'', om, one, two, three⟩ := h.covers x mem
      rcases List.mem_append.mp om with om | om
      · exact ⟨o'', List.mem_append_left _ om, one, two, three⟩
      · cases List.mem_singleton.mp om
        have : e.2.1.val ≤ e.chunk.stop := Nat.le_add_right _ _
        exact ⟨o', by simp, by rw [start]; exact one, by rw [stop]; omega, by rw [index]; exact three⟩
    · cases List.mem_singleton.mp mem
      exact ⟨o', by simp, by rw [start]; exact Nat.le_trans low last, by rw [stop], kept⟩
  · obtain ⟨gs, flat, runs⟩ := h.runs
    obtain ⟨before_, g, rfl, one_, run⟩ := split_last runs
    refine ⟨before_ ++ [g ++ [e]], by rw [← flat]; simp, List.rel_append one_ (.cons ⟨fun x mem => ?_, ?_, ⟨e, by simp, stop.symm⟩⟩ .nil)⟩
    · rw [same]
      rcases List.mem_append.mp mem with mem | mem
      · exact run.local_ x mem
      · cases List.mem_singleton.mp mem; exact own
    · obtain ⟨x, head, at_⟩ := run.first
      exact ⟨x, by simp [List.head?_append, head], by rw [at_, start]⟩

theorem set_last {α : Type} {xs : List α} {x y : α} (h : xs.getLast? = some x) :
    ∃ pre, xs = pre ++ [x] ∧ xs.set (xs.length-1) y = pre ++ [y] := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp h
  exact ⟨pre, rfl, by simp⟩

variable {σ : Type} [Foreign σ] [Calls σ]

theorem fresh_fits {zero : Bool} {bytes c : Bytes} {i : Option Std.U32} {x : Std.U32} {m : String} {address : Std.U64} {tls : Bool}
    (zeros : zero = true → text bytes = List.replicate (text bytes).length 0#u8) (size : x.val = (text bytes).length)
    (hi : core.bool.Bool.then_some (decide ¬zero = true) 0#u32 = ok i)
    (hc : (if zero = true then core.convert.IntoFrom.into (alloc.borrow.CowASliceVec.Insts.CoreConvertFromVec core.clone.CloneU8) (alloc.vec.Vec.new Std.U8)
      else ok bytes) = ok c) :
    Sized ⟨m, ⟨i, address, x, tls⟩, c⟩ ∧ chunk ⟨m, ⟨i, address, x, tls⟩, c⟩ = (address.val, text bytes) ∧ (zero = false → i ≠ none) := by
  cases zero with
  | true =>
    cases same hi
    cases same (show ok (alloc.borrow.Cow.Owned (alloc.vec.Vec.new Std.U8)) = ok c from hc)
    refine ⟨⟨nofun, fun _ => rfl, nofun⟩, ?_, nofun⟩
    simp [chunk, size, ← zeros rfl]
  | false =>
    cases same hi
    cases same hc
    refine ⟨⟨fun _ => size.symm, nofun, fun i e => (Option.some.inj e).symm⟩, ?_, fun _ => nofun⟩
    simp [chunk]

/-- Room for `zeros` and more bytes at the end of the bytes of a segment. -/
theorem grown {b : Bytes} {v v' v'' w : alloc.vec.Vec Std.U8} {back back'} {n : Std.Usize} {s : Slice Std.U8}
    (one : alloc.borrow.Cow.to_mut (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) b = ok (v, back))
    (two : alloc.vec.Vec.resize core.clone.CloneU8 v n 0#u8 = ok v')
    (three : alloc.borrow.Cow.to_mut (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) (back v') = ok (v'', back'))
    (four : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v'' s = ok w) (le : (text b).length ≤ n.val) :
    text (back' w) = text b ++ List.replicate (n.val-(text b).length) 0#u8 ++ s.val := by
  have clones : ∀ x : Std.U8, core.clone.CloneU8.clone x = ok x := fun _ => rfl
  have v_ : v.val = text b ∧ back = .Owned := by
    unfold alloc.borrow.Cow.to_mut at one
    cases b with
    | Borrowed b =>
      obtain ⟨o, run, is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 b fun x _ => clones x)
      change (do let o ← alloc.slice.Slice.to_vec core.clone.CloneU8 b; ok (o, _)) = _ at one
      obtain ⟨o', hp, one⟩ := step one
      cases same (run.symm.trans hp)
      cases same one
      exact ⟨by rw [is]; rfl, rfl⟩
    | Owned o =>
      obtain ⟨o', hp, one⟩ := step one
      cases same (show ok o = ok o' from hp)
      cases same one
      exact ⟨rfl, rfl⟩
  obtain ⟨v_, rfl⟩ := v_
  unfold alloc.borrow.Cow.to_mut at three
  obtain ⟨o, hp, three⟩ := step three
  cases same (show ok v' = ok o from hp)
  cases same three
  obtain ⟨u, run, is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n 0#u8 (clones _))
  cases same (run.symm.trans two)
  unfold alloc.vec.Vec.extend_from_slice at four
  split at four
  rotate_left
  · simp at four
  obtain ⟨x, run, same_, -⟩ := Straight.result (List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) fun x _ => clones x)
  obtain ⟨o, hp, four⟩ := step four
  cases same (run.symm.trans hp)
  cases same four
  show (alloc.vec.Vec.from _ _).val = _
  rw [alloc.vec.Vec.from_val, is, v_, same_]
  simp [List.resize, le]

/-- The end of `append`: a segment of its own. -/
macro "fresh " run:ident " with " zeros:ident ", " kept:ident ", " h:ident ", " order:ident ", " old:term : tactic => `(tactic| (
  unbind $run with s2, hs2
  unbind $run with s3, hs3
  unbind $run with r, hr
  rcases small hr with ok_ | err
  · obtain ⟨x, eq, hx⟩ := ok_
    subst eq
    rw [branch_ok, bind_ok] at $run:ident
    dsimp only at $run:ident
    unbind $run with i, hi
    unbind $run with c, hc
    unbind $run with os2, push
    cases same $run
    have len := deref_text _ hs3
    have size : x.val = _ := hx.trans (congrArg List.length len)
    rw [(pushed push).trans (congrArg (· ++ [_]) $old:term)]
    refine Joined.fresh $h $order ?_ ?_ ?_ rfl
    · exact (fresh_fits $zeros size hi hc).1
    · exact (fresh_fits $zeros size hi hc).2.1
    · exact fun no => (fresh_fits (m := "") (address := 0#u64) (tls := false) $zeros size hi hc).2.2 ($kept no)
  · subst err
    rw [branch_err, bind_ok] at $run:ident
    dsimp only at $run:ident
    unbind $run with r1, hr1
    obtain ⟨f, eq⟩ := residual_err hr1
    subst eq
    cases same $run))

theorem append_ok {os os' : alloc.vec.Vec segments.Output} {n : Str} {address : Std.U64} {bytes : Bytes} {tls omit_ : Bool}
    (run : pending.append os n address bytes tls omit_ = ok (.Ok (), os')) {es : List Entry} (h : Joined es os.val)
    (order : ∀ x ∈ es, x.chunk.stop ≤ address.val) : Joined (es ++ [(n, address, bytes, tls, omit_)]) os'.val := by
  unfold pending.append at run
  unbind run with zero, hz
  have zeros : zero = true → text bytes = List.replicate (text bytes).length 0#u8 := by
    split at hz
    · unbind hz with s, hs
      exact zeros_ok (deref_text _ hs) hz
    · cases same hz; nofun
  have kept_ : omit_ = false → zero = false := by
    rintro rfl
    exact (same hz).symm
  clear hz
  unbind run with x, hx
  cases lifted hx
  simp only [alloc.vec.Vec.deref_mut, core.slice.Slice.last_mut, bind_ok, uncurry_apply_pair] at run
  have old : ∀ o, os.val.getLast? = some o → ∀ le, (Slice.from (os.val.set (os.val.length-1) o) le).val = os.val := by
    intro o last le
    obtain ⟨pre, eq, set⟩ := set_last (y := o) last
    rw [Slice.from_val, set, eq]
  cases last : os.val.getLast? with
  | none =>
    have last' : os.slice.val.getLast? = none := last
    simp only [last'] at run
    fresh run with zeros, kept_, h, order, (rfl : _ = os.val)
  | some o =>
    have last' : os.slice.val.getLast? = some o := last
    simp only [last'] at run
    unbind run with b, hb
    have kept := old o last
    have there := set_last (y := o) last
    split at run
    rotate_left
    · fresh run with zeros, kept_, h, order, (kept _)
    split at run
    rotate_left
    · fresh run with zeros, kept_, h, order, (kept _)
    rename_i own
    split at run
    rotate_left
    · fresh run with zeros, kept_, h, order, (kept _)
    next same_ =>
    obtain ⟨pre, eq, -⟩ := there
    rw [eq] at h
    have sized := h.sized o (by simp)
    have le := h.stop _ order o (by simp)
    have stop := sized.stop
    unbind run with i, hi
    have hi := minus64 (by first | exact .inl hi | exact .inr hi) (by omega)
    unbind run with r, hr
    rcases index_ok hr with ok_ | rfl
    rotate_left
    · rw [branch_err, bind_ok] at run
      dsimp only at run
      unbind run with r1, hr1
      obtain ⟨f, rfl⟩ := residual_err hr1
      cases same run
    obtain ⟨at_, rfl, hat⟩ := ok_
    rw [branch_ok, bind_ok] at run
    dsimp only at run
    unbind run with s1, hs1
    have len := deref_text _ hs1
    unbind run with o2, ho2
    unbind run with r1, hr1
    have sum := Std.Usize.checked_add_bv_spec at_ s1.len
    rw [← lifted ho2] at sum
    cases o2 with
    | none =>
      cases same hr1
      rw [branch_err, bind_ok] at run
      dsimp only at run
      unbind run with r2, hr2
      obtain ⟨f, rfl⟩ := residual_err hr2
      cases same run
    | some all_ =>
    cases same hr1
    rw [branch_ok, bind_ok] at run
    dsimp only at run
    unbind run with r2, hr2
    unbind run with r3, hr3
    rcases small hr2 with ok_ | rfl
    rotate_left
    · cases same hr3
      rw [branch_err, bind_ok] at run
      dsimp only at run
      unbind run with r4, hr4
      obtain ⟨f, rfl⟩ := residual_err hr4
      cases same run
    obtain ⟨size, rfl, hsize⟩ := ok_
    cases same hr3
    rw [branch_ok, bind_ok] at run
    dsimp only at run
    have total : size.val = address.val-o.runtime.address.val+(text bytes).length := by
      rw [hsize, sum.2.1, hat, hi, ← len]; rfl
    have joined : ∀ o' : segments.Output, Sized o' → o'.runtime.address = o.runtime.address →
        (chunk o').2 = (chunk o).2 ++ List.replicate (address.val-(chunk o).stop) 0#u8 ++ text bytes → o'.runtime.index = o.runtime.index → o'.runtime.tls = o.runtime.tls → ∀ p,
        Joined (es ++ [(n, address, bytes, tls, omit_)]) (Slice.from (os.val.set (os.val.length-1) o') p).val := by
      intro o' sized' start is index alike p
      obtain ⟨pre', eq', set⟩ := set_last (y := o') last
      cases List.append_inj_left' (eq.symm.trans eq') rfl
      rw [Slice.from_val, set]
      exact h.extend (e := (n, address, bytes, tls, omit_)) order sized' (congrArg (·.val) start) is index (fun no => by
        rw [index]
        intro none_
        rw [kept_ no, none_] at same_
        simp at same_) alike own.symm
    split at run
    next yes =>
      cases same run
      have none_ : o.runtime.index = none := by simpa [yes] using same_
      refine joined ⟨o.name, ⟨o.runtime.index, o.runtime.address, size, o.runtime.tls⟩, o.bytes⟩
        ⟨fun some_ => absurd none_ some_, sized.zeros, sized.index⟩ rfl ?_ rfl rfl _
      rw [stop]
      simp only [chunk, none_, ite_true]
      rw [zeros yes, List.replicate_append_replicate, List.replicate_append_replicate]
      congr 1
      omega
    next no =>
      have some_ : o.runtime.index ≠ none := fun e => no (by simpa [e] using same_.symm)
      unbind run with v, one
      obtain ⟨v, back⟩ := v
      simp only [uncurry_apply_pair] at run
      unbind run with v1, two
      unbind run with v2, three
      obtain ⟨v2, back2⟩ := v2
      simp only [uncurry_apply_pair] at run
      unbind run with v3, four
      cases same run
      have full := sized.bytes some_
      have new := grown one two three four (by omega)
      have bytes_ : text (back2 v3) = text o.bytes ++ List.replicate (address.val-(chunk o).stop) 0#u8 ++ text bytes := by
        rw [new, len, show at_.val-(text o.bytes).length = address.val-(chunk o).stop by omega]
      refine joined ⟨o.name, ⟨o.runtime.index, o.runtime.address, size, o.runtime.tls⟩, back2 v3⟩
        ⟨fun _ => ?_, fun none_ => absurd none_ some_, sized.index⟩ rfl ?_ rfl rfl _
      · rw [bytes_]; simp only [List.length_append, List.length_replicate]; omega
      · simpa only [chunk, some_, ite_false] using bytes_

/-! ### All segments -/

/-- `a` ends before `b` starts. -/
abbrev Before (a b : Entry) : Prop := a.chunk.stop ≤ b.chunk.1

theorem finish_loop_ok (rest : List Entry) {it : alloc.vec.into_iter.IntoIter Entry} (is : it.val = rest) {os os' : alloc.vec.Vec segments.Output}
    {o} (run : pending.Pending.finish_loop it os = ok (os', o)) {es : List Entry} (h : Joined es os.val) (order : (es ++ rest).Pairwise Before) :
    (o = none → Joined (es ++ rest) os'.val) ∧ ∀ r, o = some r → ∃ e, r = .Err e := by
  induction rest generalizing it os es with
  | nil =>
    unfold pending.Pending.finish_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold pending.Pending.finish_loop.body alloc.vec.into_iter.IteratorIntoIter.next at hx
    split at hx
    · simp only [bind_ok, uncurry_apply_pair] at hx
      cases same hx
      cases same run
      exact ⟨fun _ => by simpa using h, nofun⟩
    next e => cases is.symm.trans e
  | cons e rest ih =>
    unfold pending.Pending.finish_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold pending.Pending.finish_loop.body alloc.vec.into_iter.IteratorIntoIter.next at hx
    split at hx
    next e' => rw [is] at e'; cases e'
    next hd tl e' =>
    cases is.symm.trans e'
    obtain ⟨n, address, bytes, tls, omit_⟩ := e
    simp only [bind_ok, uncurry_apply_pair] at hx
    unbind hx with y, one
    obtain ⟨r, os1⟩ := y
    simp only [uncurry_apply_pair] at hx
    cases r with
    | Err e =>
      rw [branch_err, bind_ok] at hx
      dsimp only at hx
      unbind hx with r1, hr1
      cases same hx
      cases same run
      exact ⟨nofun, fun r e => by cases e; exact residual_err hr1⟩
    | Ok u =>
      rw [branch_ok, bind_ok] at hx
      cases same hx
      have next_ := append_ok one h fun x mem => (List.pairwise_append.mp order).2.2 x mem (n, address, bytes, tls, omit_) (by simp)
      simpa using ih (by simp) run next_ (by simpa using order)

/-- Elements with one key keep their order in a stable sort. -/
theorem sorted_apart {es : List Entry}
    (h : es.Pairwise fun a b => Before a b ∨ Before b a ∧ b.chunk.1 < a.chunk.1) :
    (es.mergeSort fun a b => decide (a.chunk.1 ≤ b.chunk.1)).Pairwise Before := by
  generalize hle : (fun a b : Entry => decide (a.chunk.1 ≤ b.chunk.1)) = le
  have trans : ∀ a b c : Entry, le a b → le b c → le a c := by subst hle; intro a b c; simp only [decide_eq_true_eq]; omega
  have total : ∀ a b : Entry, le a b || le b a := by subst hle; intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have sorted := List.pairwise_mergeSort trans total es
  have perm := List.mergeSort_perm es le
  -- Those with one address are in their old order.
  have ties : ∀ k, (es.mergeSort le).filter (fun e => e.chunk.1 = k) = es.filter fun e => e.chunk.1 = k := by
    intro k
    have pairs : (es.filter fun e => decide (e.chunk.1 = k)).Pairwise fun a b => le a b := by
      refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
      have ha := (List.mem_filter.mp ha).2
      have hb := (List.mem_filter.mp hb).2
      subst hle
      simp only [decide_eq_true_eq] at ha hb ⊢
      omega
    have sub := (List.sublist_mergeSort trans total pairs List.filter_sublist).filter fun e => decide (e.chunk.1 = k)
    rw [List.filter_filter] at sub
    simp only [Bool.and_self] at sub
    exact (sub.eq_of_length (perm.filter _).length_eq.symm).symm
  have apart : ∀ a ∈ es, ∀ b ∈ es, a.chunk.1 < b.chunk.1 → Before a b := by
    have le_stop : ∀ e : Entry, e.chunk.1 ≤ e.chunk.stop := fun e => Nat.le_add_right _ _
    have : Std.Symm fun a b : Entry => (a.chunk.1 < b.chunk.1 → Before a b) ∧ (b.chunk.1 < a.chunk.1 → Before b a) :=
      ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
    have all := List.Pairwise.forall_of_forall (l := es)
      (R := fun a b : Entry => (a.chunk.1 < b.chunk.1 → Before a b) ∧ (b.chunk.1 < a.chunk.1 → Before b a))
      (fun _ _ => ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩)
      (h.imp fun {a b} h => by
        have := le_stop a
        have := le_stop b
        unfold Before at h ⊢
        constructor <;> intro <;> omega)
    exact fun a ha b hb => (all ha hb).1
  rw [List.pairwise_iff_forall_sublist] at sorted h ⊢
  intro a b sub
  have le_ : a.chunk.1 ≤ b.chunk.1 := by have := sorted sub; subst hle; simpa using this
  by_cases tie : a.chunk.1 = b.chunk.1
  · have sub := sub.filter fun e => decide (e.chunk.1 = b.chunk.1)
    rw [ties] at sub
    rcases h ((by simpa [tie] using sub : [a,b].Sublist _).trans List.filter_sublist) with h | h
    · exact h
    · omega
  · exact apart a (perm.subset (sub.subset (by simp))) b (perm.subset (sub.subset (by simp))) (by omega)

/-- What was pushed so far. Segments that should come in order are joined at once. -/
def Holds : pending.Pending → List Entry → Prop
  | .Ordered os error => fun es => error = none → es.Pairwise Before → Joined es os.val
  | .Unordered entries => fun es => entries.val = es

def InOrder : pending.Pending → Bool
  | .Ordered .. => true
  | .Unordered _ => false

theorem push_ok {p q : pending.Pending} {e : Entry} (run : pending.Pending.push p e = ok q) {es : List Entry} (h : Holds p es) :
    Holds q (es ++ [e]) ∧ InOrder q = InOrder p := by
  obtain ⟨n, address, bytes, tls, omit_⟩ := e
  cases p with
  | Unordered entries =>
    unfold pending.Pending.push at run
    unbind run with v, hv
    cases same run
    exact ⟨(pushed hv).trans (congrArg (· ++ _) h), rfl⟩
  | Ordered os error =>
    cases error with
    | some e => cases same run; exact ⟨nofun, rfl⟩
    | none =>
      unfold pending.Pending.push at run
      dsimp only [core.option.Option.is_none, Option.isNone, ite_true] at run
      unbind run with x, one
      obtain ⟨r, os'⟩ := x
      simp only [uncurry_apply_pair] at run
      unbind run with error, two
      cases same run
      refine ⟨fun none_ order => ?_, rfl⟩
      obtain ⟨before, -, last⟩ := List.pairwise_append.mp order
      subst none_
      cases r with
      | Ok u => exact append_ok one (h rfl before) fun x mem => last x mem (n, address, bytes, tls, omit_) (by simp)
      | Err e => cases same two

/-- **All pushed segments are in the output, each at its address.** -/
theorem finish_ok {p : pending.Pending} {os : alloc.vec.Vec segments.Output} (run : pending.Pending.finish p = ok (.Ok os)) {es : List Entry}
    (h : Holds p es) (order : InOrder p = true → es.Pairwise Before)
    (apart : es.Pairwise fun a b => Before a b ∨ Before b a ∧ b.chunk.1 < a.chunk.1) :
    ∃ es' : List Entry, es'.Perm es ∧ es'.Pairwise Before ∧ Joined es' os.val := by
  cases p with
  | Ordered os' error =>
    cases error with
    | some e => cases same run
    | none => cases same run; exact ⟨es, .refl _, order rfl, h rfl (order rfl)⟩
  | Unordered entries =>
    cases h
    unfold pending.Pending.finish at run
    unbind run with x, hx
    cases lifted hx
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair] at run
    unbind run with s, sorts
    obtain ⟨s', run', is⟩ := ParLaws.stable_ok (s := entries.slice) (ParLaws.order_nat (fun e : Entry => e.chunk.1)
      (cmp := fun a b => do
        let (x, _) ← pending.Pending.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleShared0StrU64Cow1SliceU8VecU8BoolBoolU64.call_mut () a
        let (y, _) ← pending.Pending.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleShared0StrU64Cow1SliceU8VecU8BoolBoolU64.call_mut () b
        core.cmp.OrdU64.cmp x y) fun a _ b _ => by
        obtain ⟨_, a, _⟩ := a
        obtain ⟨_, b, _⟩ := b
        change Std.bind (ok (a, _)) (fun x => Std.bind (ok (b, _)) fun y => core.cmp.OrdU64.cmp x.1 y.1) = _
        simp only [bind_ok]
        rfl)
    cases same (run'.symm.trans sorts)
    unbind run with it, hit
    cases same hit
    unbind run with y, hy
    obtain ⟨os', o⟩ := y
    simp only [uncurry_apply_pair] at run
    have sorted : s.val = entries.val.mergeSort fun a b : Entry => decide (a.chunk.1 ≤ b.chunk.1) := by
      refine is.trans ?_
      congr 1
      funext a b
      rw [← decide_not]
      exact decide_eq_decide.mpr Nat.not_lt
    have pairs := sorted_apart apart
    cases o with
    | some r =>
      cases same run
      obtain ⟨_, eq⟩ := (finish_loop_ok _ sorted hy (es := []) ⟨by simp, by simp, fun _ => rfl, by simp, by simp, [], rfl, .nil⟩ pairs).2 _ rfl
      cases eq
    | none =>
    cases same run
    exact ⟨_, List.mergeSort_perm _ _, pairs, (finish_loop_ok _ sorted hy (es := []) ⟨by simp, by simp, fun _ => rfl, by simp, by simp, [], rfl, .nil⟩ pairs).1 rfl⟩

theorem Joined.at_ {es : List Entry} {os : List segments.Output} (h : Joined es os) (order : es.Pairwise Before) {e : Entry} (mem : e ∈ es)
    {i : Nat} (lt : i < e.chunk.2.length) : WasmSegment.reads (os.map chunk) (e.chunk.1+i) = e.chunk.2[i] := by
  rw [h.reads]
  exact reads_at (List.pairwise_map.mpr order) (List.mem_map_of_mem mem) lt

#print axioms finish_ok

end WasmSegment
