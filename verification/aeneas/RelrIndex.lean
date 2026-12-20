import RelrSlot

/-! Reconstruct the dynamic-symbol map from the surviving import indices
and the two source positions of each export in final hash order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Changes.Indices
open decode Reader Edit InPlace alloc.vec core.iter.adapters

abbrev Words := List Std.U32
abbrev word (n : Nat) := scalar (ty := .U32) n

def assign {α : Type} (place : α → Option Std.Usize) : Nat → List α → Words → Words
  | _, [], xs => xs
  | n, e :: es, xs =>
    let next := match place e with
      | some i => xs.set i.val (word n)
      | none => xs
    assign place (n+1) es next

@[simp] theorem length {α : Type} (place : α → Option Std.Usize) (n : Nat) (es : List α) (xs : Words) :
    (assign place n es xs).length = xs.length := by
  induction es generalizing n xs with
  | nil => rfl
  | cons e es ih => cases h : place e <;> simp [assign, h, ih]

private theorem castEq (n : Std.Usize) (h : n.val ≤ Std.U32.max) :
    UScalar.cast .U32 n = word n.val := by
  have eq := UScalar.cast_inBounds_spec .U32 n (by scalar_tac)
  simp only [lift, WP.spec_ok] at eq
  apply UScalar.eq_of_val_eq
  rw [eq]
  exact (Nat.mod_eq_of_lt (show n.val < 2^32 by scalar_tac)).symm

theorem survivors (s : Slice Std.Usize) (i : Nat) (n : Std.Usize) (xs : List Std.Usize)
    (tail : s.val.drop i = xs) (v : Vec Std.U32)
    (valid : ∀ x ∈ xs, x.val < v.val.length)
    (room : n.val + xs.length ≤ Std.Usize.max) (fits : n.val + xs.length ≤ Std.U32.max) :
    ∃ w, symbol_indices_loop0 ⟨⟨s,i⟩,n⟩ v = ok w ∧ w.val = assign some n.val xs v.val := by
  induction xs generalizing i n v with
  | nil =>
    refine ⟨v,?_,rfl⟩
    unfold symbol_indices_loop0
    rw [loop.eq_1]
    simp [symbol_indices_loop0.body, enumerate.IteratorEnumerate.next, doneSlice s i tail]
  | cons x xs ih =>
    rw [List.length_cons] at room fits
    have item := nextItem s i x xs tail
    obtain ⟨inc, val⟩ := plus n 1#usize (by simp; omega)
    simp only [show (1#usize).val = 1 by simp] at val
    obtain ⟨⟨_,f⟩, run, _, set⟩ := returned (Vec.index_mut_usize_spec v x (valid _ List.mem_cons_self))
    obtain ⟨w, next, eq⟩ := ih (i+1) (n.wrapping_add 1#usize) (by rw [← List.drop_drop, tail]; rfl)
      (v.set x (word n.val)) (by intro y hy; simpa using valid y (List.mem_cons_of_mem _ hy))
      (by omega) (by omega)
    refine ⟨w,?_,by simpa [assign, val] using eq⟩
    unfold symbol_indices_loop0 at next ⊢
    rw [loop.eq_1]
    simp [symbol_indices_loop0.body, enumerate.IteratorEnumerate.next, item, inc,
      Vec.index_mut_slice_index, run, set, lift, castEq n (by omega)] at next ⊢
    exact next

theorem imports (i n : Std.Usize) (v : Vec Std.U32) (le : i.val ≤ n.val)
    (room : v.val.length + (n.val - i.val) ≤ Std.Usize.max) (fits : n.val ≤ Std.U32.max) :
    ∃ w, symbol_indices_loop1 ⟨i,n⟩ v = ok w ∧
      w.val = v.val ++ (List.range' i.val (n.val - i.val)).map word := by
  generalize count : n.val - i.val = d
  induction d generalizing i v with
  | zero =>
    have h : i = n := UScalar.eq_of_val_eq (by omega)
    subst i
    refine ⟨v,?_, by simp⟩
    unfold symbol_indices_loop1
    rw [loop.eq_1]
    simp [symbol_indices_loop1.body, endIndex]
  | succ d ih =>
    obtain ⟨j, val, step⟩ := nextIndex i n (by omega)
    obtain ⟨u, push, added⟩ := returned (Vec.push_spec v (word i.val) (by omega))
    obtain ⟨w, run, eq⟩ := ih j u (by omega) (by rw [added]; simp; omega) (by omega)
    refine ⟨w,?_,by simp [eq, added, val, List.range']⟩
    unfold symbol_indices_loop1 at run ⊢
    rw [loop.eq_1]
    simp [symbol_indices_loop1.body, step, lift, castEq i (by omega), push] at run ⊢
    exact run

abbrev Place := decode.Entry → Option Std.Usize

def Valid (place : Place) (es : List decode.Entry) (len : Nat) :=
  ∀ e ∈ es, ∀ i, place e = some i → i.val < len

private theorem checked (x : Std.Usize) (fit : x.val ≤ Std.U32.max) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x =
      ok (core.result.Result.Ok (word x.val)) := by
  obtain ⟨r, run, yes, _⟩ := returned
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
  obtain ⟨v, hv, eq⟩ := yes fit
  have val : v = word x.val := UScalar.eq_of_val_eq
    (eq.trans (Nat.mod_eq_of_lt (show x.val < 2^32 by scalar_tac)).symm)
  rw [run, hv, val]

-- The checked build binds addition, the unchecked build uses wrapping_add.
set_option linter.unusedSimpArgs false in
theorem exports {F : Type} (fn : core.ops.function.Fn F decode.Entry (Option Std.Usize)) (f : F)
    (place : Place) (call : ∀ x, fn.call f x = ok (place x)) (s : Slice decode.Entry)
    (base : Std.Usize) (i : Nat) (n : Std.Usize) (es : List decode.Entry)
    (tail : s.val.drop i = es) (v : Slice Std.U32) (valid : Valid place es v.val.length)
    (room : base.val + n.val + es.length ≤ Std.Usize.max)
    (fits : base.val + n.val + es.length ≤ Std.U32.max) :
    ∃ w, map_exports_loop fn ⟨⟨s,i⟩,n⟩ v base f = ok (some (), w) ∧
      w.val = assign place (base.val + n.val) es v.val := by
  induction es generalizing i n v with
  | nil =>
    refine ⟨v,?_,rfl⟩
    unfold map_exports_loop
    rw [loop.eq_1]
    simp [map_exports_loop.body, enumerate.IteratorEnumerate.next, doneSlice s i tail]
  | cons e es ih =>
    rw [List.length_cons] at room fits
    have item := nextItem s i e es tail
    obtain ⟨inc, val⟩ := plus n 1#usize (by simp; omega)
    simp only [show (1#usize).val = 1 by simp] at val
    have step := ih (i+1) (n.wrapping_add 1#usize) (by rw [← List.drop_drop, tail]; rfl)
    have rest : Valid place es v.val.length := fun x hx => valid x (List.mem_cons_of_mem _ hx)
    cases dest : place e with
    | none =>
      obtain ⟨w, next, eq⟩ := step v rest (by omega) (by omega)
      refine ⟨w, ?_, by simpa [assign, dest, val, Nat.add_assoc] using eq⟩
      unfold map_exports_loop at next ⊢
      rw [loop.eq_1]
      simp [map_exports_loop.body, enumerate.IteratorEnumerate.next, item, inc, call, dest] at next ⊢
      exact next
    | some j =>
      obtain ⟨add, total⟩ := plus base n (by omega)
      have cast := checked (base.wrapping_add n) (by omega)
      rw [total] at cast
      obtain ⟨u, write, changed⟩ := returned (Slice.update_spec v j (word (base.val+n.val))
        (valid e List.mem_cons_self j dest))
      obtain ⟨w, next, eq⟩ := step u (by simpa [changed] using rest) (by omega) (by omega)
      refine ⟨w, ?_, by simpa [assign, dest, val, changed, Nat.add_assoc] using eq⟩
      unfold map_exports_loop at next ⊢
      rw [loop.eq_1]
      simp [map_exports_loop.body, enumerate.IteratorEnumerate.next, item, inc, call, dest, add, lift, cast,
        core.result.Result.ok, core.option.Try.branch, write] at next ⊢
      exact next

/-- A well-formed post-sort plan. Old positions refer to the input table,
numbered positions refer to the names requested by the patch. -/
structure Inputs where
  count : Std.Usize
  numbered : Std.Usize
  stay : Slice Std.Usize
  base : Std.Usize
  entries : Slice decode.Entry
  importsFit : stay.val.length ≤ base.val
  survivorsFit : ∀ x ∈ stay.val, x.val < count.val
  oldFit : Valid decode.Entry.old entries.val count.val
  namesFit : Valid decode.Entry.numbered entries.val numbered.val
  sizeFit : base.val + entries.val.length ≤ Std.Usize.max
  idsFit : base.val + entries.val.length ≤ Std.U32.max
  space : count.val + (base.val - stay.val.length) + numbered.val ≤ Std.Usize.max

def emptyMap (n : Std.Usize) := List.replicate n.val (4294967295#u32)

def expected (p : Inputs) : Words :=
  let imports := assign some 0 p.stay.val (emptyMap p.count)
  let old := assign decode.Entry.old p.base.val p.entries.val imports
  let fresh := (List.range' p.stay.val.length (p.base.val - p.stay.val.length)).map word
  let names := assign decode.Entry.numbered p.base.val p.entries.val (emptyMap p.numbered)
  old ++ fresh ++ names

def spec (p : Inputs) : Slice Std.U32 :=
  Slice.from (expected p) (by simpa [expected, emptyMap, Nat.add_assoc] using p.space)

def build (p : Inputs) : Result (Slice Std.U32) := do
  let out ← symbol_indices p.count p.numbered p.stay p.base p.entries
  match out with
  | some v => ok v.deref
  | none => fail .panic

private theorem blank (n : Std.Usize) :
    ∃ v, alloc.vec.from_elem_global core.clone.CloneU32 GONE n = ok v ∧ v.val = emptyMap n := by
  obtain ⟨v, run, eq, _⟩ := returned (alloc.vec.from_elem_global_spec core.clone.CloneU32 GONE n rfl)
  exact ⟨v, run, by rw [eq]; simp [emptyMap, GONE, show core.num.U32.MAX = 4294967295#u32 from rfl]⟩

private theorem mapped {F : Type} (fn : core.ops.function.Fn F decode.Entry (Option Std.Usize)) (f : F)
    (place : Place) (call : ∀ x, fn.call f x = ok (place x)) (p : Inputs) (v : Slice Std.U32)
    (valid : Valid place p.entries.val v.val.length) :
    ∃ w, map_exports fn v p.entries p.base f = ok (some (), w) ∧
      w.val = assign place p.base.val p.entries.val v.val := by
  obtain ⟨w, run, eq⟩ := exports fn f place call p.entries p.base 0 0#usize p.entries.val rfl v valid
    (by simpa using p.sizeFit) (by simpa using p.idsFit)
  exact ⟨w, by simpa [map_exports, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run, by simpa using eq⟩

private abbrev oldKey := symbol_indices.closure.Insts.CoreOpsFunctionFnTupleShared2EntryOptionUsize
private abbrev nameKey := symbol_indices.closure_1.Insts.CoreOpsFunctionFnTupleShared2EntryOptionUsize

theorem buildEq (p : Inputs) : build p = ok (spec p) := by
  have h := p.importsFit
  have fit := p.idsFit
  have max := p.sizeFit
  have total := p.space
  obtain ⟨v, start, vals⟩ := blank p.count
  obtain ⟨a, first, av⟩ := survivors p.stay 0 0#usize p.stay.val rfl v
    (by simpa [vals, emptyMap] using p.survivorsFit) (by simp) (by simp; omega)
  simp only [vals, show (0#usize).val = 0 from rfl] at av
  have alen : a.slice.val.length = p.count.val := by change a.val.length = _; simp [av, emptyMap]
  obtain ⟨b, old, bv⟩ := mapped oldKey () decode.Entry.old (by intro; rfl) p a.slice (by rw [alen]; exact p.oldFit)
  have blen : b.val.length = p.count.val := by rw [bv, length, alen]
  obtain ⟨c, extra, cv⟩ := imports p.stay.len p.base ⟨b⟩ (by simpa using h)
    (by change b.val.length + _ ≤ _; rw [blen]; change p.count.val + (p.base.val - p.stay.val.length) ≤ _; omega) (by omega)
  change c.val = b.val ++ (List.range' p.stay.val.length (p.base.val - p.stay.val.length)).map word at cv
  obtain ⟨n, init, nv⟩ := blank p.numbered
  have nlen : n.slice.val.length = p.numbered.val := by change n.val.length = _; simp [nv, emptyMap]
  obtain ⟨d, names, dv⟩ := mapped nameKey () decode.Entry.numbered (by intro; rfl) p n.slice
    (by rw [nlen]; exact p.namesFit)
  have cap : (c.val ++ d.val).length ≤ Std.Usize.max := by simpa [cv, dv, nlen, blen, Nat.add_assoc] using total
  have matchMap : c.val ++ d.val = expected p := by
    change a.slice.val = _ at av
    change n.slice.val = _ at nv
    simp [cv, dv, bv, av, nv, expected]
  unfold oldKey at old
  unfold nameKey at names
  simp only [build, symbol_indices, start, init, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, first, Vec.deref_mut,
    lift]
  have vd : (⟨d⟩ : Vec Std.U32).val = d.val := rfl
  rw [List.length_append] at cap
  simp (disch := simpa [old,names,extra,vd] using cap) [old, names, extra, core.option.Try.branch, Vec.extend_vec,
    Vec.deref, spec, vd, matchMap]

#print axioms buildEq
end Relr.Extracted.Changes.Indices
