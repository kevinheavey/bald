import LayoutImportFlags
import Straight
import LoopRounds
import FirstUses
/-! How the files of a link use each import, and the order in which the imports get their slots. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_import_flags FirstUses
namespace ImportLists
open bald_input_types (GlobalId)
open bald_layout_types (ImportKind)

/-- The bit of a kind. -/
def code : ImportKind → Std.U16
  | .WeakCodeZero => 256#u16
  | .Direct => 1#u16
  | .Got => 2#u16
  | .Tls => 4#u16
  | .PltCall => 8#u16
  | .AbsRef => 16#u16
  | .Size => 32#u16
  | .TextWord => 64#u16
  | .NotextDirect => 128#u16
  | .PltAddress => 512#u16

theorem bit_exact (k : ImportKind) : bit k = ok (code k) := by
  cases k <;> simp [bit,code,bald_layout_dyn_select.RefFlags.WEAK_CODE_ZERO,bald_layout_dyn_select.RefFlags.DIRECT,
    bald_layout_dyn_select.RefFlags.GOT,bald_layout_dyn_select.RefFlags.TLS,bald_layout_dyn_select.RefFlags.PLT_CALL,
    bald_layout_dyn_select.RefFlags.ABS_REF,bald_layout_dyn_select.RefFlags.SIZE,bald_layout_dyn_select.RefFlags.TEXT_WORD,
    bald_layout_dyn_select.RefFlags.NOTEXT_DIRECT,bald_layout_dyn_select.RefFlags.PLT_ADDRESS]

/-- The bits of all uses of an import. -/
def mask : List (GlobalId × ImportKind) → GlobalId → Std.U16
  | [], _ => 0#u16
  | (h,k)::l, g => if g = h then mask l g ||| code k else mask l g

/-- A bit is set if and only if some file uses the import so. -/
theorem mask_bit (l : List (GlobalId × ImportKind)) (g : GlobalId) (k : ImportKind) : (mask l g).bv &&& (code k).bv ≠ 0 ↔ (g,k) ∈ l := by
  have split_ (a b c : BitVec 16) : (a ||| b) &&& c ≠ 0 ↔ a &&& c ≠ 0 ∨ b &&& c ≠ 0 := by
    rw [show (a ||| b) &&& c = (a &&& c) ||| (b &&& c) by ext; simp [Bool.and_or_distrib_right],← not_and_or]
    exact not_congr BitVec.or_eq_zero_iff
  have one (j : ImportKind) : (code j).bv &&& (code k).bv ≠ 0 ↔ k = j := by cases j <;> cases k <;> simp [code]
  induction l with
  | nil => simp [mask]
  | cons p l ih =>
    obtain ⟨h,j⟩ := p
    unfold mask
    by_cases e : g = h
    · subst e
      rw [ite_eq_left rfl]
      exact (split_ _ _ _).trans ((or_congr ih (one j)).trans (by simp [or_comm]))
    · rw [ite_eq_right e]
      exact ih.trans (by simp [e])

theorem mask_zero {l : List (GlobalId × ImportKind)} {g : GlobalId} : mask l g = 0#u16 ↔ g ∉ l.map (·.1) := by
  constructor
  · intro z m
    obtain ⟨⟨h,k⟩,here,rfl⟩ := List.mem_map.1 m
    exact (mask_bit l h k).2 here (by rw [z]; simp)
  · intro h
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at h
      unfold mask
      rw [ite_eq_right h.1,ih h.2]

theorem mask_push (l : List (GlobalId × ImportKind)) (h g : GlobalId) (k : ImportKind) :
    mask (l++[(h,k)]) g = if g = h then mask l g ||| code k else mask l g := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append,mask,ih]
    have swap (a b c : Std.U16) : a ||| b ||| c = a ||| c ||| b := by
      apply UScalar.eq_of_val_eq
      show ((a.bv ||| b.bv) ||| c.bv).toNat = ((a.bv ||| c.bv) ||| b.bv).toNat
      congr 1
      ext
      simp [Bool.or_right_comm]
    split <;> split <;> simp_all

/-- What the tables hold after these uses. -/
structure Filed (flags : std.collections.hash.map.HashMap GlobalId Std.U16) (order : alloc.vec.Vec GlobalId) (l : List (GlobalId × ImportKind)) : Prop where
  order : order.val = firsts (l.map (·.1))
  finds : ∀ g, (flags.entries.find? fun e => decide (g = e.1)).map (·.2) = if g ∈ l.map (·.1) then some (mask l g) else none

private theorem same (a b : GlobalId) : GlobalId.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  simp [bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]

private theorem round {flags order l} (h : Filed flags order l) {g : GlobalId} {k : ImportKind} (few : (firsts ((l++[(g,k)]).map (·.1))).length ≤ Std.Usize.max)
    {it after : core.slice.iter.Iter (GlobalId × ImportKind)} (next : core.slice.iter.IteratorSliceIter.next it = ok (some (g,k),after)) :
    ∃ flags' order', sparse_imports_loop0_loop0.body it flags order = ok (.cont (after,flags',order')) ∧ Filed flags' order' (l++[(g,k)]) := by
  obtain ⟨e,put,entry,insert,finds⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec GlobalId.Insts.CoreCmpEq flags g 0#u16 (same g)
  rw [show (flags.entries.find? fun e => decide (g = e.1)).map Prod.snd = _ from h.finds g] at insert
  have value : (if g ∈ l.map (·.1) then some (mask l g) else none).getD 0#u16 = mask l g := by
    split
    · rfl
    · exact (mask_zero.2 (by assumption)).symm
  rw [value] at insert
  have table : ∀ j, ((put (mask l g ||| code k)).entries.find? fun e => decide (j = e.1)).map (·.2) =
      if j ∈ (l++[(g,k)]).map (·.1) then some (mask (l++[(g,k)]) j) else none := by
    intro j
    rw [show ((put (mask l g ||| code k)).entries.find? fun e => decide (j = e.1)).map (·.2) = _ from finds _ j,mask_push]
    by_cases e : j = g
    · subst e; simp
    · simp only [e,ite_false,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,or_false]
      exact h.finds j
  have grown : (l++[(g,k)]).map (·.1) = l.map (·.1) ++ [g] := by simp
  unfold sparse_imports_loop0_loop0.body
  by_cases old : g ∈ l.map (·.1)
  · refine ⟨_,order,?_,?_,table⟩
    · simp only [next,bind_ok,entry,insert,uncurry,mask_zero,not_not.2 old,ite_false,bit_exact,bald_layout_dyn_select.RefFlags.set,lift]
      rfl
    · rw [grown,firsts_push,ite_eq_left old,h.order]
  · rw [grown,firsts_push,ite_eq_right old,← h.order,List.length_append,List.length_singleton] at few
    obtain ⟨order',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec order g (by omega))
    refine ⟨_,order',?_,?_,table⟩
    · simp only [next,bind_ok,entry,insert,uncurry,mask_zero,old,not_false_eq_true,ite_true,push,bit_exact,bald_layout_dyn_select.RefFlags.set,lift]
      rfl
    · rw [grown,firsts_push,ite_eq_right old,is,h.order]

private theorem file (s : Slice (GlobalId × ImportKind)) : ∀ (todo : List (GlobalId × ImportKind)) (i : Nat) (l) (flags) (order), s.val.drop i = todo →
    Filed flags order l → (firsts ((l++todo).map (·.1))).length ≤ Std.Usize.max →
    ∃ flags' order', sparse_imports_loop0_loop0 ⟨s,i⟩ flags order = ok (flags',order') ∧ Filed flags' order' (l++todo)
  | [], i, l, flags, order, rest, h, _ => by
    refine ⟨flags,order,?_,by simpa using h⟩
    unfold sparse_imports_loop0_loop0
    refine LoopRounds.last ?_
    simp [sparse_imports_loop0_loop0.body,LoopRounds.noItem s i rest]
  | (g,k)::todo, i, l, flags, order, rest, h, few => by
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i (g,k) todo rest
    have split_ : l++(g,k)::todo = l++[(g,k)]++todo := by simp
    rw [split_] at few ⊢
    have less : (firsts ((l++[(g,k)]).map (·.1))).length ≤ Std.Usize.max := by
      rw [List.map_append,firsts_append,List.length_append] at few; omega
    obtain ⟨flags',order',run,h'⟩ := round h less next
    obtain ⟨a,b,run',h''⟩ := file s todo (i+1) _ flags' order' rest' h' few
    refine ⟨a,b,?_,h''⟩
    unfold sparse_imports_loop0_loop0 at run' ⊢
    rw [LoopRounds.more (y := (⟨s,i+1⟩,flags',order')) (by exact run)]
    exact run'

/-- The uses in all files. -/
def uses (files : List bald_reloc_scan.ScanResult) : List (GlobalId × ImportKind) := files.flatMap (·.imports.val)

private theorem files (s : Slice bald_reloc_scan.ScanResult) : ∀ (todo : List bald_reloc_scan.ScanResult) (i : Nat) (l) (flags) (order), s.val.drop i = todo →
    Filed flags order l → (firsts ((l++uses todo).map (·.1))).length ≤ Std.Usize.max →
    ∃ flags' order', sparse_imports_loop0 ⟨s,i⟩ flags order = ok (flags',order') ∧ Filed flags' order' (l++uses todo)
  | [], i, l, flags, order, rest, h, _ => by
    refine ⟨flags,order,?_,by simpa [uses] using h⟩
    unfold sparse_imports_loop0
    refine LoopRounds.last ?_
    simp [sparse_imports_loop0.body,LoopRounds.noItem s i rest]
  | f::todo, i, l, flags, order, rest, h, few => by
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i f todo rest
    have split_ : l++uses (f::todo) = l++f.imports.val++uses todo := by simp [uses]
    rw [split_] at few ⊢
    have less : (firsts ((l++f.imports.val).map (·.1))).length ≤ Std.Usize.max := by
      rw [List.map_append,firsts_append,List.length_append] at few; omega
    obtain ⟨flags',order',run,h'⟩ := file (alloc.vec.Vec.deref f.imports) f.imports.val 0 l flags order (by simp [alloc.vec.Vec.deref]) h less
    obtain ⟨a,b,run',h''⟩ := files s todo (i+1) _ flags' order' rest' h' few
    refine ⟨a,b,?_,h''⟩
    unfold sparse_imports_loop0 at run' ⊢
    rw [LoopRounds.more (y := (⟨s,i+1⟩,flags',order')) (by
      simp only [sparse_imports_loop0.body,next,bind_ok,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,run,uncurry])]
    exact run'

/-- The imports come in the order of their first use, and each has the bits of all its uses. -/
theorem listed (s : Slice bald_reloc_scan.ScanResult) (few : (firsts ((uses s.val).map (·.1))).length ≤ Std.Usize.max) :
    ∃ flags order, sparse_imports s = ok (.Sparse flags,order) ∧ Filed flags order (uses s.val) := by
  obtain ⟨flags,order,run,h⟩ := files s s.val 0 [] ⟨[]⟩ (alloc.vec.Vec.new _) (by simp) ⟨by simp [firsts,fresh],by simp⟩ (by simpa using few)
  refine ⟨flags,order,?_,by simpa using h⟩
  simp [sparse_imports,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run]

/-- The bit of a kind is set if and only if some file uses the import so. -/
theorem used {flags order l} (h : Filed flags order l) (g : GlobalId) (k : ImportKind) :
    (∃ m, (flags.entries.find? fun e => decide (g = e.1)).map (·.2) = some m ∧ m.bv &&& (code k).bv ≠ 0) ↔ (g,k) ∈ l := by
  rw [h.finds]
  constructor
  · rintro ⟨m,is,on⟩
    split at is <;> cases is
    exact (mask_bit l g k).1 on
  · intro mem
    exact ⟨mask l g,ite_eq_left (List.mem_map_of_mem (f := (·.1)) mem),(mask_bit l g k).2 mem⟩

#print axioms listed
#print axioms used
end ImportLists
