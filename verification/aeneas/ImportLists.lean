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

/-- Writing the value of the entry that a key has. -/
private theorem find_set {V : Type} (q : GlobalId) (w : V) (k : GlobalId) : ∀ (entries : List (GlobalId × V)) (n : Nat), entries.findIdx? (fun e => decide (q = e.1)) = some n →
    ((entries.set n (q,w)).find? fun e => decide (k = e.1)).map (·.2) = if k = q then some w else (entries.find? fun e => decide (k = e.1)).map (·.2) := by
  intro entries
  induction entries with
  | nil => simp
  | cons e entries ih =>
    intro n at_
    by_cases here : q = e.1
    · obtain rfl : n = 0 := by simpa [List.findIdx?_cons,here] using at_.symm
      by_cases x : k = q <;> simp [x,← here]
    · obtain ⟨m,rest,rfl⟩ : ∃ m, entries.findIdx? (fun e => decide (q = e.1)) = some m ∧ m+1 = n := by simpa [List.findIdx?_cons,here] using at_
      have := ih m rest
      by_cases x : k = e.1
      · have : k ≠ q := by rintro rfl; exact here x
        simp [x,Ne.symm here]
      · simpa [List.find?_cons,x] using this

private theorem round {flags order l} (h : Filed flags order l) {g : GlobalId} {k : ImportKind} (few : (firsts ((l++[(g,k)]).map (·.1))).length ≤ Std.Usize.max)
    {it after : core.slice.iter.Iter (GlobalId × ImportKind)} (next : core.slice.iter.IteratorSliceIter.next it = ok (some (g,k),after)) :
    ∃ flags' order', sparse_imports_loop0_loop0.body it flags order = ok (.cont (after,flags',order')) ∧ Filed flags' order' (l++[(g,k)]) := by
  have table (flags' : std.collections.hash.map.HashMap GlobalId Std.U16)
      (now : ∀ j, (flags'.entries.find? fun e => decide (j = e.1)).map (·.2) = if j = g then some (mask l g ||| code k) else (flags.entries.find? fun e => decide (j = e.1)).map (·.2)) (j) :
      (flags'.entries.find? fun e => decide (j = e.1)).map (·.2) = if j ∈ (l++[(g,k)]).map (·.1) then some (mask (l++[(g,k)]) j) else none := by
    rw [now,mask_push]
    by_cases e : j = g
    · subst e; simp
    · simp only [e,ite_false,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,or_false]
      exact h.finds j
  have grown : (l++[(g,k)]).map (·.1) = l.map (·.1) ++ [g] := by simp
  have there := h.finds g
  unfold sparse_imports_loop0_loop0.body
  simp only [next,bind_ok,uncurry,std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec GlobalId.Insts.CoreCmpEq g _ (same g)]
  cases at_ : flags.entries.findIdx? (fun e => decide (g = e.1)) with
  | some n =>
    obtain ⟨lt,here,before⟩ := List.findIdx?_eq_some_iff_getElem.1 at_
    have key : flags.entries[n].1 = g := by simpa using (of_decide_eq_true here).symm
    have first : flags.entries.find? (fun e => decide (g = e.1)) = some flags.entries[n] :=
      List.find?_eq_some_iff_getElem.2 ⟨here,n,lt,rfl,fun j small => by simpa using before j small⟩
    have old : g ∈ l.map (·.1) := by
      by_contra x
      rw [first,ite_eq_right x] at there; cases there
    have value : flags.entries[n].2 = mask l g := by
      rw [first,ite_eq_left old] at there; exact Option.some.inj there
    have entry : flags.entries[n]? = some (g,mask l g) := by rw [List.getElem?_eq_getElem lt,← value]; exact congrArg some (Prod.ext key rfl)
    refine ⟨⟨flags.entries.set n (g,mask l g ||| code k)⟩,order,?_,by rw [grown,firsts_push,ite_eq_left old,h.order],table _ fun j => ?_⟩
    · simp only [std.collections.hash.map.OccupiedEntry.into_mut,entry,uncurry,bind_ok,bit_exact,bald_layout_dyn_select.RefFlags.set,lift,bind_tc_ok]
      rfl
    · exact find_set g _ j flags.entries n at_
  | none =>
    have new : flags.entries.find? (fun e => decide (g = e.1)) = none := by simpa using at_
    have old : g ∉ l.map (·.1) := by
      intro x
      rw [new,ite_eq_left x] at there; cases there
    rw [grown,firsts_push,ite_eq_right old,← h.order,List.length_append,List.length_singleton] at few
    obtain ⟨order',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec order g (by omega))
    refine ⟨⟨(g,code k) :: flags.entries⟩,order',?_,by rw [grown,firsts_push,ite_eq_right old,is,h.order],table _ fun j => ?_⟩
    · simp only [push,bind_ok,bit_exact,std.collections.hash.map.VacantEntry.insert,bind_tc_ok,uncurry]
      rfl
    · have zero : mask l g ||| code k = code k := by rw [mask_zero.2 old]; cases k <;> rfl
      by_cases e : j = g <;> simp [e,zero]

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

/-- An example: one file loads import 5 from the GOT and reads import 3, and a second file calls 5. The list has 5 before 3, and 5 has exactly these two uses. -/
theorem two_files (a b : bald_reloc_scan.ScanResult) : ∃ flags order, sparse_imports (.from [
      {a with imports := .from [(5#u32,.Got),(3#u32,.Direct)] (by simp; scalar_tac)},{b with imports := .from [(5#u32,.PltCall)] (by simp; scalar_tac)}] (by simp; scalar_tac)) =
      ok (.Sparse flags,order) ∧ order.val = [5#u32,3#u32] ∧
    ∀ k, (∃ m, (flags.entries.find? fun e => decide ((5#u32 : GlobalId) = e.1)).map (·.2) = some m ∧ m.bv &&& (code k).bv ≠ 0) ↔ k = .Got ∨ k = .PltCall := by
  have all : uses (Slice.val (.from [
      {a with imports := .from [(5#u32,.Got),(3#u32,.Direct)] (by simp; scalar_tac)},{b with imports := .from [(5#u32,.PltCall)] (by simp; scalar_tac)}] (by simp; scalar_tac))) =
      [((5#u32 : GlobalId),ImportKind.Got),((3#u32 : GlobalId),ImportKind.Direct),((5#u32 : GlobalId),ImportKind.PltCall)] := by
    simp [uses,Slice.from_val]
  have once : firsts ([((5#u32 : GlobalId),ImportKind.Got),((3#u32 : GlobalId),ImportKind.Direct),((5#u32 : GlobalId),ImportKind.PltCall)].map (·.1)) =
      [(5#u32 : GlobalId),(3#u32 : GlobalId)] := by decide +kernel
  obtain ⟨flags,order,run,h⟩ := listed _ (by rw [all,once]; simp; scalar_tac)
  rw [all] at h
  refine ⟨flags,order,run,h.order.trans once,fun k => ?_⟩
  rw [used h]
  simp

#print axioms two_files
#print axioms listed
#print axioms used
end ImportLists
