import SortedExports
import ExportRows
import DynHashRefines
import DynIndex
import NameText
import SysvHash

/-! What layout does to the dynamic symbol table for `.gnu.hash`. `order` numbers the copy aliases, moves the exported symbols into the
order of their buckets, and keeps the other tables in step: names, hashes, versions and the row of each global. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open ExportOrder (nats)
open ExportRows
open bald_layout_dyn_gnu_order
open bald_layout_types (CopyAlias DynStringOffset DynamicSymbolHash DynsymMap)
open bald_input_types (GlobalId DynamicSymbolId)
namespace ExportTable
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

/-- So many aliases come before this row. -/
def before (l : List CopyAlias) (n : Nat) : Nat := l.countP (symbol ·.index < n)

/-- The offsets of all names in the old order: the globals and then the aliases. -/
def names (t : DynsymTables) : List DynStringOffset := t.name_offsets.val ++ t.aliases.val.map (·.«name»)

/-- The hashes that are there belong to these names. -/
def Right (t : DynsymTables) (sysv : Bool) (e : Nat → Nat) (hashes : List DynamicSymbolHash) : Prop :=
  ∀ (q : Nat) at_ h, (names t)[e q]? = some at_ → hashes[q]? = some h → HashOf t.dynstr sysv at_ h

/-- The tables `new` have in row `q+1` the symbol that was number `e q` of the globals and aliases of `old`. -/
structure Ordered (old new : DynsymTables) (sysv : Bool) (first : Nat) (e : Nat → Nat) : Prop where
  perm : ((List.range (old.dynsyms.val.length + old.aliases.val.length)).map e).Perm (List.range (old.dynsyms.val.length + old.aliases.val.length))
  low : ∀ q < first, e q = q
  symbols : new.dynsyms.val.length = old.dynsyms.val.length
  offsets : new.name_offsets.val.length = old.name_offsets.val.length
  versions : new.versym.val.length = old.versym.val.length
  copies : new.aliases.val.length = old.aliases.val.length
  /-- The aliases have ascending rows after the imports. -/
  rising : (new.aliases.val.map (symbol ·.index)).Pairwise (· < ·)
  within : ∀ a ∈ new.aliases.val, first < symbol a.index ∧ symbol a.index ≤ old.dynsyms.val.length + old.aliases.val.length
  /-- The rows without an alias have the globals in order. -/
  global : ∀ q < old.dynsyms.val.length + old.aliases.val.length, e q < old.dynsyms.val.length →
    (∀ a ∈ new.aliases.val, symbol a.index ≠ q+1) ∧
    new.dynsyms.val[q - before new.aliases.val (q+1)]? = old.dynsyms.val[e q]? ∧
    new.name_offsets.val[q - before new.aliases.val (q+1)]? = old.name_offsets.val[e q]?
  copy : ∀ q < old.dynsyms.val.length + old.aliases.val.length, old.dynsyms.val.length ≤ e q →
    ∃ a s, old.aliases.val[e q - old.dynsyms.val.length]? = some a ∧ symbol s = q+1 ∧ { a with index := s } ∈ new.aliases.val
  version : ∀ q < old.dynsyms.val.length + old.aliases.val.length, new.versym.val[q+1]? = old.versym.val[e q + 1]?
  hash : Right old sysv e new.hashes.val
  /-- The map finds the row of a global. -/
  row : ∀ q g, q < old.dynsyms.val.length + old.aliases.val.length → e q < old.dynsyms.val.length → old.dynsyms.val[e q]? = some g →
    ∃ s, rowAt new.map g = some s ∧ symbol s = q+1

/-- What `order` may assume. -/
structure Given (t : DynsymTables) (sysv : Bool) : Prop where
  first : 0 < symbol t.symoffset ∧ symbol t.symoffset ≤ t.dynsyms.val.length + 1
  offsets : t.name_offsets.val.length = t.dynsyms.val.length
  hashes : t.hashes.val = [] ∨ t.hashes.val.length = t.dynsyms.val.length + t.aliases.val.length ∧ Right t sysv id t.hashes.val
  versions : t.versym.val = [] ∨ t.versym.val.length = t.dynsyms.val.length + t.aliases.val.length + 1
  once : t.dynsyms.val.Nodup
  rows : ∀ i g, t.dynsyms.val[i]? = some g → ∃ s, rowAt t.map g = some s ∧ symbol s = i+1
  small : t.dynsyms.val.length + t.aliases.val.length + 1 < 2^32

/-- Without a sort only the aliases change. -/
theorem still {t : DynsymTables} {sysv : Bool} (given : Given t sysv) (aliases : Slice CopyAlias) (hashes : alloc.vec.Vec DynamicSymbolHash)
    (numbered_ : Numbered t.aliases.val (t.dynsyms.val.length+1) aliases.val) (right : Right t sysv id hashes.val) :
    Ordered t { t with aliases, hashes } sysv (symbol t.symoffset - 1) id := by
  obtain ⟨size,each_⟩ := numbered_
  have at_ : ∀ a ∈ aliases.val, ∃ j < t.aliases.val.length, symbol a.index = t.dynsyms.val.length + 1 + j ∧ aliases.val[j]? = some a := by
    intro a m
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨s,s_,is⟩ := each_ j _ (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at is
    exact ⟨j,by omega,by rw [is]; exact s_,List.getElem?_eq_getElem lt⟩
  have none_ : ∀ q < t.dynsyms.val.length, before aliases.val (q+1) = 0 := by
    intro q lt
    refine List.countP_eq_zero.mpr fun a m => ?_
    obtain ⟨j,_,is,_⟩ := at_ a m
    simp; omega
  have first := given.first
  refine ⟨by simp,fun _ _ => rfl,rfl,rfl,rfl,size,?_,fun a m => ?_,fun q lt g_ => ⟨fun a m => ?_,?_,?_⟩,fun q lt g_ => ?_,fun _ _ => rfl,right,fun q g lt _ is => given.rows q g is⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    obtain ⟨s,s_,is⟩ := each_ i _ (List.getElem?_eq_getElem (by omega))
    obtain ⟨s',s'_,is'⟩ := each_ j _ (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem hi,Option.some.injEq] at is
    rw [List.getElem?_eq_getElem hj,Option.some.injEq] at is'
    rw [is,is']
    show symbol s < symbol s'
    omega
  · obtain ⟨j,_,is,_⟩ := at_ a m; omega
  · obtain ⟨j,_,is,_⟩ := at_ a m
    simp only [id] at g_; omega
  · dsimp only; rw [none_ q g_]; rfl
  · dsimp only; rw [none_ q g_]; rfl
  · simp only [id] at g_ ⊢
    have := List.getElem?_eq_getElem (show q - t.dynsyms.val.length < t.aliases.val.length by omega)
    obtain ⟨s,s_,is⟩ := each_ _ _ this
    exact ⟨_,s,this,by omega,List.mem_of_getElem? is⟩

/-- The old number of the symbol in row `q+1`. -/
def came (first : Nat) (entries : List Std.U32) (q : Nat) : Nat := if q < first then q else first + (nats entries).getD (q - first) 0

theorem came_entry {first : Nat} {entries : List Std.U32} {q : Nat} (h : first ≤ q) (lt : q - first < entries.length) :
    ∃ p, entries[q-first]? = some p ∧ came first entries q = first + p.val := by
  refine ⟨_,List.getElem?_eq_getElem lt,?_⟩
  rw [came,ite_eq_right (by omega)]
  simp [nats,List.getD_eq_getElem?_getD,lt]

theorem came_perm {first n : Nat} {entries : List Std.U32} (perm : (nats entries).Perm (List.range n)) :
    ((List.range (first + n)).map (came first entries)).Perm (List.range (first + n)) := by
  have len : (nats entries).length = n := by simpa using perm.length_eq
  rw [List.range_add,List.map_append]
  refine List.Perm.append ?_ ?_
  · rw [show (List.range first).map (came first entries) = List.range first by
      conv_rhs => rw [← List.map_id (List.range first)]
      exact List.map_congr_left fun q m => by simp [came,List.mem_range.mp m]]
  · rw [List.map_map]
    have : (List.range n).map (came first entries ∘ (first + ·)) = (nats entries).map (first + ·) := by
      apply List.ext_getElem (by simp [len])
      intro i a b
      simp only [List.length_map] at b
      simp [came,List.getD_eq_getElem?_getD,b]
    rw [this]
    exact perm.map _

/-- The aliases among all positions. -/
theorem late_all {n m : Nat} {entries : List Std.U32} (perm : (nats entries).Perm (List.range (n + m))) :
    late n (entries.take entries.length) = m := by
  rw [List.take_length]
  have a : late n entries = (nats entries).countP (n ≤ ·) := by rw [nats,List.countP_map]; rfl
  rw [a,perm.countP_eq,List.range_add,List.countP_append,List.countP_eq_zero.mpr (fun x m => by have := List.mem_range.mp m; simp; omega),List.countP_map]
  rw [List.countP_eq_length.mpr (fun x _ => by simp only [Function.comp,decide_eq_true_eq]; omega)]; simp

theorem one_more : ∀ {l : List CopyAlias} {a : CopyAlias}, a ∈ l → before l (symbol a.index) < before l (symbol a.index + 1)
  | b :: l, a, m => by
    have mono : before l (symbol a.index) ≤ before l (symbol a.index + 1) :=
      List.countP_mono_left fun x _ h => decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))
    have cons (n : Nat) : before (b :: l) n = before l n + if symbol b.index < n then 1 else 0 := by simp [before,List.countP_cons]
    rw [cons,cons]
    rcases List.mem_cons.mp m with rfl | m
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]; omega
    · have := one_more m
      by_cases h : symbol b.index < symbol a.index
      · rw [ite_eq_left h,ite_eq_left (by omega)]; omega
      · rw [ite_eq_right h]; omega

/-- After the sort. -/
theorem moved {t : DynsymTables} {sysv : Bool} (given : Given t sysv) (hashes hashes' : alloc.vec.Vec DynamicSymbolHash) (numbered_ : Slice CopyAlias)
    (names_ : Numbered t.aliases.val (t.dynsyms.val.length+1) numbered_.val)
    (many : hashes.val.length = t.dynsyms.val.length + t.aliases.val.length) (right : Right t sysv id hashes.val)
    (entries kept : List Std.U32) (perm : (nats entries).Perm (List.range (t.dynsyms.val.length - (symbol t.symoffset - 1) + t.aliases.val.length)))
    (aliases : Slice CopyAlias) (dynsyms : alloc.vec.Vec GlobalId) (offsets : alloc.vec.Vec DynStringOffset) (versym : alloc.vec.Vec Std.U16) (map : DynsymMap)
    (dealt : Dealt numbered_.val entries (t.dynsyms.val.length - (symbol t.symoffset - 1)) (symbol t.symoffset - 1 + 1) entries.length kept aliases.val)
    (h1 : Permuted hashes.val (symbol t.symoffset - 1) entries hashes'.val)
    (h2 : t.versym.val = [] ∧ versym = t.versym ∨ t.versym.val ≠ [] ∧ Permuted t.versym.val (symbol t.symoffset - 1 + 1) entries versym.val)
    (h3 : Permuted t.dynsyms.val (symbol t.symoffset - 1) kept dynsyms.val)
    (h4 : Permuted t.name_offsets.val (symbol t.symoffset - 1) kept offsets.val)
    (h5 : Renumbered t.map (t.dynsyms.val.drop (symbol t.symoffset - 1)) (symbol t.symoffset - 1 + 1) entries entries.length map) :
    Ordered t { t with dynsyms, name_offsets := offsets, hashes := hashes', map, aliases, versym } sysv (symbol t.symoffset - 1)
      (came (symbol t.symoffset - 1) entries) := by
  have first_ := given.first
  have sameN := given.offsets
  generalize first_eq : symbol t.symoffset - 1 = first at *
  have fits : first ≤ t.dynsyms.val.length := by omega
  generalize G_ : t.dynsyms.val.length = G at *
  generalize A_ : t.aliases.val.length = A at *
  have lenE : entries.length = G - first + A := by simpa [nats] using perm.length_eq
  have small_ : ∀ p ∈ entries, p.val < G - first + A := fun p m => List.mem_range.mp (perm.mem_iff.mp (List.mem_map_of_mem m))
  have total := late_all perm
  have size : aliases.val.length = A := by rw [dealt.size,names_.1,A_]
  have lenK : kept.length = G - first := by rw [dealt.few,total,lenE]; omega
  have rising := dealt.rising
  have within := dealt.within
  have count := dealt.count
  rw [total,List.take_of_length_le (by omega)] at rising within count
  have cut : ∀ q, q < G + A → first ≤ q → before aliases.val (q+1) = late (G - first) (entries.take (q - first)) := by
    intro q lt le
    rw [← count (q - first) (by omega)]
    unfold before
    congr 1; funext a; congr 2; omega
  have cut0 : ∀ q < first, before aliases.val (q+1) = 0 := fun q lt => List.countP_eq_zero.mpr fun a m => by
    have := (within a m).1; simp; omega
  have tail_ : ∀ q, q < G + A → first ≤ q → came first entries q < G → ∃ p, entries[q-first]? = some p ∧ came first entries q = first + p.val ∧
      p.val < G - first ∧ kept[q - first - late (G - first) (entries.take (q - first))]? = some p := by
    intro q lt le g_
    obtain ⟨p,at_,is⟩ := came_entry (entries := entries) le (by omega)
    exact ⟨p,at_,is,by omega,dealt.global _ p (by omega) at_ (by omega)⟩
  -- A table of the globals.
  have table : ∀ {T : Type} (old new : List T), old.length = G → Permuted old first kept new → ∀ q < G + A, came first entries q < G →
      new[q - before aliases.val (q+1)]? = old[came first entries q]? := by
    intro T old new len h q lt g_
    rw [h.2]
    by_cases le : first ≤ q
    · obtain ⟨p,at_,is,small,here⟩ := tail_ q lt le g_
      have most := late_le (G - first) entries (q - first)
      have b := cut q lt le
      by_cases edge : q - before aliases.val (q+1) < first
      · omega
      · rw [ite_eq_right edge,show q - before aliases.val (q+1) - first = q - first - late (G - first) (entries.take (q - first)) by omega,here,is]
    · rw [cut0 q (by omega),Nat.sub_zero,ite_eq_left (by omega),came,ite_eq_left (by omega)]
  refine ⟨?_,fun q lt => by simp [came,lt],h3.1.trans G_ |>.trans G_.symm,h4.1,?_,size.trans A_.symm,rising,fun a m => ?_,fun q lt g_ => ⟨fun a m same => ?_,?_,?_⟩,
    fun q lt g_ => ?_,fun q lt => ?_,fun q at_ h name_ is => ?_,fun q g lt g_ is => ?_⟩
  · rw [G_,A_,show G + A = first + (G - first + A) by omega]
    exact came_perm perm
  · rcases h2 with ⟨_,rfl⟩ | ⟨_,h⟩
    · rfl
    · exact h.1
  · have := within a m; omega
  · rw [G_,A_] at lt
    rw [G_] at g_
    by_cases le : first ≤ q
    · obtain ⟨p,at_,_,small,_⟩ := tail_ q lt le g_
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      have more := late_next (G - first) entries (q - first) inside
      have is := (List.getElem?_eq_some_iff.mp at_).2
      rw [is,ite_eq_right (by omega),← count _ (by omega),← count _ (by omega)] at more
      have := one_more (l := aliases.val) m
      rw [same] at this
      unfold before at this
      rw [show first + 1 + (q - first + 1) = q + 1 + 1 by omega,show first + 1 + (q - first) = q + 1 by omega] at more
      omega
    · have := within a m; omega
  · rw [G_,A_] at lt; rw [G_] at g_
    exact table _ _ G_ h3 q lt g_
  · rw [G_,A_] at lt; rw [G_] at g_
    exact table _ _ sameN h4 q lt g_
  · rw [G_,A_] at lt; rw [G_] at g_ ⊢
    have le : first ≤ q := by
      by_contra no
      rw [came,ite_eq_left (by omega)] at g_; omega
    obtain ⟨p,at_,is⟩ := came_entry (entries := entries) le (by omega)
    obtain ⟨a,s,got,s_,here⟩ := dealt.copy (q - first) p (by omega) at_ (by omega)
    have room := small_ p (List.mem_of_getElem? at_)
    have was := List.getElem?_eq_getElem (show p.val - (G - first) < t.aliases.val.length by omega)
    obtain ⟨s0,_,is0⟩ := names_.2 _ _ was
    rw [is0,Option.some.injEq] at got
    refine ⟨_,s,(by rw [is,show first + p.val - G = p.val - (G - first) by omega]; exact was),by omega,?_⟩
    rw [← got] at here
    exact List.mem_of_getElem? here
  · rw [G_,A_] at lt
    rcases h2 with ⟨none_,rfl⟩ | ⟨_,h⟩
    · simp [none_]
    · show versym.val[q+1]? = _
      rw [h.2]
      by_cases le : first ≤ q
      · obtain ⟨p,at_,is⟩ := came_entry (entries := entries) le (by omega)
        rw [ite_eq_right (by omega),show q + 1 - (first + 1) = q - first by omega,at_,is]
        dsimp only; congr 1; omega
      · rw [ite_eq_left (by omega),came,ite_eq_left (by omega)]
  · refine right (came first entries q) at_ h name_ ?_
    have is : hashes'.val[q]? = some h := is
    have lt := (List.getElem?_eq_some_iff.mp is).1
    rw [h1.1,many] at lt
    rw [h1.2] at is
    by_cases le : first ≤ q
    · obtain ⟨p,at_,from_⟩ := came_entry (entries := entries) le (by omega)
      rw [ite_eq_right (by omega),at_] at is
      show hashes.val[came first entries q]? = _
      rw [from_]; exact is
    · rw [ite_eq_left (by omega)] at is
      show hashes.val[came first entries q]? = _
      rw [came,ite_eq_left (by omega)]; exact is
  · rw [G_,A_] at lt; rw [G_] at g_
    by_cases le : first ≤ q
    · obtain ⟨p,at_,from_,_,_⟩ := tail_ q lt le g_
      obtain ⟨s,found,s_⟩ := h5.1 (q - first) p g (by omega) at_ (by rw [List.getElem?_drop,← from_]; exact is)
      exact ⟨s,found,by omega⟩
    · rw [came,ite_eq_left (by omega)] at is
      obtain ⟨s,found,s_⟩ := given.rows q g is
      refine ⟨s,(h5.2 g fun m => ?_).trans found,s_⟩
      obtain ⟨i,at_⟩ := List.getElem?_of_mem m
      rw [List.getElem?_drop] at at_
      have := (given.once.getElem?_inj (List.getElem?_eq_some_iff.mp is).1).mp (is.trans at_.symm)
      omega

theorem same_names {old new : List CopyAlias} {row : Nat} (h : Numbered old row new) : new.map (·.«name») = old.map (·.«name») := by
  apply List.ext_getElem (by simp [h.1])
  intro i a b
  simp only [List.length_map] at a b
  obtain ⟨s,_,is⟩ := h.2 i _ (List.getElem?_eq_getElem b)
  rw [List.getElem?_eq_getElem a,Option.some.injEq] at is
  simp [is]

theorem empty_vec {T : Type} {v : alloc.vec.Vec T} {b : Bool} (ran : alloc.vec.Vec.is_empty v = ok b) : b = true ↔ v.val = [] := by
  unfold alloc.vec.Vec.is_empty at ran
  have := show _ = b by simpa using ran
  rw [← this]; simp

theorem empty_slice {T : Type} {v : Slice T} {b : Bool} (ran : core.slice.Slice.is_empty v = ok b) : b = true ↔ v.val = [] := by
  unfold core.slice.Slice.is_empty at ran
  have := show _ = b by simpa using ran
  rw [← this]; simp [Slice.length]

/-- `order` keeps the tables in step. -/
theorem ordered (par : bald_par.Par) (t : DynsymTables) (gnu sysv : Bool) (given : Given t sysv) :
    Gives (order par t gnu sysv) fun r => ∃ e, Ordered t r sysv (symbol t.symoffset - 1) e := by
  have small := given.small
  have first_ := given.first
  have cap : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
  have globals_ : (alloc.vec.Vec.len t.dynsyms).val = t.dynsyms.val.length := by simp
  obtain ⟨row,a1,b1,v1⟩ := Straight.plusSize (alloc.vec.Vec.len t.dynsyms) 1#usize (by simp; omega)
  have v1 : row.val = t.dynsyms.val.length + 1 := by rw [v1,globals_]; rfl
  obtain ⟨s,index_,s_⟩ : ∃ s, DynamicSymbolId.index t.symoffset = ok s ∧ s.val = symbol t.symoffset := by
    refine ⟨_,rfl,?_⟩
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UScalar.hBounds (ty := .U32) t.symoffset) (by scalar_tac))
  obtain ⟨first,a2,b2,v2⟩ := Straight.minusSize s 1#usize (by simp; omega)
  have v2 : first.val = symbol t.symoffset - 1 := by rw [v2,s_]; rfl
  obtain ⟨g,a3,b3,v3⟩ := Straight.minusSize (alloc.vec.Vec.len t.dynsyms) first (by omega)
  rw [globals_] at v3
  unfold order
  simp only [lift,a1,b1,index_,a2,b2,a3,b3,bind_ok,bind_tc_ok]
  refine Gives.step fun aliases ran => ?_
  have numbered_ := aliases_numbered t.aliases row (by omega) aliases ran
  rw [v1] at numbered_
  have plain := still given aliases t.hashes numbered_ (by
    rcases given.hashes with h | ⟨_,h⟩
    · intro q at_ x _ is; simp [h] at is
    · exact h)
  have lenA : (Slice.len aliases).val = t.aliases.val.length := by simp [numbered_.1]
  obtain ⟨hashed_,a4,b4,v4⟩ := Straight.plusSize g (Slice.len aliases) (by omega)
  simp only [a4,b4,bind_ok,bind_tc_ok]
  refine Gives.step fun shape _ => ?_
  split
  case isFalse => exact Gives.ret ⟨id,plain⟩
  split
  · exact Gives.ret ⟨id,plain⟩
  refine Gives.step fun b empty_ => ?_
  refine Gives.step fun hashes got => ?_
  obtain ⟨many,right⟩ : hashes.val.length = t.dynsyms.val.length + t.aliases.val.length ∧ Right t sysv id hashes.val := by
    split at got
    · have offsets_ : t.name_offsets.deref.val = t.name_offsets.val := Slice.from_val _ _
      obtain ⟨len,each_⟩ := hashed par t.dynstr t.name_offsets.deref aliases sysv hashes got
      rw [offsets_] at len each_
      rw [same_names numbered_] at each_
      exact ⟨by rw [len,given.offsets,numbered_.1],each_⟩
    · rename_i no
      obtain rfl := show t.hashes = hashes by simpa using got
      rcases given.hashes with h | h
      · exact absurd ((empty_vec empty_).mpr h) no
      · exact h
  obtain ⟨stop,a5,b5,v5⟩ := Straight.plusSize first hashed_ (by omega)
  simp only [a5,b5,bind_ok,bind_tc_ok]
  refine Gives.step fun part cut => ?_
  have part_ : part.val.length = hashed_.val := by
    unfold alloc.vec.Vec.index at cut
    simp only [core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index] at cut
    split at cut
    · rename_i fits
      have := show _ = part by simpa using cut
      have most : stop.val ≤ hashes.val.length := fits.2
      have cut_ : part.val = hashes.val.slice first.val stop.val := by rw [← this]; simp; rfl
      rw [cut_,List.slice,List.length_take,List.length_drop]; omega
    · simp at cut
  refine Gives.step fun buckets found => ?_
  obtain ⟨lenB,inB⟩ := bucketed par part shape.nbucket buckets found
  refine Gives.step fun b1 _ => ?_
  split
  · exact Gives.ret ⟨id,still given aliases hashes numbered_ right⟩
  refine Gives.step fun entries sorted_ => ?_
  have buckets_ : buckets.deref.val = buckets.val := Slice.from_val _ _
  have perm := (SortedExports.sorted par buckets.deref shape.nbucket (by rw [buckets_]; exact inB) (by rw [buckets_]; scalar_tac) entries sorted_).perm
  have entries_ : entries.deref.val = entries.val := Slice.from_val _ _
  have lenD := given.offsets
  have perm : (nats entries.val).Perm (List.range (t.dynsyms.val.length - (symbol t.symoffset - 1) + t.aliases.val.length)) := by
    rw [show t.dynsyms.val.length - (symbol t.symoffset - 1) + t.aliases.val.length = (nats buckets.deref.val).length by
      rw [buckets_]; simp only [nats,List.length_map]; omega]
    exact perm
  have lenE : entries.val.length = t.dynsyms.val.length - (symbol t.symoffset - 1) + t.aliases.val.length := by simpa [nats] using perm.length_eq
  have inE : ∀ p ∈ entries.val, p.val < t.dynsyms.val.length - (symbol t.symoffset - 1) + t.aliases.val.length :=
    fun p m => List.mem_range.mp (perm.mem_iff.mp (List.mem_map_of_mem m))
  refine Gives.step fun tail cut' => ?_
  obtain ⟨_,tail_⟩ := cut_from _ _ tail cut'
  obtain ⟨start,a6,b6,v6⟩ := Straight.plusSize first 1#usize (by simp; omega)
  have v6 : start.val = first.val + 1 := v6
  simp only [a6,b6,bind_ok,bind_tc_ok]
  refine Gives.step fun map ran5 => ?_
  have h5 := renumbered par t.map tail start entries.deref (by rw [tail_]; exact given.once.sublist (List.drop_sublist _ _))
    (by rw [entries_]; exact perm.nodup_iff.mpr List.nodup_range) (by rw [entries_]; omega) map ran5
  refine Gives.step fun hashes' ran1 => ?_
  have h1 := permuted _ par hashes first entries.deref (by rw [entries_]; omega) (by rw [entries_]; intro p m; have := inE p m; omega) hashes' ran1
  refine Gives.step fun b2 none2 => ?_
  refine Gives.step fun versym ran2 => ?_
  have h2 : t.versym.val = [] ∧ versym = t.versym ∨ t.versym.val ≠ [] ∧ Permuted t.versym.val start.val entries.val versym.val := by
    split at ran2
    · rename_i yes
      exact .inl ⟨(empty_vec none2).mp yes,by simpa using ran2.symm⟩
    · rename_i no
      have full : t.versym.val ≠ [] := fun h => no ((empty_vec none2).mpr h)
      have lenV := given.versions.resolve_left full
      have := permuted _ par t.versym start entries.deref (by rw [entries_]; omega) (by rw [entries_]; intro p m; have := inE p m; omega) versym ran2
      rw [entries_] at this
      exact .inr ⟨full,this⟩
  refine Gives.step fun b3 none3 => ?_
  refine Gives.step fun ⟨aliases',kept⟩ ran3 => ?_
  have dealt : Dealt aliases.val entries.val g.val start.val entries.val.length kept.val aliases'.val := by
    split at ran3
    · rename_i yes
      have none_ := (empty_slice none3).mp yes
      obtain ⟨rfl,rfl⟩ : aliases = aliases' ∧ entries = kept := by simpa using ran3
      have zero : t.aliases.val.length = 0 := by rw [← numbered_.1,none_]; rfl
      have early : ∀ k, late g.val (entries.val.take k) = 0 := fun k => List.countP_eq_zero.mpr fun p m => by
        have := inE p (List.mem_of_mem_take m); simp; omega
      refine ⟨rfl,by rw [early]; rfl,fun j p _ at_ _ => by rw [early]; exact at_,fun j p _ at_ le => ?_,fun p m => ?_,by simp [none_],by simp [none_],fun j _ => by simp [none_,early]⟩
      · have := inE p (List.mem_of_getElem? at_); omega
      · have := inE p m; omega
    · obtain ⟨⟨kept',moved_⟩,made,eq⟩ := PartialLoop.bound (m := move_aliases aliases entries.deref g start) ran3
      obtain ⟨rfl,rfl⟩ : moved_ = aliases' ∧ kept' = kept := by simpa using eq
      have := aliases_moved aliases entries.deref g start (by rw [entries_]; omega) _ made
      rwa [entries_] at this
  have kept_ : kept.deref.val = kept.val := Slice.from_val _ _
  have room : first.val + kept.val.length ≤ t.dynsyms.val.length := by
    have := late_all perm
    rw [dealt.few,show g.val = t.dynsyms.val.length - (symbol t.symoffset - 1) by omega,this]; omega
  have inK : ∀ p ∈ kept.val, first.val + p.val < t.dynsyms.val.length := fun p m => by have := dealt.low p m; omega
  simp only [uncurry]
  refine Gives.step fun dynsyms ran6 => ?_
  have h3 := permuted _ par t.dynsyms first kept.deref (by rw [kept_]; exact room) (by rw [kept_]; exact inK) dynsyms ran6
  refine Gives.step fun offsets ran7 => ?_
  have h4 := permuted _ par t.name_offsets first kept.deref (by rw [kept_,lenD]; exact room) (by rw [kept_,lenD]; exact inK) offsets ran7
  rw [entries_] at h1 h5
  rw [kept_] at h3 h4
  rw [v3] at dealt
  rw [tail_] at h5
  rw [v6] at h2 h5 dealt
  rw [v2] at h1 h2 h3 h4 h5 dealt
  exact Gives.ret ⟨_,moved given hashes hashes' aliases numbered_ many right entries.val kept.val perm aliases' dynsyms offsets versym map dealt h1 h2 h3 h4 h5⟩

private theorem gnu_same (s : Slice Std.U8) : bald_layout_dyn_gnu_order.bald_elf_hash.gnu_hash_cstr s = _root_.bald_elf_hash.gnu_hash_cstr s := rfl
private theorem sysv_same (s : Slice Std.U8) : bald_layout_dyn_gnu_order.bald_elf_hash.elf_hash_cstr s = _root_.bald_elf_hash.elf_hash_cstr s := rfl

/-- The hashes in these tables are those of ELF, for the text of the name. -/
theorem hash_of {strings : Slice Std.U8} {sysv : Bool} {at_ : DynStringOffset} {h : DynamicSymbolHash} (is : HashOf strings sysv at_ h) {text : List Nat}
    (named : NameText.Named strings.val (UScalar.val (ty := .U32) at_) text) :
    h.gnu.val = Relr.Dynamic.HashIndex.gnuHash text ∧ (sysv = true → h.elf.val = Relr.Dynamic.HashIndex.sysvHash text) := by
  obtain ⟨s,s_,ran⟩ := is
  unfold name_hash at ran
  obtain ⟨elf,ran1,ran⟩ := PartialLoop.bound ran
  obtain ⟨gnu,ran2,ran⟩ := PartialLoop.bound ran
  obtain rfl : (⟨elf,gnu⟩ : DynamicSymbolHash) = h := by simpa using ran
  constructor
  · obtain ⟨more,split_,clean,back⟩ := named.bits
    obtain ⟨g,run,is⟩ := Straight.result (Relr.Dynamic.Index.Extracted.string s)
    rw [gnu_same,run] at ran2
    obtain rfl : g = gnu := by simpa using ran2
    rw [is,s_]
    show Relr.Dynamic.Index.Mir.cstr ((strings.val.drop _).map UScalar.bv) = _
    rw [split_]
    exact (Relr.Dynamic.Index.string_hash _ _ clean).trans (congrArg _ back)
  · rintro rfl
    obtain ⟨g,run,is⟩ := SysvHash.cstr s
    have ran1 : bald_layout_dyn_gnu_order.bald_elf_hash.elf_hash_cstr s = ok elf := ran1
    rw [sysv_same,run] at ran1
    obtain rfl : g = elf := by simpa using ran1
    rw [is,s_,named.until]

/-- An import, two exports and an alias. The catalog runs `order` on more symbols (`MovedGlobals`). -/
def small : DynsymTables where
  dynstr := .from [0#u8] (by simp; scalar_tac)
  dynsyms := .from [10#u32,11#u32,12#u32] (by simp; scalar_tac)
  name_offsets := .from [20#u32,21#u32,22#u32] (by simp; scalar_tac)
  hashes := .from [] (by simp)
  map := .Sparse ⟨[(10#u32,1#u32),(11#u32,2#u32),(12#u32,3#u32)]⟩
  aliases := .from [⟨30#u32,0#u32,0#u32,0#u8,false,false,0#u64⟩] (by simp; scalar_tac)
  versym := .from [] (by simp)
  symoffset := 2#u32

/-- The assumptions of `ordered` can hold together. -/
theorem given_small : Given small false where
  first := by simp [small,symbol]
  offsets := rfl
  hashes := .inl rfl
  versions := .inl rfl
  once := by simp [small]
  rows := by
    intro i g at_i
    match i, at_i with
    | 0, h => obtain rfl : 10#u32 = g := by simpa [small] using h
              exact ⟨1#u32,by rfl,rfl⟩
    | 1, h => obtain rfl : 11#u32 = g := by simpa [small] using h
              exact ⟨2#u32,by rfl,rfl⟩
    | 2, h => obtain rfl : 12#u32 = g := by simpa [small] using h
              exact ⟨3#u32,by rfl,rfl⟩
  small := by simp [small]

#print axioms ordered
#print axioms hash_of
#print axioms given_small
end ExportTable
