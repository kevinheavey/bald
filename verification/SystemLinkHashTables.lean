import DynGnuTable
import DynSysvTable
import SystemLinkSymbolRows

/-! The condition "hash tables" of `TablesClaim`: if each table holds the hashes of the names in the symbols' rows, and those that a loader looks for are
in it, then the claim's reader accepts the tables. -/
open Relr Relr.Mapping Relr.Dynamic
open Relr.Dynamic.HashIndex
open SystemLink.Stages
namespace SystemLink.HashTables

variable {t : LoadedTables} {count : Nat}

/-- A loader can use the address of this symbol. -/
def Looked (t : LoadedTables) (i : Nat) : Prop := ∃ s, t.symbol i = some s ∧ (s.defined = true ∨ s.value ≠ 0)

/-- The GNU table at `p`, for the symbols from `first` on. -/
structure Gnu (t : LoadedTables) (count p : Nat) : Prop where
  ex : ∃ (table : Table) (buckets first : Nat) (hashes : List Nat), readGnu t.bytes t.view.segments p count = .ok table ∧ GnuTable.Holds table buckets first hashes ∧
    first+hashes.length = count ∧ (∀ n g, hashes[n]? = some g → ∃ s, t.symbol (first+n) = some s ∧ Relr.Dynamic.HashIndex.gnuHash s.name = g) ∧ ∀ i, i < count → Looked t i → first ≤ i

/-- The SysV table at `p`, for all symbols but the empty one. -/
structure Sysv (t : LoadedTables) (count p : Nat) : Prop where
  ex : ∃ (table : Table) (buckets : Nat) (hashes : List Nat), readSysv t.bytes t.view.segments p = .ok table ∧ SysvTable.Holds table buckets hashes ∧
    table.limit = count ∧ hashes.length+1 = count ∧ (∀ n g, hashes[n]? = some g → ∃ s, t.symbol (n+1) = some s ∧ Relr.Dynamic.HashIndex.sysvHash s.name = g) ∧ ¬Looked t 0

theorem name_at {i : Nat} {s : View.Symbol} (lt : i < count) (is : t.symbol i = some s) :
    (((List.range count).map t.symbol).map fun s => (s.map View.Symbol.name).getD [])[i]? = some s.name := by
  simp [lt,is]

theorem looked_at {i : Nat} (mem : i ∈ ((List.range count).map t.symbol).zipIdx.filterMap fun (s,i) => if s.any fun y => y.defined || y.value != 0 then some i else none) :
    i < count ∧ Looked t i := by
  obtain ⟨⟨s,j⟩,inside,is⟩ := List.mem_filterMap.1 mem
  dsimp only at is
  split at is
  · rename_i yes
    obtain rfl := Option.some.inj is
    have at_ := List.mem_zipIdx_iff_getElem?.1 inside
    dsimp only at at_
    rw [List.getElem?_map] at at_
    obtain ⟨k,k_,is⟩ := Option.map_eq_some_iff.1 at_
    obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.1 k_
    rw [List.length_range] at lt
    rw [List.getElem_range] at same
    subst same
    cases s with
    | none => simp at yes
    | some y => exact ⟨lt,y,is,by simpa using yes⟩
  · cases is

/-- The reader accepts what `tags` lead to. -/
theorem finds_right (some_ : 0 < count) (fits : 24*count ≤ t.bytes.size) (gnu : ∀ p, t.tag 0x6ffffef5 = some p → Gnu t count p) (sysv : ∀ p, t.tag 4 = some p → Sysv t count p)
    (one : (t.tag 0x6ffffef5).isSome = true ∨ (t.tag 4).isSome = true) : t.finds count = true := by
  let names : List NameBytes := ((List.range count).map t.symbol).map fun s => (s.map View.Symbol.name).getD []
  let defined := ((List.range count).map t.symbol).zipIdx.filterMap fun (s,i) => if s.any fun y => y.defined || y.value != 0 then some i else none
  have first (p : Nat) (h : t.tag 4 = some p) : ∃ table, readSysv t.bytes t.view.segments p = .ok table ∧ table.limit = count ∧ table.valid names defined = true := by
    obtain ⟨table,buckets,hashes,read,holds,limit,long,named,no⟩ := (sysv p h).ex
    refine ⟨table,read,limit,SysvTable.valid holds names defined (fun n g is => ?_) fun i mem => ?_⟩
    · obtain ⟨s,at_,hash⟩ := named n g is
      exact ⟨_,name_at (by have := (List.getElem?_eq_some_iff.1 is).1; omega) at_,hash⟩
    · obtain ⟨lt,looked⟩ := looked_at mem
      exact ⟨Nat.pos_of_ne_zero (by rintro rfl; exact no looked),by omega⟩
  have second (p : Nat) (h : t.tag 0x6ffffef5 = some p) : ∃ table, readGnu t.bytes t.view.segments p count = .ok table ∧ table.valid names defined = true := by
    obtain ⟨table,buckets,start,hashes,read,holds,long,named,all_⟩ := (gnu p h).ex
    refine ⟨table,read,GnuTable.valid holds names defined (fun n g is => ?_) fun i mem => ?_⟩
    · obtain ⟨s,at_,hash⟩ := named n g is
      exact ⟨_,name_at (by have := (List.getElem?_eq_some_iff.1 is).1; omega) at_,hash⟩
    · obtain ⟨lt,looked⟩ := looked_at mem
      exact ⟨all_ i lt looked,by omega⟩
  suffices ∃ tables, decodeCounted t.bytes t.view.segments t.view.tags count = .ok tables ∧ tables.isEmpty = false ∧ ∀ table ∈ tables, table.valid names defined = true by
    obtain ⟨tables,run,some_,all_⟩ := this
    unfold LoadedTables.finds
    dsimp only
    rw [run]
    dsimp only
    rw [some_,Bool.not_false,Bool.true_and,List.all_eq_true]
    exact all_
  unfold decodeCounted
  unfold LoadedTables.tag at first second one
  have size : (decide (0 < count) && decide (24*count ≤ t.bytes.size)) = true := by simp [some_,fits]
  cases a : t.view.tags.lookup 4 with
  | none =>
    cases b : t.view.tags.lookup 0x6ffffef5 with
    | none => rw [a,b] at one; simp at one
    | some p =>
      obtain ⟨table,read,valid⟩ := second p b
      exact ⟨[table],by simp only [Relr.Elf.need,read,gt_iff_lt,size,ite_true]; rfl,rfl,by simpa using valid⟩
  | some p =>
    obtain ⟨table,read,limit,valid⟩ := first p a
    cases b : t.view.tags.lookup 0x6ffffef5 with
    | none => exact ⟨[table],by
        simp only [Relr.Elf.need,read,gt_iff_lt,size,ite_true]
        show ((if (table.limit == count) = true then Except.ok () else Except.error "SysV hash disagrees with SHT_DYNSYM") >>= fun _ => (Except.ok [table] : Except String (List Table))) = _
        rw [ite_eq_left (beq_iff_eq.2 limit)]; rfl,rfl,by simpa using valid⟩
    | some p' =>
      obtain ⟨table',read',valid'⟩ := second p' b
      exact ⟨[table,table'],by
        simp only [Relr.Elf.need,read,read',gt_iff_lt,size,ite_true]
        show ((if (table.limit == count) = true then Except.ok () else Except.error "SysV hash disagrees with SHT_DYNSYM") >>= fun _ => (Except.ok [table,table'] : Except String (List Table))) = _
        rw [ite_eq_left (beq_iff_eq.2 limit)]; rfl,rfl,by simpa using ⟨valid,valid'⟩⟩

/-- The condition "hash tables". -/
theorem tables_right (w : Wanted) (q : Rows) (size : t.tag 11 = some 24) (some_ : 0 < q.count) (fits : 24*q.count ≤ t.bytes.size)
    (gnu : ∀ p, t.tag 0x6ffffef5 = some p → Gnu t q.count p) (sysv : ∀ p, t.tag 4 = some p → Sysv t q.count p)
    (one : (t.tag 0x6ffffef5).isSome = true ∨ (t.tag 4).isSome = true) : ("hash tables",true) ∈ w.parts q t := by
  refine List.mem_of_getElem? (i := 5) ?_
  refine congrArg (fun b => some ("hash tables",b)) ?_
  rw [size,finds_right some_ fits gnu sysv one]; rfl

#print axioms finds_right
#print axioms tables_right

end SystemLink.HashTables
