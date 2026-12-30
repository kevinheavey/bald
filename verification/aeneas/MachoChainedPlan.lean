import MachoChainedSegment
import MachoChainedTable
import PartialPicks

/-! What the table of a chained image says: the imports and their names, and which segment has which fixups. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_chained
open PartialLoop (bound got pushed)
namespace MachoChainedPlan
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local notation "Fixup" => SharedTypes.bald_macho_chain_encoding.Fixup
local notation "Record" => SharedTypes.bald_macho_chain_encoding.ImportRecordId
local notation "Span" => SharedTypes.bald_macho_chain_encoding.SegmentSpan
local notation "ImportId" => SharedTypes.bald_macho_chain_encoding.ImportId
local notation "Import" => SharedTypes.bald_macho_chain_encoding.Import
local notation "Row" => SharedTypes.bald_macho_chain_encoding.imports.ImportRow

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

abbrev Key := ImportId × Std.I64

instance : DecidableEq Key := fun a b => decidable_of_iff (a.1.val = b.1.val ∧ a.2.val = b.2.val) (by
  obtain ⟨a,x⟩ := a; obtain ⟨b,y⟩ := b
  simp only [Prod.mk.injEq]
  exact and_congr (UScalar.eq_equiv ..).symm (IScalar.eq_equiv ..).symm)

theorem compare (a b : Key) : (Pair.Insts.CoreCmpEq bald_macho_chained.bald_macho_chain_encoding.ImportId.Insts.CoreCmpEq core.cmp.EqI64).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a,x⟩ := a; obtain ⟨b,y⟩ := b
  have h1 : bald_macho_chained.bald_macho_chain_encoding.ImportId.Insts.CoreCmpPartialEqImportId.eq a b = ok (decide (a = b)) := by
    unfold bald_macho_chained.bald_macho_chain_encoding.ImportId.Insts.CoreCmpPartialEqImportId.eq
    rfl
  have h2 : core.cmp.EqI64.partialEqInst.eq x y = ok (decide (x = y)) := by rfl
  simp only [Pair.Insts.CoreCmpEq,Pair.Insts.CoreCmpPartialEqPair,core.tuple.PartialEqPair.eq,h1,h2,bind_ok]
  by_cases h : a = b <;> simp [h]

/-- The addend that a pointer to an import has no room for. -/
def beyond (arm : Bool) (f : Fixup) (addend : Std.I64) : Result Std.I64 := do
  let inline ← bald_macho_chained.bald_macho_chain_encoding.inline_bind_addend_fits arm f.auth addend
  if inline then ok 0#i64 else ok addend

/-- The record of a fixup. -/
def Recorded (arm : Bool) (imports : Nat) (rows : List Key) (f : Fixup) (r : Option Record) : Prop := match f.kind with
  | .Rebase _ => r = none
  | .Bind i addend => i.val < imports ∧ ∃ n a, r = some n ∧ beyond arm f addend = ok a ∧ rows[n.val]? = some (i,a)

theorem Recorded.more {arm : Bool} {imports : Nat} {rows : List Key} {f : Fixup} {r : Option Record} (h : Recorded arm imports rows f r) (k : List Key) :
    Recorded arm imports (rows++k) f r := by
  unfold Recorded at h ⊢
  split
  · rename_i e; rw [e] at h; exact h
  · rename_i e; rw [e] at h
    obtain ⟨less,n,a,is,away,at_⟩ := h
    exact ⟨less,n,a,is,away,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_⟩

private theorem all₂_snoc {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β} {x : α} {y : β}, List.Forall₂ R xs ys → R x y → List.Forall₂ R (xs++[x]) (ys++[y])
  | [], [], _, _, .nil, h => .cons h .nil
  | _ :: _, _ :: _, _, _, .cons a rest, h => .cons a (all₂_snoc rest h)

/-- A number of 32 bits, as a place in a list. -/
theorem wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  have := n.hBounds
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega))

private theorem narrow {n : Std.Usize} (h : n.val < 2^32) : (UScalar.cast .U32 n : Std.U32).val = n.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

theorem at_index {α : Type} {l : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize l i = ok x) : l.val[i.val]? = some x := by
  by_cases less : i.val < l.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec l i less)
    cases same (h.symm.trans run)
    rw [List.getElem?_eq_getElem less]; exact congrArg some is.symm
  · unfold Slice.index_usize at h
    rw [show l[i]? = none by simpa using less] at h
    simp at h

abbrev Index := std.collections.hash.map.HashMap Key Record

/-- **The imports are numbered.** Each pointer to one has a record that says which it is, and what to add. -/
theorem number_is {fixups : Slice Fixup} {imports : Std.Usize} {arm : Bool} {n : SharedTypes.bald_macho_chain_encoding.Numbered} (run : plan.number fixups imports arm = ok (.Ok n)) :
    n.rows.val.length ≤ 2^24 ∧ List.Forall₂ (Recorded arm imports.val n.rows.val) fixups.val n.records.val ∧ ∀ k ∈ n.rows.val, k.1.val < imports.val := by
  unfold plan.number at run
  obtain ⟨m,at_,run⟩ := bound run
  obtain rfl : ⟨[]⟩ = m := same at_
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨fixups,0⟩ = i := same at_
  unfold plan.number_loop at run
  refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := fixups.val)
    (pack := fun i (s : alloc.vec.Vec Key × Index × alloc.vec.Vec (Option Record)) => (i,s.1,s.2.1,s.2.2))
    (fun rest s => ∃ pre, fixups.val = pre++rest ∧ List.Forall₂ (Recorded arm imports.val s.1.val) pre s.2.2.val ∧ s.1.val.length ≤ 2^24 ∧
      (∀ k ∈ s.1.val, k.1.val < imports.val) ∧ ∀ k r, (s.2.1.entries.find? fun e => decide (k = e.1)).map Prod.snd = some r → s.1.val[r.val]? = some k)
    (fun b => ∀ n, b = .Ok n → n.rows.val.length ≤ 2^24 ∧ List.Forall₂ (Recorded arm imports.val n.rows.val) fixups.val n.records.val ∧ ∀ k ∈ n.rows.val, k.1.val < imports.val)
    ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice fixups 0)
    (s := (alloc.vec.Vec.new _,⟨[]⟩,alloc.vec.Vec.with_capacity _ (Slice.len fixups))) ⟨[],rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp⟩ run n rfl
  · rintro i j f rest ⟨rows,index,records⟩ r next ⟨pre,parts,each,few,known,has⟩ h
    have few : rows.val.length ≤ 2^24 := few
    have h : plan.number_loop.body imports arm i rows index records = ok r := h
    unfold plan.number_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    have parts' : fixups.val = (pre++[f])++rest := by rw [parts]; simp
    split at h
    · rename_i t kind
      obtain ⟨records',push,h⟩ := bound h
      have is := pushed _ push
      cases same h
      refine .inl ⟨(rows,index,records'),rfl,pre++[f],parts',?_,few,known,has⟩
      rw [is]
      exact all₂_snoc each (by unfold Recorded; rw [kind])
    · rename_i id addend kind
      obtain ⟨p,at_,h⟩ := bound h
      obtain rfl : (UScalar.cast .Usize id : Std.Usize) = p := by unfold bald_macho_chain_encoding.ImportId.index at at_; exact same at_
      split at h
      · cases same h; exact .inr ⟨_,rfl,nofun⟩
      · rename_i inside
        have less : id.val < imports.val := by
          have := wide id
          have : ¬ imports.val ≤ (UScalar.cast .Usize id : Std.Usize).val := inside
          omega
        obtain ⟨inline,fits,h⟩ := bound h
        obtain ⟨a,pick,h⟩ := bound h
        have away : beyond arm f addend = ok a := by unfold beyond; rw [fits,bind_ok]; exact pick
        obtain ⟨e,put,enter,own,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec _ index (id,a) (UScalar.cast .U32 (alloc.vec.Vec.len rows) : Std.U32) (compare (id,a))
        have size : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
        have small : (UScalar.cast .U32 (alloc.vec.Vec.len rows) : Std.U32).val = rows.val.length := by rw [narrow (by omega),size]
        simp only [enter,bind_ok,uncurry_apply_pair,lift,bald_macho_chain_encoding.ImportRecordId.new,own,bald_macho_chain_encoding.ImportRecordId.index] at h
        generalize rec_ : ((index.entries.find? fun e => decide ((id,a) = e.1)).map Prod.snd).getD (UScalar.cast .U32 (alloc.vec.Vec.len rows) : Std.U32) = record at h
        have which : rows.val[record.val]? = some (id,a) ∨ (index.entries.find? fun e => decide ((id,a) = e.1)) = none ∧ record.val = rows.val.length := by
          cases there : index.entries.find? fun e => decide ((id,a) = e.1) with
          | none => rw [there] at rec_; exact .inr ⟨rfl,by rw [← rec_]; exact small⟩
          | some e => rw [there] at rec_; left; exact has _ _ (by rw [there]; exact congrArg some rec_)
        split at h
        · rename_i fresh
          have fresh : record.val = rows.val.length := by rw [← size,← fresh]; exact (wide record).symm
          obtain ⟨limit,at_,h⟩ := bound h
          obtain ⟨l,is_,limit_⟩ := Straight.sizeOne 24#i32 (by decide)
          have : limit = l := same (at_.symm.trans (by unfold bald_macho_chained.bald_macho_chain_encoding.IMPORT_LIMIT; exact is_))
          subst this
          split at h
          · cases same h; exact .inr ⟨_,rfl,nofun⟩
          · rename_i under
            have under : rows.val.length < 2^24 := by
              have : ¬ limit.val ≤ (alloc.vec.Vec.len rows).val := under
              rw [size,limit_] at this
              exact Nat.lt_of_not_le this
            obtain ⟨rows',push,h⟩ := bound h
            obtain ⟨records',push',h⟩ := bound h
            have is := pushed _ push
            have is' := pushed _ push'
            cases same h
            have mine : rows'.val[record.val]? = some (id,a) := by rw [is,fresh]; simp
            refine .inl ⟨(rows',_,records'),rfl,pre++[f],parts',?_,by simp only [is]; simp; omega,?_,?_⟩
            · simp only [is']
              refine all₂_snoc ?_ ?_
              · exact each.imp fun _ _ h => by rw [is]; exact h.more _
              · unfold Recorded; rw [kind]; exact ⟨less,_,_,rfl,away,mine⟩
            · intro k m
              rw [is,List.mem_append,List.mem_singleton] at m
              rcases m with m | rfl
              · exact known k m
              · exact less
            · intro k r at_
              have := after record k
              simp only at at_ this
              rw [this] at at_
              split at at_
              · rename_i e; cases at_; rw [e]; exact mine
              · have old := has _ _ at_
                simp only [is]
                rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1]; exact old
        · rename_i old
          have mine : rows.val[record.val]? = some (id,a) := which.resolve_right fun h => old (UScalar.eq_of_val_eq (by rw [size,← h.2]; exact wide record))
          obtain ⟨records',push',h⟩ := bound h
          have is' := pushed _ push'
          cases same h
          refine .inl ⟨(rows,_,records'),rfl,pre++[f],parts',?_,few,known,?_⟩
          · simp only [is']
            exact all₂_snoc each (by unfold Recorded; rw [kind]; exact ⟨less,_,_,rfl,away,mine⟩)
          · intro k r at_
            have := after record k
            simp only at at_ this
            rw [this] at at_
            split at at_
            · rename_i e; cases at_; rw [e]; exact mine
            · exact has _ _ at_
  · rintro i j ⟨rows,index,records⟩ r next ⟨pre,parts,each,few,known,_⟩ h
    have h : plan.number_loop.body imports arm i rows index records = ok r := h
    unfold plan.number_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    refine ⟨_,(same h).symm,?_⟩
    rintro n ⟨⟩
    exact ⟨few,by rw [parts]; simpa using each,known⟩
#print axioms number_is

/-! ## The names of the imports -/

/-- Each name, with a zero byte behind it, is where its offset says. -/
def Listed (imports : List Import) (bytes : List Std.U8) (offsets : List Std.U32) : Prop :=
  List.Forall₂ (fun (i : Import) (o : Std.U32) => ∃ before after, bytes = before++i.name.val++0#u8 :: after ∧ before.length = o.val) imports offsets

private theorem Listed.more {imports bytes offsets} (h : Listed imports bytes offsets) (k : List Std.U8) : Listed imports (bytes++k) offsets :=
  h.imp fun _ _ ⟨a,b,is,at_⟩ => ⟨a,b++k,by rw [is]; simp,at_⟩

/-- Bytes for the names, with their zeros. -/
def room (imports : List Import) : Nat := (imports.map fun i => i.name.val.length+1).sum

theorem names_written {imports : Slice Import} {bytes bytes' : alloc.vec.Vec Std.U8} {offsets offsets' : alloc.vec.Vec Std.U32}
    (none_ : offsets.val = []) (small : bytes.val.length+room imports.val < 2^32) (run : plan.names_loop0_loop0 ⟨imports,0⟩ bytes offsets = ok (bytes',offsets')) :
    Listed imports.val bytes'.val offsets'.val ∧ bytes'.val.length = bytes.val.length+room imports.val := by
  unfold plan.names_loop0_loop0 at run
  refine PartialPicks.over (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := imports.val)
    (fun rest (s : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32) => ∃ pre, imports.val = pre++rest ∧ Listed pre s.1.val s.2.val ∧ s.1.val.length = bytes.val.length+room pre)
    (fun s => Listed imports.val s.1.val s.2.val ∧ s.1.val.length = bytes.val.length+room imports.val) ?_ ?_
    (core.iter.traits.iterator.Iterator.Yields.ofSlice imports 0) (s := (bytes,offsets)) ⟨[],rfl,by rw [none_]; exact .nil,by simp [room]⟩ run
  · rintro i j x rest ⟨b,o⟩ r next ⟨pre,parts,each,long⟩ h
    have h : plan.names_loop0_loop0.body i b o = ok r := h
    unfold plan.names_loop0_loop0.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair,lift] at h
    obtain ⟨o',h1,h⟩ := bound h
    obtain ⟨b1,h2,h⟩ := bound h
    obtain ⟨b2,h3,h⟩ := bound h
    have i1 := pushed _ h1
    have i3 := pushed _ h3
    have i2 : b1.val = b.val++x.name.val := by rw [MachoChainRecord.append h2]; simp [alloc.vec.Vec.deref]
    cases same h
    have total : room imports.val = room pre+(x.name.val.length+1+room rest) := by rw [parts]; simp [room]
    have long : b.val.length = bytes.val.length+room pre := long
    have at_ : (UScalar.cast .U32 (alloc.vec.Vec.len b) : Std.U32).val = b.val.length := by rw [narrow (by simp; omega)]; simp
    refine ⟨(b2,o'),rfl,pre++[x],by rw [parts]; simp,?_,?_⟩
    · simp only [i1,i3,i2,List.append_assoc]
      exact all₂_snoc (each.more _) ⟨b.val,[],by simp,at_.symm⟩
    · simp only [i3,i2]; simp [room]; simp [room] at long; omega
  · rintro i j ⟨b,o⟩ r next ⟨pre,parts,each,long⟩ h
    have h : plan.names_loop0_loop0.body i b o = ok r := h
    unfold plan.names_loop0_loop0.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    exact ⟨_,(same h).symm,by rw [parts]; simpa using each,by rw [parts]; simpa using long⟩

theorem names_is {imports : Slice Import} {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U32} (run : plan.names imports = ok (.Ok (bytes,offsets))) :
    Listed imports.val bytes.val offsets.val ∧ bytes.val.length < 2^32 := by
  unfold plan.names at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨imports,0⟩ = i := same at_
  unfold plan.names_loop0 at run
  refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := imports.val) (pack := fun i (s : Std.Usize) => (i,s))
    (fun rest s => ∃ pre, imports.val = pre++rest ∧ s.val = 1+room pre ∧ s.val < 2^32)
    (fun b => ∀ x y, b = .Ok (x,y) → Listed imports.val x.val y.val ∧ x.val.length < 2^32) ?_ ?_
    (core.iter.traits.iterator.Iterator.Yields.ofSlice imports 0) (s := 1#usize) ⟨[],rfl,by simp [room],by decide⟩ run _ _ rfl
  · rintro i j x rest s r next ⟨pre,parts,size,small⟩ h
    have h : plan.names_loop0.body imports i s = ok r := h
    unfold plan.names_loop0.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair,lift] at h
    split at h
    · cases same h; exact .inr ⟨_,rfl,nofun⟩
    · rename_i e sum
      have sum_ : e.val = s.val+x.name.val.length := by
        have := core.num.checked_add_UScalar_bv_spec s (alloc.vec.Vec.len x.name)
        rw [show core.num.checked_add_UScalar s (alloc.vec.Vec.len x.name) = some e from sum] at this
        simp at this; omega
      split at h
      · rename_i less
        have less : e.val < 4294967295 := by
          have : e.val < (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val := less
          rw [wide] at this; exact this
        obtain ⟨z,checked,wraps,is⟩ := Straight.plusSize e 1#usize (by change e.val+1 ≤ _; scalar_tac)
        have h : ok (cont (j,z)) = ok r := by first
          | exact (Straight.pass checked _).symm.trans h
          | (rw [wraps] at h; exact h)
        cases same h
        have is : z.val = e.val+1 := is
        exact .inl ⟨z,rfl,pre++[x],by rw [parts]; simp,by simp [room] at size ⊢; omega,by omega⟩
      · cases same h; exact .inr ⟨_,rfl,nofun⟩
  · rintro i j s r next ⟨pre,parts,size,small⟩ h
    have h : plan.names_loop0.body imports i s = ok r := h
    unfold plan.names_loop0.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    obtain ⟨b,h1,h⟩ := bound h
    have is := pushed _ h1
    obtain ⟨k,at_,h⟩ := bound h
    obtain rfl : ⟨imports,0⟩ = k := same at_
    obtain ⟨⟨x,y⟩,h2,h⟩ := bound h
    cases same h
    have start : b.val.length = 1 := by rw [is]; simp [alloc.vec.Vec.with_capacity]
    have all : room imports.val = room pre := by rw [parts]; simp
    have := names_written (by simp [alloc.vec.Vec.with_capacity]) (by omega) h2
    refine ⟨_,rfl,?_⟩
    rintro x' y' ⟨⟩
    exact ⟨this.1,by omega⟩
#print axioms names_written
#print axioms names_is

/-! ## The rows of the table -/

/-- What a row says of a record. -/
def Rowed (imports : List Import) (offsets : List Std.U32) (k : Key) (r : Row) : Prop :=
  ∃ i o, imports[k.1.val]? = some i ∧ offsets[k.1.val]? = some o ∧ r = ⟨i.lib_ordinal,i.weak,o,k.2⟩ ∧ -15 ≤ i.lib_ordinal.val ∧ i.lib_ordinal.val ≤ 65520

theorem import_rows_is {imports : Slice Import} {offsets : Slice Std.U32} {records : Slice Key} {rows : alloc.vec.Vec Row}
    (run : plan.import_rows imports offsets records = ok (.Ok rows)) : List.Forall₂ (Rowed imports.val offsets.val) records.val rows.val := by
  unfold plan.import_rows at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨records,0⟩ = i := same at_
  unfold plan.import_rows_loop at run
  refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := records.val) (pack := fun i (s : alloc.vec.Vec Row) => (i,s))
    (fun rest s => ∃ pre, records.val = pre++rest ∧ List.Forall₂ (Rowed imports.val offsets.val) pre s.val)
    (fun b => ∀ x, b = .Ok x → List.Forall₂ (Rowed imports.val offsets.val) records.val x.val) ?_ ?_
    (core.iter.traits.iterator.Iterator.Yields.ofSlice records 0) (s := alloc.vec.Vec.with_capacity _ (Slice.len records)) ⟨[],rfl,by simp [alloc.vec.Vec.with_capacity]⟩ run _ rfl
  · rintro i j ⟨id,addend⟩ rest s r next ⟨pre,parts,each⟩ h
    have h : plan.import_rows_loop.body imports offsets i s = ok r := h
    unfold plan.import_rows_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    obtain ⟨p,at_,h⟩ := bound h
    obtain rfl : (UScalar.cast .Usize id : Std.Usize) = p := by unfold bald_macho_chain_encoding.ImportId.index at at_; exact same at_
    obtain ⟨x,h1,h⟩ := bound h
    obtain ⟨n,h2,h⟩ := bound h
    obtain rfl : x.lib_ordinal = n := by unfold bald_macho_ids.DylibOrdinal.raw at h2; exact same h2
    split at h
    · cases same h; exact .inr ⟨_,rfl,nofun⟩
    · rename_i low
      split at h
      · cases same h; exact .inr ⟨_,rfl,nofun⟩
      · rename_i high
        obtain ⟨o,h3,h⟩ := bound h
        obtain ⟨s',h4,h⟩ := bound h
        have is := pushed _ h4
        cases same h
        have a1 := at_index h1
        have a3 := at_index h3
        rw [wide] at a1 a3
        refine .inl ⟨s',rfl,pre++[(id,addend)],by rw [parts]; simp,?_⟩
        rw [is]
        refine all₂_snoc each ⟨x,o,a1,a3,rfl,?_,?_⟩
        · have : ¬ x.lib_ordinal.val < (-15 : Int) := low; omega
        · have : ¬ (65520 : Int) < x.lib_ordinal.val := high; omega
  · rintro i j s r next ⟨pre,parts,each⟩ h
    have h : plan.import_rows_loop.body imports offsets i s = ok r := h
    unfold plan.import_rows_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    refine ⟨_,(same h).symm,?_⟩
    rintro x ⟨⟩
    rw [parts]; simpa using each
#print axioms import_rows_is

end MachoChainedPlan
