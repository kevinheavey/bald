import ElfReplaceDynsym
import YieldLoop
import DynImportsMir

/-! `.gnu.version_r` after a patch: which versions the image requires, and of which library. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym
open PartialLoop (Gives)
open Relr.Dynamic.Incremental (Mir.allocate Mir.keep)
namespace RequiredVersions
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Table := imports.Requirements
abbrev Library := imports.Library
abbrev Version := imports.Version

/-- The number by which symbols name the version `v`, without the bit that hides it. -/
def number (v : Version) : Nat := v.index.val % 2^15

/-- `after` requires what `before` did, and nothing of it changed. -/
def Extends (before after : List Library) : Prop :=
  ∀ l ∈ before, ∃ m ∈ after, m.name = l.name ∧ m.text = l.text ∧ ∀ v ∈ l.versions.val, v ∈ m.versions.val

/-- Every number is below the next unused one. -/
def Below (t : Table) : Prop := ∀ l ∈ t.libraries.val, ∀ v ∈ l.versions.val, number v < t.next.val

theorem slice_eq (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r,run,is⟩ := Straight.result (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun x y => by simp [core.cmp.PartialEqU8]))
  rw [run]
  congr 1
  rw [Bool.eq_iff_iff,is,decide_eq_true_eq]
  exact ⟨fun h => h ▸ rfl,fun h => Slice.ext a b h⟩

private theorem view (v : alloc.vec.Vec Std.U8) : (alloc.vec.Vec.deref v).val = v.val := by rw [alloc.vec.Vec.deref,Slice.from_val]

private theorem copied {v : Slice Std.U8} : Gives (alloc.slice.Slice.to_vec core.clone.CloneU8 v) fun w => w.val = v.val := by
  intro w h
  obtain ⟨w',run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 v (fun _ _ => rfl))
  rw [YieldLoop.same_value (h.symm.trans run)]
  have is : w'.slice = v := by simpa using is.symm
  exact congrArg Slice.val is

private theorem extended {v : alloc.vec.Vec Std.U8} {s : Slice Std.U8} :
    Gives (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s) fun w => w.val = v.val ++ s.val := by
  intro w h
  by_cases room : v.val.length + s.val.length ≤ Std.Usize.max
  · obtain ⟨w',run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)
    rw [YieldLoop.same_value (h.symm.trans run)]; exact is
  · unfold alloc.vec.Vec.extend_from_slice at h
    rw [dite_eq_right room] at h; simp at h

/-- The library with the name `text`, if the image requires a version of it. -/
private theorem have_exact (ls : Slice Library) (text : Slice Std.U8) :
    Gives (core.slice.iter.IteratorSliceIter.position imports.Requirements.require.closure.Insts.CoreOpsFunctionFnMutTupleShared5LibraryBool
      ⟨ls,0⟩ text) fun r => match r.1 with
        | some i => ∃ l, ls.val[i.val]? = some l ∧ l.text.val = text.val
        | none => ∀ l ∈ ls.val, l.text.val ≠ text.val := by
  rw [core.slice.iter.IteratorSliceIter.position_eq _ text (fun l => decide (l.text.val = text.val)) (fun l => by
    show (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (alloc.vec.Vec.deref l.text) text; ok (b,text)) = _
    rw [slice_eq,view,bind_tc_ok])]
  split
  · rename_i h
    refine Gives.ret ⟨_,List.getElem?_eq_getElem h,?_⟩
    simpa using List.findIdx_getElem (w := h)
  · rename_i h
    refine Gives.ret fun l m eq => h ?_
    exact List.findIdx_lt_length_of_exists ⟨l,m,by simpa using eq⟩

/-- The version `text` of a library that the image requires. -/
private theorem found_exact (ls : alloc.vec.Vec Library) (text : Slice Std.U8) (i : Std.Usize) :
    Gives (imports.Requirements.require.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared5Version.call_once (ls,text) i)
      fun r => ∃ l, ls.val[i.val]? = some l ∧ match r with
        | some v => v ∈ l.versions.val ∧ v.text.val = text.val
        | none => ∀ v ∈ l.versions.val, v.text.val ≠ text.val := by
  unfold imports.Requirements.require.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared5Version.call_once
  refine Gives.step fun l at_ => ?_
  have at_ := PartialLoop.got _ at_
  refine Gives.step fun it e => ?_
  obtain rfl : (⟨alloc.vec.Vec.deref l.versions,0⟩ : core.slice.iter.Iter Version) = it := by simpa [core.slice.Slice.iter] using e
  obtain ⟨j,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref l.versions) 0).find
    imports.Requirements.require.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared10Shared8VersionBool text
    (fun v => decide (v.text.val = text.val)) (fun v _ => by
      show (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (alloc.vec.Vec.deref v.text) text; ok (b,text)) = _
      rw [slice_eq,view,bind_tc_ok])
  have vs : (alloc.vec.Vec.deref l.versions).val.drop 0 = l.versions.val := by rw [alloc.vec.Vec.deref,Slice.from_val]; rfl
  rw [vs] at run
  refine Gives.step fun ⟨o,k⟩ got => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value (run.symm.trans (show core.iter.traits.iterator.Iterator.find.default _ _ _ _ = _ from got)))
  refine Gives.ret ⟨l,at_,?_⟩
  cases e : l.versions.val.find? fun v => decide (v.text.val = text.val) with
  | some v => exact ⟨List.mem_of_find?_eq_some e,by simpa using List.find?_some e⟩
  | none => exact fun v m => by simpa using List.find?_eq_none.mp e v m

/-- A new row of the table for `version` (`names` bytes of names are there before `appended`), and the names after it. -/
structure New (t : Table) (names : Nat) (appended after : List Std.U8) (version : List Std.U8) (v : Version) : Prop where
  text : v.text.val = version
  index : v.index = t.next
  flags : v.flags = 0#u16
  hash : ∃ s : Slice Std.U8, s.val = version ∧ imports.elf_hash s = ok v.hash
  place : v.name.val = names + appended.length
  names : after = appended ++ version ++ [0#u8]

/-- **A new requirement.** If a patch gets a number for `version`, the first of `libraries` must define this version, by that number.
All that the image required stays, and the only row that can be new is this one, with an unused number and its name at the end. -/
theorem require_exact (t : Table) (names : Std.Usize) (libraries : Slice (Slice Std.U8 × Std.U32)) (version : Slice Std.U8)
    (appended : alloc.vec.Vec Std.U8) (room : names.val + appended.val.length ≤ Std.Usize.max) : Gives (t.require names libraries version appended) fun r => ∀ i, r.1 = some i →
      ∃ first rest, libraries.val = first :: rest ∧
        (∃ l ∈ r.2.1.libraries.val, l.text.val = first.1.val ∧ ∃ v ∈ l.versions.val, v.text.val = version.val ∧ number v = i.val) ∧
        Extends t.libraries.val r.2.1.libraries.val ∧ (Below t → Below r.2.1) ∧
        (r.2.1 = t ∨ r.2.1.changed = true ∧ Mir.allocate t.next.val = some (i.val,r.2.1.next.val,0)) ∧
        ∀ l ∈ r.2.1.libraries.val, ∀ v ∈ l.versions.val, (∃ m ∈ t.libraries.val, m.text = l.text ∧ v ∈ m.versions.val) ∨
          l.text.val = first.1.val ∧ New t names.val appended.val r.2.2.val version.val v := by
  unfold imports.Requirements.require
  refine Gives.step fun o e => ?_
  have e : libraries.val.head? = o := by simpa [core.slice.Slice.first] using e
  cases whole : libraries.val with
  | nil =>
    rw [whole] at e; subst e
    simp only [List.head?_nil,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    exact Gives.ret fun i h => by simp at h
  | cons first rest =>
    rw [whole] at e; subst e
    obtain ⟨text,place⟩ := first
    simp only [List.head?_cons,core.option.Try.branch,bind_ok]
    refine Gives.step fun it e => ?_
    obtain rfl : (⟨alloc.vec.Vec.deref t.libraries,0⟩ : core.slice.iter.Iter Library) = it := by simpa [core.slice.Slice.iter] using e
    refine Gives.step fun ⟨at_,j⟩ e => ?_
    have found := have_exact _ _ _ e
    have ls : (alloc.vec.Vec.deref t.libraries).val = t.libraries.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
    rw [ls] at found
    dsimp only at found ⊢
    refine Gives.step fun o e => ?_
    have known : match o with
        | some v => ∃ l ∈ t.libraries.val, l.text.val = text.val ∧ v ∈ l.versions.val ∧ v.text.val = version.val
        | none => True := by
      cases at_ with
      | none =>
        obtain rfl := YieldLoop.same_value (show ok none = ok o from e)
        trivial
      | some i =>
        obtain ⟨l,here,is⟩ := found
        obtain ⟨m,there,known⟩ := found_exact _ _ _ _ e
        obtain rfl := Option.some.inj (here.symm.trans there)
        cases o with
        | none => trivial
        | some v => exact ⟨l,List.mem_of_getElem? here,is,known⟩
    cases o with
    | some v =>
      obtain ⟨l,ml,is,mv,text_⟩ := known
      refine Gives.step fun n e => Gives.ret fun i h => ⟨_,_,rfl,⟨l,ml,is,v,mv,text_,?_⟩,fun l m => ⟨l,m,rfl,rfl,fun _ m => m⟩,id,.inl rfl,
        fun l m v n => .inl ⟨l,m,rfl,n⟩⟩
      have e : v.index &&& 32767#u16 = n := by simpa [lift] using e
      obtain rfl := Option.some.inj h
      rw [← e]
      show v.index.val % 2^15 = (v.index &&& 32767#u16).val
      rw [UScalar.val_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 15).symm
    | none =>
      clear known
      refine Gives.step fun next e => ?_
      have e : Std.U16.checked_add t.next 1#u16 = next := by simpa [lift] using e
      have add := Std.U16.checked_add_bv_spec t.next 1#u16
      refine Gives.step fun kept keeps => ?_
      cases next with
      | none =>
        obtain rfl := YieldLoop.same_value (show ok none = ok kept from keeps)
        simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
        exact Gives.ret fun i h => by simp at h
      | some after =>
        rw [e] at add
        by_cases small : after < 32768#u16
        · have : kept = some after := by
            simp [core.option.Option.filter,imports.Requirements.require.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared5U16Bool.call_once,small] at keeps
            exact keeps.symm
          subst this
          simp only [core.option.Try.branch,bind_ok]
          have next_ : after.val = t.next.val + 1 := add.2.1
          have low : after.val < 2^15 := by simpa using small
          refine Gives.step fun total sum => ?_
          refine Gives.step fun r conv => Gives.step fun o4 e4 => ?_
          cases o4 with
          | none =>
            simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
            exact Gives.ret fun i h => by simp at h
          | some place_ =>
            simp only [core.option.Try.branch,bind_ok]
            have spot : place_.val = names.val + appended.val.length := by
              obtain ⟨z,add,wrap,is⟩ := Straight.plusSize names (alloc.vec.Vec.len appended) (by simpa using room)
              have : total = z := by first | exact YieldLoop.same_value (sum.symm.trans add) | (rw [← wrap]; simpa [lift] using sum.symm)
              have is : total.val = names.val + appended.val.length := by rw [this,is]; simp
              rw [← is]
              obtain ⟨q,run,fine,bad⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec total)
              obtain rfl := YieldLoop.same_value (run.symm.trans conv)
              by_cases h : total.val ≤ Std.U32.max
              · obtain ⟨x,rfl,same⟩ := fine h
                have : some x = some place_ := YieldLoop.same_value e4
                rw [← Option.some.inj this,same]
              · obtain rfl := bad (by omega)
                cases YieldLoop.same_value (show ok none = ok (some place_) from e4)
            refine Gives.step fun longer one => Gives.step fun ends two => Gives.step fun hash hashed => Gives.step fun v copy => ?_
            have one := extended _ one
            have two : ends.val = longer.val ++ [0#u8] := PartialLoop.pushed _ two
            have copy := copied _ copy
            let row : Version := ⟨hash,0#u16,t.next,place_,v⟩
            have new : New t names.val appended.val ends.val version.val row :=
              ⟨copy,rfl,rfl,⟨version,rfl,hashed⟩,spot,by rw [two,one]⟩
            have num : number row = t.next.val := Nat.mod_eq_of_lt (by show t.next.val < _; omega)
            have given : Mir.allocate t.next.val = some (t.next.val,after.val,0) := by
              unfold Mir.allocate
              rw [ite_eq_left (by omega),next_]
            cases at_ with
            | none =>
              refine Gives.step fun w0 named => Gives.step fun y e => Gives.step fun ls' push => Gives.ret fun i h => ?_
              obtain rfl := YieldLoop.same_value (show ok _ = ok y from e)
              have named := copied _ named
              have push : ls'.val = t.libraries.val ++ [_] := PartialLoop.pushed _ push
              have single : (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [row]))).val = [row] := by
                simp only [alloc.slice.Slice.into_vec]; simp [Array.to_slice]; rfl
              obtain rfl := Option.some.inj h
              refine ⟨_,_,rfl,⟨_,by dsimp only; rw [push]; exact List.mem_append_right _ List.mem_cons_self,named,row,?_,copy,num⟩,fun l m => ⟨l,?_,rfl,rfl,fun _ m => m⟩,?_,.inr ⟨rfl,given⟩,?_⟩
              · dsimp only; rw [single]; exact List.mem_cons_self
              · dsimp only; rw [push]; exact List.mem_append_left _ m
              · intro below l m w mw
                dsimp only at m ⊢; rw [push] at m
                rcases List.mem_append.mp m with m | m
                · have := below l m w mw; omega
                · obtain rfl := List.mem_singleton.mp m
                  dsimp only at mw; rw [single] at mw
                  obtain rfl := List.mem_singleton.mp mw
                  omega
              · intro l m w mw
                dsimp only at m ⊢; rw [push] at m
                rcases List.mem_append.mp m with m | m
                · exact .inl ⟨l,m,rfl,mw⟩
                · obtain rfl := List.mem_singleton.mp m
                  dsimp only at mw; rw [single] at mw
                  obtain rfl := List.mem_singleton.mp mw
                  exact .inr ⟨named,new⟩
            | some at_ =>
              obtain ⟨l,here,is⟩ := found
              refine Gives.step fun ⟨l',back⟩ take => Gives.step fun vs push => Gives.ret fun i h => ?_
              obtain ⟨there,set⟩ := PartialLoop.got_mut _ take
              obtain rfl := Option.some.inj (here.symm.trans there)
              dsimp only at set push
              have push : vs.val = l.versions.val ++ [row] := PartialLoop.pushed _ push
              obtain rfl := Option.some.inj h
              dsimp only
              rw [set]
              have lt := (List.getElem?_eq_some_iff.mp here).1
              have here' := (List.getElem?_eq_some_iff.mp here).2
              have ml := List.mem_of_getElem? here
              have put : ({l with versions := vs} : Library) ∈ t.libraries.val.set at_.val {l with versions := vs} := List.mem_set lt _
              refine ⟨_,_,rfl,⟨_,put,is,row,by dsimp only; rw [push]; simp,copy,num⟩,?_,?_,.inr ⟨rfl,given⟩,?_⟩
              · intro m mm
                obtain ⟨k,lk,rfl⟩ := List.getElem_of_mem mm
                by_cases same : at_.val = k
                · subst same
                  exact ⟨_,put,by rw [here'],by rw [here'],fun w mw => by dsimp only; rw [push,← here']; exact List.mem_append_left _ mw⟩
                · refine ⟨_,List.mem_of_getElem? (i := k) ?_,rfl,rfl,fun _ m => m⟩
                  rw [List.getElem?_set_ne same,List.getElem?_eq_getElem lk]
              · intro below m mm w mw
                dsimp only at mm; rw [set] at mm
                rcases List.mem_or_eq_of_mem_set mm with mm | rfl
                · have := below m mm w mw; dsimp only; omega
                · dsimp only at mw ⊢; rw [push] at mw
                  rcases List.mem_append.mp mw with mw | mw
                  · have := below l ml w mw; omega
                  · obtain rfl := List.mem_singleton.mp mw; omega
              · intro m mm w mw
                rcases List.mem_or_eq_of_mem_set mm with mm | rfl
                · exact .inl ⟨m,mm,rfl,mw⟩
                · dsimp only at mw ⊢; rw [push] at mw
                  rcases List.mem_append.mp mw with mw | mw
                  · exact .inl ⟨l,ml,rfl,mw⟩
                  · obtain rfl := List.mem_singleton.mp mw
                    exact .inr ⟨is,new⟩
        · have : kept = none := by
            simp [core.option.Option.filter,imports.Requirements.require.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared5U16Bool.call_once,small] at keeps
            exact keeps.symm
          subst this
          simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
          exact Gives.ret fun i h => by simp at h

private theorem has (s : std.collections.hash.set.HashSet Std.U16) (n : Std.U16) :
    std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.U16) core.cmp.EqU16 s n = ok (decide (n ∈ s.keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.U16) core.cmp.EqU16 s n id (fun _ _ => rfl)
    fun x => (show core.cmp.EqU16.partialEqInst.eq x n = ok (decide (x = n)) by simp)
  simpa using this

/-- A symbol has the version, or a link requires it of itself. -/
def stays (used bare : std.collections.hash.set.HashSet Std.U16) (v : Version) : Bool :=
  decide (v.index &&& 32767#u16 ∈ used.keys) || decide (v.index &&& 32767#u16 ∈ bare.keys)

theorem stays_rule (used bare : std.collections.hash.set.HashSet Std.U16) (v : Version) :
    stays used bare v = Mir.keep (decide (v.index &&& 32767#u16 ∈ used.keys)) (decide (v.index &&& 32767#u16 ∈ bare.keys)) := by
  unfold stays Mir.keep
  cases decide (v.index &&& 32767#u16 ∈ used.keys) <;> simp

/-- A library with only the versions that stay. -/
def trim (used bare : std.collections.hash.set.HashSet Std.U16) (l : Library) : Library :=
  { l with versions := .from (l.versions.val.filter (stays used bare)) ((List.length_filter_le _ _).trans l.versions.property) }

private theorem trimmed (used bare : std.collections.hash.set.HashSet Std.U16) (l : Library) :
    alloc.vec.Vec.retain imports.Requirements.keep.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5VersionBool l.versions (used,bare) =
      ok (trim used bare l).versions := by
  refine alloc.vec.Vec.retain_filter _ _ _ (stays used bare) fun v => ?_
  show (do
    let i ← lift (v.index &&& 32767#u16)
    let b ← imports.Requirements.keep.closure_1.Insts.CoreOpsFunctionFnTupleU16Bool.call (used,bare) i
    ok (b,(used,bare))) = _
  simp only [lift,bind_tc_ok,imports.Requirements.keep.closure_1.Insts.CoreOpsFunctionFnTupleU16Bool.call,has,stays]
  by_cases h : v.index &&& 32767#u16 ∈ used.keys <;> simp [h] <;> rfl

private theorem trims (used bare : std.collections.hash.set.HashSet Std.U16) (ls : Slice Library) :
    Gives (imports.Requirements.keep_loop ⟨ls,0⟩ (fun im => im) bare used) fun out => out.slice.val = ls.val.map (trim used bare) := by
  unfold imports.Requirements.keep_loop
  refine Gives.loops (fun s => s.1.slice = ls ∧ s.1.i ≤ ls.val.length ∧ ∀ im : core.slice.iter.IterMut Library, im.slice.val.length = ls.val.length →
    (s.2 im).slice.val = (ls.val.take s.1.i).map (trim used bare) ++ im.slice.val.drop s.1.i) ?_ ⟨rfl,Nat.zero_le _,fun im _ => by simp⟩
  rintro ⟨⟨slice,k⟩,back⟩ ⟨rfl,few,known⟩
  dsimp only at few known ⊢
  unfold imports.Requirements.keep_loop.body
  refine Gives.step fun ⟨o,it,put⟩ next => ?_
  unfold core.slice.iter.IteratorIterMut.next at next
  split at next
  · rename_i more
    have more : k < slice.val.length := by simpa using more
    have next := YieldLoop.same_value next
    simp only [Prod.mk.injEq] at next
    obtain ⟨rfl,rfl,rfl⟩ := next
    refine Gives.step fun v kept => ?_
    obtain rfl := YieldLoop.same_value ((trimmed used bare _).symm.trans kept)
    refine Gives.ret ⟨rfl,more,fun im len => ?_⟩
    dsimp only
    rw [known _ (by simp [Slice.setAtNat,len])]
    rw [List.take_succ_eq_append_getElem more,List.map_append,List.append_assoc]
    congr 1
    generalize trimmed_ : ({slice[k] with versions := _} : Library) = x
    have is : ∀ x : Library, (im.slice.setAtNat k x).val = im.slice.val.set k x := fun x => by simp [Slice.setAtNat]
    have lt : k < (im.slice.val.set k x).length := by simp [len,more]
    rw [is,List.drop_eq_getElem_cons lt,List.getElem_set_self,List.drop_set_of_lt (by omega)]
    subst trimmed_
    rfl
  · rename_i done_
    have done_ : ¬ k < slice.val.length := by simpa [-not_lt] using done_
    simp only [not_lt] at done_
    have next := YieldLoop.same_value next
    simp only [Prod.mk.injEq] at next
    obtain ⟨rfl,rfl,rfl⟩ := next
    refine Gives.ret ?_
    dsimp only
    rw [known _ rfl,List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega),List.append_nil]

/-- How many versions the image requires. -/
def total (ls : List Library) : Nat := (ls.map (·.versions.val.length)).sum

private theorem counted {F : Type} (fn : core.ops.function.FnMut F Library Std.Usize) (f : F) (is : ∀ l, fn.call_mut f l = ok (alloc.vec.Vec.len l.versions,f))
    (ls : Slice Library) (few : total ls.val ≤ Std.Usize.max) {i m n}
    (one : core.slice.Slice.iter ls = ok i) (two : core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter Library) fn i f = ok m)
    (three : (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Library) fn).sum core.iter.traits.accum.checked.SumUsize m = ok n ∨
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Library) fn).sum core.iter.traits.accum.wrapping.SumUsize m = ok n) :
    n.val = total ls.val := by
  obtain rfl : (⟨ls,0⟩ : core.slice.iter.Iter Library) = i := by simpa [core.slice.Slice.iter] using one
  obtain rfl := YieldLoop.same_value (show ok _ = _ from two)
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice ls 0).map fn f (fun l => alloc.vec.Vec.len l.versions) fun l _ => is l
  have sums : (((ls.val.drop 0).map fun l => alloc.vec.Vec.len l.versions).map UScalar.val).sum = total ls.val := by
    simp [total,Function.comp_def]
  obtain ⟨r,a,b,val⟩ := yields.sumUsize (by rw [sums]; exact few)
  have : n = r := by
    rcases three with h | h
    · exact YieldLoop.same_value (h.symm.trans a)
    · exact YieldLoop.same_value (h.symm.trans b)
  rw [this,val,sums]

private theorem total_filter (ls : List Library) : total (ls.filter fun l => !l.versions.val.isEmpty) = total ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    unfold total at *
    cases e : l.versions.val with
    | nil => simp [e,ih]
    | cons v vs => simp [e,ih]

private theorem trims_less (used bare : std.collections.hash.set.HashSet Std.U16) (ls : List Library) : total (ls.map (trim used bare)) ≤ total ls ∧
    (total (ls.map (trim used bare)) = total ls → ∀ l ∈ ls, ∀ v ∈ l.versions.val, stays used bare v = true) := by
  induction ls with
  | nil => simp [total]
  | cons l ls ih =>
    have len : (trim used bare l).versions.val.length = (l.versions.val.filter (stays used bare)).length := by
      simp only [trim]; rw [alloc.vec.Vec.from_val]
    have le := List.length_filter_le (stays used bare) l.versions.val
    unfold total at *
    simp only [List.map_cons,List.sum_cons,len]
    refine ⟨by omega,fun eq m hm v hv => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.length_filter_eq_length_iff.mp (by omega) v hv
    · exact ih.2 (by omega) m hm v hv

/-- **What stays.** Exactly the versions that a symbol has or that the link requires of itself stay, in their order, and the
libraries that still have one. -/
theorem keep_exact (t : Table) (used : std.collections.hash.set.HashSet Std.U16) (few : total t.libraries.val ≤ Std.Usize.max) : Gives (t.keep used) fun after =>
    after.next = t.next ∧ after.libraries.val = ((t.libraries.val.map (trim used t.bare)).filter fun l => !l.versions.val.isEmpty) ∧
      (after.changed = false → t.changed = false ∧ ∀ l ∈ t.libraries.val, ∀ v ∈ l.versions.val, stays used t.bare v = true) := by
  unfold imports.Requirements.keep
  refine Gives.step fun _ a1 => Gives.step fun _ a2 => Gives.step fun before a3 => Gives.step fun ⟨it,back⟩ e => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value (show ok _ = _ from e))
  refine Gives.step fun out loop => ?_
  have loop := trims _ _ _ _ loop
  refine Gives.step fun v kept => ?_
  have kept := (alloc.vec.Vec.retain_filter _ _ _ (fun l => !l.versions.val.isEmpty) (fun l => by
    change imports.Requirements.keep.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2LibraryBool.call_mut () l = _
    unfold imports.Requirements.keep.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2LibraryBool.call_mut
    cases e : l.versions.val <;> simp [alloc.vec.Vec.is_empty,e])).symm.trans kept
  obtain rfl := YieldLoop.same_value kept
  refine Gives.step fun _ b1 => Gives.step fun _ b2 => Gives.step fun now b3 => ?_
  have view (v : alloc.vec.Vec Library) : (alloc.vec.Vec.deref v).val = v.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have left : (alloc.vec.Vec.from (out.slice.val.filter fun l => !l.versions.val.isEmpty) (by exact (List.length_filter_le _ _).trans out.slice.property)).val =
      (t.libraries.val.map (trim used t.bare)).filter fun l => !l.versions.val.isEmpty := by
    rw [alloc.vec.Vec.from_val]; exact congrArg _ loop
  have less := trims_less used t.bare t.libraries.val
  have one := counted _ () (fun _ => rfl) _ (by rw [view]; exact few) a1 a2 (by first | exact .inl a3 | exact .inr a3)
  have two := counted _ () (fun _ => rfl) _ (by rw [view]; refine Nat.le_trans ?_ few; exact (congrArg total left).trans (total_filter _) ▸ less.1) b1 b2 (by first | exact .inl b3 | exact .inr b3)
  rw [view] at one two
  have two : now.val = total (t.libraries.val.map (trim used t.bare)) := two.trans ((congrArg total left).trans (total_filter _))
  refine Gives.ret ⟨rfl,left,fun quiet => ?_⟩
  have quiet : (t.changed || before != now) = false := quiet
  rw [Bool.or_eq_false_iff] at quiet
  exact ⟨quiet.1,less.2 (by rw [← one,← two]; have : before = now := by simpa using quiet.2
                            rw [this])⟩

#print axioms require_exact
#print axioms keep_exact
#print axioms stays_rule
end RequiredVersions
