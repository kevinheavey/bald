import WasmRaggedRows

/-! Where each function's body went after compression. The compact table and the general one act as the same map. -/
open Aeneas Aeneas.Std Result
open bald_wasm_compress bald_wasm_compress.bald_ragged_table bald_wasm_compress.compress
open bald_wasm_compress.compress.locations
open WasmRaggedRows
namespace WasmLocations
set_option linter.unusedSimpArgs false

/-- A place: where the body starts, and the edits in it. -/
abbrev Place := Nat × List (Std.Usize × Std.I64)

def simple (s : Std.U32) : Option Place := if s.val = 0 then none else some (s.val,[])

def general (l : Option Location) : Option Place := l.map fun l => (l.start.val,l.removed.val)

/-- The place of a function, by object and index. In the compact table, a start of zero is a hole. -/
def view : Locations → Nat → Nat → Option Place
  | .Simple t, r, c => (entry t r c).bind simple
  | .Adjusted t, r, c => (entry t r c).bind general

/-- Whether the table has room for a function. -/
def Has : Locations → Nat → Nat → Prop
  | .Simple t, r, c => (entry t r c).isSome
  | .Adjusted t, r, c => (entry t r c).isSome

def Fine : Locations → Prop
  | .Simple t => Good t
  | .Adjusted t => Good t

theorem at_slice {α} (s : Slice α) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]

/-- `get` finds the place. -/
theorem get_exact {l : Locations} (fine : Fine l) (r c : Std.Usize) : ∃ o, Locations.get l (r,c) = ok o ∧
    o.map (fun v => (v.start.val,v.removed.val)) = view l r.val c.val := by
  cases l with
  | Simple t =>
    obtain ⟨o,run,is⟩ := get_row fine r
    have is := is c.val
    rw [view,← is]
    cases o with
    | none => exact ⟨none,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
    | some s =>
      rw [Option.bind_some]
      cases h : s.val[c.val]? with
      | none => exact ⟨none,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,at_slice,h],rfl⟩
      | some w =>
        rw [Option.bind_some,simple]
        by_cases z : w.val = 0
        · have : (w != 0#u32) = false := by rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq z
          exact ⟨none,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,at_slice,h,lift,core.bool.Bool.then_some,this]; rfl,by simp [z]⟩
        · have : (w != 0#u32) = true := by rw [bne_iff_ne]; exact fun h => z (congrArg _ h)
          exact ⟨_,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,at_slice,h,lift,core.bool.Bool.then_some,this,ite_true]; rfl,by simp [z]; exact List.eq_nil_of_length_eq_zero (by simp)⟩
  | Adjusted t =>
    obtain ⟨o,run,is⟩ := get_row fine r
    have is := is c.val
    rw [view,← is]
    cases o with
    | none => exact ⟨none,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
    | some s =>
      rw [Option.bind_some]
      cases h : s.val[c.val]? with
      | none => exact ⟨none,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,at_slice,h],rfl⟩
      | some w =>
        rw [Option.bind_some,general]
        cases w with
        | none => exact ⟨none,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,at_slice,h,core.option.Option.as_ref],rfl⟩
        | some p => exact ⟨_,by simp only [Locations.get,uncurry,run,bind_ok,core.option.Try.branch,at_slice,h,core.option.Option.as_ref]; rfl,rfl⟩

/-- Two tables act the same. -/
def Acts (l l' : Locations) : Prop := ∀ r c, view l' r c = view l r c ∧ (Has l' r c ↔ Has l r c)

private theorem cloned (t : RaggedTable Std.U32) : RaggedTable.Insts.CoreCloneClone.clone core.clone.CloneU32 t = ok t := by
  obtain ⟨a,run1,rfl⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := t.starts) (fun _ _ => rfl))
  obtain ⟨b,run2,same⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := t.entries.slice) (fun _ _ => rfl))
  subst same
  have run3 : alloc.vec.CloneVec.clone core.clone.CloneU32 t.entries = ok t.entries := (Straight.pass run2 _).trans rfl
  exact (Straight.pass run1 _).trans ((Straight.pass run3 _).trans rfl)

/-- The general table's entry for a start. -/
def lifted (s : Std.U32) : Option Location := if s.val = 0 then none else some ⟨s,.from [] (by simp)⟩

private theorem lift_call (s : Std.U32) : Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation.call_mut () s = ok (lifted s,()) := by
  unfold Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation.call_mut lifted
  by_cases z : s.val = 0
  · have : (s != 0#u32) = false := by rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq z
    simp [this,core.bool.Bool.then,z]
  · have : (s != 0#u32) = true := by rw [bne_iff_ne]; exact fun h => z (congrArg _ h)
    simp only [this,core.bool.Bool.then,ite_true,Locations.insert.closure.closure.Insts.CoreOpsFunctionFnOnceTupleLocation.call_once,
      alloc.boxed.DefaultBoxSlice.default,bind_ok,z,ite_false]
    exact Straight.pass (x := some (⟨s,.from [] (by simp)⟩ : Location))
      (Straight.pass (x := (⟨s,.from [] (by simp)⟩ : Location)) rfl (fun v => ok (some v))) _

/-- The general table has the same places as the compact one. -/
theorem promoted {t : RaggedTable Std.U32} (good : Good t) : ∃ t', RaggedTable.map Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation t () = ok t' ∧
    Good t' ∧ Acts (.Simple t) (.Adjusted t') := by
  have trace := (core.iter.traits.iterator.Iterator.Yields.ofVec t.entries).map
    Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation () lifted (fun x _ => lift_call x)
  obtain ⟨v,run,v_⟩ := trace.collect (by rw [List.length_map]; exact t.entries.property)
  refine ⟨⟨t.starts,v⟩,?_,⟨good.1,?_⟩,?_⟩
  · unfold RaggedTable.map
    have h1 : alloc.vec.IntoIteratorVec.into_iter t.entries = ok t.entries := rfl
    refine (Straight.pass h1 _).trans ?_
    refine (Straight.pass (x := (⟨t.entries,()⟩ : core.iter.adapters.map.Map _ _)) rfl _).trans ?_
    exact (Straight.pass run _).trans rfl
  · intro s m
    change _ ≤ v.val.length
    rw [v_,List.length_map]; exact good.2 s m
  · intro r c
    have same : entry (⟨t.starts,v⟩ : RaggedTable (Option Location)) r c = (entry t r c).map lifted := by
      rw [entry,entry]
      change (match t.starts.val[r]?, t.starts.val[r+1]? with | some i, some j => if c < j.val-i.val then v.val[i.val+c]? else none | _, _ => none) = _
      rw [v_]
      cases t.starts.val[r]? with
      | none => rfl
      | some i =>
        cases t.starts.val[r+1]? with
        | none => rfl
        | some j => by_cases h : c < j.val-i.val <;> simp [h]
    constructor
    · rw [view,view,same]
      cases entry t r c with
      | none => rfl
      | some s => by_cases z : s.val = 0 <;> simp [lifted,general,simple,z]
    · rw [Has,Has,same,Option.isSome_map]

/-- Storing one entry. -/
theorem store {α : Type} {t : RaggedTable α} (good : Good t) (r c : Std.Usize) (x : α) (room : (entry t r.val c.val).isSome) :
    ∃ s back s1, RaggedTable.row_mut t r = ok (s,back) ∧ c.val < s.val.length ∧ Slice.update s c x = ok s1 ∧ Good (back s1) ∧
      ∀ q k, entry (back s1) q k = if q = r.val ∧ k = c.val then some x else entry t q k := by
  have h : r.val+1 < t.starts.val.length := by
    by_contra h
    rw [entry,List.getElem?_eq_none (i := r.val+1) (by omega)] at room
    cases e : t.starts.val[r.val]? <;> rw [e] at room <;> simp at room
  obtain ⟨s,back,_,run,s_,put⟩ := lend good r h
  have inside : c.val < s.val.length := by
    rw [← s_] at room
    by_contra h; rw [List.getElem?_eq_none (by omega)] at room; simp at room
  obtain ⟨s1,upd,s1_⟩ := Straight.result (Slice.update_spec s c x inside)
  have s1_ : s1.val = s.val.set c.val x := by rw [s1_]; simp
  obtain ⟨good',_,is⟩ := put s1 (by rw [s1_,List.length_set])
  refine ⟨s,back,s1,run,inside,upd,good',?_⟩
  intro q k
  rw [is,s1_]
  by_cases h1 : q = r.val
  · subst h1
    by_cases h2 : k = c.val
    · subst h2; simp [inside]
    · simp [h2,List.getElem?_set,show ¬ c.val = k from fun e => h2 e.symm,s_]
  · simp [h1]

/-- `insert` sets the place of one function and keeps the others, whatever the place needs of the table. -/
theorem insert_exact {l : Locations} (fine : Fine l) (r c : Std.Usize) (p : Location) (room : Has l r.val c.val) :
    ∃ l', Locations.insert l (r,c) p = ok l' ∧ Fine l' ∧ (∀ q k, Has l' q k ↔ Has l q k) ∧
      ∀ q k, view l' q k = if q = r.val ∧ k = c.val then some (p.start.val,p.removed.val) else view l q k := by
  -- The table that gets the entry: the general one if the compact one cannot hold it.
  obtain ⟨m,pre,fine',acts,holds⟩ : ∃ m, (if p.start = 0#u32 then do
        let t ← (match l with
          | .Simple t => do
            let u ← RaggedTable.Insts.CoreCloneClone.clone core.clone.CloneU32 t
            RaggedTable.map Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation u ()
          | .Adjusted t => ok t)
        ok (Locations.Adjusted t)
      else do
        let b ← core.slice.Slice.is_empty p.removed
        if b then ok l else do
          let t ← (match l with
            | .Simple t => do
              let u ← RaggedTable.Insts.CoreCloneClone.clone core.clone.CloneU32 t
              RaggedTable.map Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation u ()
            | .Adjusted t => ok t)
          ok (Locations.Adjusted t)) = ok m ∧ Fine m ∧ Acts l m ∧ ((∃ t, m = .Simple t) → p.start.val ≠ 0 ∧ p.removed.val = []) := by
    obtain ⟨t',made,fine',acts⟩ : ∃ t', (match l with
          | .Simple t => do
            let u ← RaggedTable.Insts.CoreCloneClone.clone core.clone.CloneU32 t
            RaggedTable.map Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation u ()
          | .Adjusted t => ok t) = ok t' ∧ Good t' ∧ Acts l (.Adjusted t') := by
      cases l with
      | Simple t =>
        obtain ⟨t',run,good,acts⟩ := promoted fine
        exact ⟨t',(Straight.pass (cloned t) _).trans run,good,acts⟩
      | Adjusted t => exact ⟨t,rfl,fine,fun _ _ => ⟨rfl,Iff.rfl⟩⟩
    have general_ : (do
        let t ← (match l with
          | .Simple t => do
            let u ← RaggedTable.Insts.CoreCloneClone.clone core.clone.CloneU32 t
            RaggedTable.map Locations.insert.closure.Insts.CoreOpsFunctionFnMutTupleU32OptionLocation u ()
          | .Adjusted t => ok t)
        ok (Locations.Adjusted t)) = ok (.Adjusted t') := Straight.pass made _
    by_cases z : p.start = 0#u32
    · exact ⟨Locations.Adjusted t',(ite_eq_left z).trans general_,fine',acts,by rintro ⟨_,h⟩; cases h⟩
    · have z' : p.start.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      have empty : core.slice.Slice.is_empty p.removed = ok (decide (p.removed.val = [])) := by
        simp [core.slice.Slice.is_empty]
      by_cases e : p.removed.val = []
      · refine ⟨l,?_,fine,fun _ _ => ⟨rfl,Iff.rfl⟩,fun _ => ⟨z',e⟩⟩
        rw [ite_eq_right z]
        refine (Straight.pass empty _).trans ?_
        simp [e]
      · refine ⟨Locations.Adjusted t',?_,fine',acts,by rintro ⟨_,h⟩; cases h⟩
        rw [ite_eq_right z]
        refine (Straight.pass empty _).trans ?_
        simp only [e,decide_false,Bool.false_eq_true,ite_false]
        exact general_
  have room' := (acts r.val c.val).2.mpr room
  -- Then the entry goes there.
  have after {l'} (fine_ : Fine l') (has : ∀ q k, Has l' q k ↔ Has m q k) (is : ∀ q k, view l' q k = if q = r.val ∧ k = c.val then
      some (p.start.val,p.removed.val) else view m q k) (run : Locations.insert l (r,c) p = ok l') : ∃ l', Locations.insert l (r,c) p = ok l' ∧ Fine l' ∧
      (∀ q k, Has l' q k ↔ Has l q k) ∧ ∀ q k, view l' q k = if q = r.val ∧ k = c.val then some (p.start.val,p.removed.val) else view l q k :=
    ⟨l',run,fine_,fun q k => (has q k).trans (acts q k).2,fun q k => by rw [is,(acts q k).1]⟩
  cases m with
  | Simple t =>
    obtain ⟨z,e⟩ := holds ⟨t,rfl⟩
    obtain ⟨s,back,s1,run,inside,upd,good,is⟩ := store fine' r c p.start room'
    refine after (l' := .Simple (back s1)) good ?_ ?_ ?_
    · intro q k
      rw [Has,Has,is]
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h
        exact ⟨fun _ => room',fun _ => rfl⟩
      · exact Iff.rfl
    · intro q k
      rw [view,view,is]
      split
      · simp [simple,z,e]
      · rfl
    · refine (Straight.pass pre _).trans ?_
      refine (Straight.pass run _).trans ?_
      exact (Straight.pass upd _).trans rfl
  | Adjusted t =>
    obtain ⟨s,back,s1,run,inside,upd,good,is⟩ := store fine' r c (some p) room'
    refine after (l' := .Adjusted (back s1)) good ?_ ?_ ?_
    · intro q k
      rw [Has,Has,is]
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h
        exact ⟨fun _ => room',fun _ => rfl⟩
      · exact Iff.rfl
    · intro q k
      rw [view,view,is]
      split <;> rfl
    · refine (Straight.pass pre _).trans ?_
      refine (Straight.pass run _).trans ?_
      obtain ⟨⟨x,put⟩,get,x_,put_⟩ := Straight.result (Slice.index_mut_usize_spec s c inside)
      have same : put x = s := by
        have x_ : x = s.val[c.val] := x_
        have put_ : put = s.set c := put_
        rw [put_,x_]
        apply (Slice.eq_iff ..).mpr
        rw [Slice.set_val_eq,List.set_getElem_self]
      refine (Straight.pass get _).trans ?_
      change (Slice.update (put x) c (some p) >>= _) = _
      rw [same]
      exact (Straight.pass upd _).trans rfl

private theorem set_some {α} : ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => by simp [List.set_opt]
  | _ :: _, 0, _ => by simp [List.set_opt]
  | _ :: l, i+1, x => by simp [List.set_opt,set_some l i x]

private theorem lent {α} (s : Slice α) (c : Std.Usize) : ∃ back, core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s c = ok (s.val[c.val]?,back) ∧
    ∀ x, (back (some x)).val = s.val.set c.val x := by
  refine ⟨s.set_opt c,?_,fun x => by rw [Slice.set_opt_val_eq]; exact set_some s.val c.val x⟩
  have same : s[c]? = s.val[c.val]? := by simp
  change ok (s[c]?,_) = _
  rw [same]

/-- Reading a table with one row changed at one place. -/
private theorem onlyThere {α : Type} {t : RaggedTable α} {s : Slice α} {f : α → Option Place} {r c : Nat} {x : α} {y : Option Place}
    (row : ∀ k, s.val[k]? = entry t r k) (inside : c < s.val.length) (value : f x = y) (q k : Nat) :
    (if q = r then (s.val.set c x)[k]? else entry t q k).bind f = if q = r ∧ k = c then y else (entry t q k).bind f := by
  by_cases h1 : q = r
  · subst h1
    by_cases h2 : k = c
    · subst h2; simp [inside,value]
    · simp [h2,List.getElem?_set,show ¬ c = k from fun e => h2 e.symm,row]
  · simp [h1]

/-- `start_mut` finds the start of a place. Writing another start there changes only that. -/
theorem start_exact {l : Locations} (fine : Fine l) (r c : Std.Usize) : ∃ o back, Locations.start_mut l (r,c) = ok (o,back) ∧
    o.map (·.val) = (view l r.val c.val).map (·.1) ∧
    ∀ s ∈ o, ∀ s' : Std.U32, s'.val ≠ 0 → Fine (back (some s')) ∧
      ∀ q k, view (back (some s')) q k = if q = r.val ∧ k = c.val then (view l r.val c.val).map (fun p => (s'.val,p.2)) else view l q k := by
  cases l with
  | Simple t =>
    obtain ⟨o,back,run,all_,_,put⟩ := get_mut_row fine r
    have is := all_ c.val
    cases o with
    | none =>
      refine ⟨none,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,core.option.FromResidual.from_residual]; rfl,?_,by simp⟩
      rw [view,← is]; rfl
    | some s =>
      have put := put s rfl
      rw [Option.bind_some] at is
      obtain ⟨g,lends,g_⟩ := lent s c
      cases h : s.val[c.val]? with
      | none =>
        rw [h] at lends is
        refine ⟨none,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,lends,core.option.Option.filter_mut]; rfl,?_,by simp⟩
        rw [view,← is]; rfl
      | some w =>
        rw [h] at lends is
        by_cases z : w.val = 0
        · have : (w != 0#u32) = false := by rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq z
          refine ⟨none,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,lends,core.option.Option.filter_mut,
            Locations.start_mut.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Mut1U32Bool.call_once,this,Bool.false_eq_true,ite_false]; rfl,?_,by simp⟩
          rw [view,← is]; simp [simple,z]
        · have : (w != 0#u32) = true := by rw [bne_iff_ne]; exact fun h => z (congrArg _ h)
          refine ⟨some w,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,lends,core.option.Option.filter_mut,
            Locations.start_mut.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Mut1U32Bool.call_once,this,ite_true]; rfl,?_,?_⟩
          · rw [view,← is]; simp [simple,z]
          · intro _ _ s' z'
            have g_ := g_ s'
            obtain ⟨good,_,all⟩ := put (g (some s')) (by rw [g_,List.length_set])
            refine ⟨good,?_⟩
            intro q k
            change (entry (back (some (g (some s')))) q k).bind simple = _
            rw [all,g_]
            obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp h
            rw [onlyThere (y := some (s'.val,[])) all_ inside (by simp [simple,z'])]
            simp only [view,← is,Option.bind_some,simple,z,ite_false,Option.map_some]
  | Adjusted t =>
    obtain ⟨o,back,run,all_,_,put⟩ := get_mut_row fine r
    have is := all_ c.val
    cases o with
    | none =>
      refine ⟨none,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,core.option.FromResidual.from_residual]; rfl,?_,by simp⟩
      rw [view,← is]; rfl
    | some s =>
      have put := put s rfl
      rw [Option.bind_some] at is
      obtain ⟨g,lends,g_⟩ := lent s c
      cases h : s.val[c.val]? with
      | none =>
        rw [h] at lends is
        refine ⟨none,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,lends,core.option.FromResidual.from_residual]; rfl,?_,by simp⟩
        rw [view,← is]; rfl
      | some w =>
        rw [h] at lends is
        cases w with
        | none =>
          refine ⟨none,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,lends,core.option.Option.as_mut,
            core.option.FromResidual.from_residual]; rfl,?_,by simp⟩
          rw [view,← is]; rfl
        | some p =>
          refine ⟨some p.start,_,by simp only [Locations.start_mut,uncurry,run,bind_ok,core.option.Try.branch_mut,lends,core.option.Option.as_mut]; rfl,?_,?_⟩
          · rw [view,← is]; rfl
          · intro _ _ s' _
            have g_ := g_ (some { p with start := s' })
            obtain ⟨good,_,all⟩ := put (g (some (some { p with start := s' }))) (by rw [g_,List.length_set])
            refine ⟨good,?_⟩
            intro q k
            change (entry (back (some (g (some (some { p with start := s' }))))) q k).bind general = _
            rw [all,g_]
            obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp h
            rw [onlyThere (y := some (s'.val,p.removed.val)) all_ inside rfl]
            simp only [view,← is,Option.bind_some,general,Option.map_some]

/-- Moving the bodies `keys` by `delta`, one after the other. There is no result if one has no place or its start needs more
than 32 bits. -/
def moved (delta : Nat) : List (Std.Usize × Std.Usize) → (Nat → Nat → Option Place) → Option (Nat → Nat → Option Place)
  | [], v => some v
  | k :: r, v => (v k.1.val k.2.val).bind fun p => if p.1+delta < 2^32 then
      moved delta r fun q c => if q = k.1.val ∧ c = k.2.val then some (p.1+delta,p.2) else v q c else none

private theorem next_some {α} {s : Slice α} {n x r} (h : s.val.drop n = x :: r) :
    core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok (some x,⟨s,n+1⟩) ∧ s.val.drop (n+1) = r := by
  have less : n < s.val.length := by by_contra c; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons less] at h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  exact ⟨by simp [core.slice.iter.IteratorSliceIter.next,less]; rfl,rfl⟩

private theorem next_none {α} {s : Slice α} {n} (h : s.val.drop n = []) :
    core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok (none,⟨s,n⟩) := by
  have : ¬ n < s.val.length := by have := List.drop_eq_nil_iff.mp h; omega
  simp [core.slice.iter.IteratorSliceIter.next,this]

private theorem shift_run (keys : Slice (Std.Usize × Std.Usize)) (delta : Std.U32) (some_ : delta.val ≠ 0) : ∀ (rest : List (Std.Usize × Std.Usize)) (n : Nat)
    (l : Locations), keys.val.drop n = rest → Fine l → ∃ o l', Locations.try_shift_loop ⟨keys,n⟩ l delta = ok (o,l') ∧
      match moved delta.val rest (view l) with
      | some v => o = .Ok () ∧ Fine l' ∧ view l' = v
      | none => o = .Err .DoesNotFit := by
  intro rest
  induction rest with
  | nil =>
    intro n l here_ fine
    refine ⟨.Ok (),l,?_,rfl,fine,rfl⟩
    unfold Locations.try_shift_loop
    rw [loop.eq_def]
    simp only [Locations.try_shift_loop.body,next_none here_,bind_ok,uncurry]
  | cons k rest ih =>
    intro n l here_ fine
    obtain ⟨next,after⟩ := next_some here_
    obtain ⟨r,c⟩ := k
    obtain ⟨o,back,run,o_,put⟩ := start_exact fine r c
    rw [moved]
    cases o with
    | none =>
      have gone : view l r.val c.val = none := by
        cases h : view l r.val c.val with
        | none => rfl
        | some p => rw [h] at o_; simp at o_
      suffices h : ∃ l', Locations.try_shift_loop ⟨keys,n⟩ l delta = ok (.Err .DoesNotFit,l') by
        obtain ⟨l',h⟩ := h; exact ⟨.Err .DoesNotFit,l',h,by rw [gone]; rfl⟩
      refine ⟨back none,?_⟩
      unfold Locations.try_shift_loop
      rw [loop.eq_def]
      simp only [Locations.try_shift_loop.body,next,bind_ok,uncurry,run,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_tc_ok]
    | some s =>
      obtain ⟨p,found,s_⟩ : ∃ p, view l r.val c.val = some p ∧ s.val = p.1 := by
        cases h : view l r.val c.val with
        | none => rw [h] at o_; simp at o_
        | some p => rw [h] at o_; exact ⟨p,rfl,by simpa using o_⟩
      rw [found,Option.bind_some,← s_]
      have spec := Std.U32.checked_add_bv_spec s delta
      cases e : Std.U32.checked_add s delta with
      | none =>
        rw [e] at spec
        have big : ¬ s.val+delta.val < 2^32 := by have : Std.U32.max < _ := spec; scalar_tac
        suffices h : ∃ l', Locations.try_shift_loop ⟨keys,n⟩ l delta = ok (.Err .DoesNotFit,l') by
          obtain ⟨l',h⟩ := h; exact ⟨.Err .DoesNotFit,l',h,by rw [ite_eq_right big]⟩
        refine ⟨back (some s),?_⟩
        unfold Locations.try_shift_loop
        rw [loop.eq_def]
        simp only [Locations.try_shift_loop.body,next,bind_ok,uncurry,run,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,lift,e,
          core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,bind_tc_ok]
      | some z =>
        rw [e] at spec
        have z_ : z.val = s.val+delta.val := spec.2.1
        have small : s.val+delta.val < 2^32 := by rw [← z_]; exact z.hBounds
        obtain ⟨fine',all⟩ := put s rfl z (by omega)
        have now : view (back (some z)) = fun q k => if q = r.val ∧ k = c.val then some (s.val+delta.val,p.2) else view l q k := by
          funext q k; rw [all,found,z_]; rfl
        obtain ⟨o',l',go,is⟩ := ih (n+1) (back (some z)) after fine'
        rw [now] at is
        refine ⟨o',l',?_,by rw [ite_eq_left small]; exact is⟩
        have body : Locations.try_shift_loop.body delta ⟨keys,n⟩ l = ok (.cont (⟨keys,n+1⟩,back (some z))) := by
          simp only [Locations.try_shift_loop.body,next,bind_ok,uncurry,run,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,lift,e,
            core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
        unfold Locations.try_shift_loop at go ⊢
        rw [loop.eq_def]
        exact (Straight.pass body _).trans go

/-- `try_shift` moves the bodies, or refuses. -/
theorem shift_exact {l : Locations} (fine : Fine l) (keys : Slice (Std.Usize × Std.Usize)) (delta : Std.U32) :
    ∃ o l', Locations.try_shift l keys delta = ok (o,l') ∧ match (if delta.val = 0 then some (view l) else moved delta.val keys.val (view l)) with
      | some v => o = .Ok () ∧ Fine l' ∧ view l' = v
      | none => o = .Err .DoesNotFit := by
  by_cases z : delta.val = 0
  · have : delta = 0#u32 := UScalar.eq_of_val_eq z
    refine ⟨.Ok (),l,by simp only [Locations.try_shift,this,ite_true],?_⟩
    rw [ite_eq_left z]; exact ⟨rfl,fine,rfl⟩
  · have : ¬ delta = 0#u32 := fun h => z (congrArg _ h)
    obtain ⟨o,l',run,is⟩ := shift_run keys delta z keys.val 0 l rfl fine
    refine ⟨o,l',?_,by rw [ite_eq_right z]; exact is⟩
    simp only [Locations.try_shift,this,ite_false]
    exact (Straight.pass (x := (⟨keys,0⟩ : core.slice.iter.Iter _)) rfl _).trans run

/-- `unchanged_row` lends the starts of an object's bodies. There are none once the table is general, so that nobody can write a
start past the edits. -/
theorem row_exact {l : Locations} (fine : Fine l) (r : Std.Usize) : ∃ o back, Locations.unchanged_row l r = ok (o,back) ∧
    ((∃ t, l = .Adjusted t) → o = none) ∧ ∀ s ∈ o, (∀ c, (s.val[c]?).bind simple = view l r.val c) ∧
      ∀ s' : Slice Std.U32, s'.val.length = s.val.length → Fine (back (some s')) ∧
        ∀ q k, view (back (some s')) q k = if q = r.val then (s'.val[k]?).bind simple else view l q k := by
  cases l with
  | Adjusted t => exact ⟨none,_,rfl,fun _ => rfl,by simp⟩
  | Simple t =>
    obtain ⟨o,back,run,all_,_,put⟩ := get_mut_row fine r
    refine ⟨o,_,by simp only [Locations.unchanged_row,run,bind_ok,uncurry]; rfl,by rintro ⟨_,h⟩; (cases h),?_⟩
    intro s m
    obtain rfl : o = some s := m
    refine ⟨fun c => by rw [view,← all_ c]; rfl,?_⟩
    intro s' size
    obtain ⟨good,_,is⟩ := put s rfl s' size
    refine ⟨good,fun q k => ?_⟩
    change (entry (back (some s')) q k).bind simple = _
    rw [is]
    split <;> rfl

#print axioms insert_exact
#print axioms shift_exact
#print axioms row_exact
#print axioms get_exact

end WasmLocations
