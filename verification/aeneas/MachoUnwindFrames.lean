import MachoUnwindNamed

/-! What a function needs by its record in `__eh_frame`: whatever the relocations of the record and of its CIE name (`frames_exact`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_graph
open PartialLoop (bound)
open MachoUnwindEdges (Info Object Rows Leads Sorted Orders addr taken)
open MachoUnwindNamed
open alloc.collections.btree.map (BTreeMap)
namespace MachoUnwindFrames
-- Only one of the two modes has an assertion.
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Rec := bald_eh_frame_read.Record
abbrev step := bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next

/-- The iterator gives these records, and perhaps more. -/
inductive Reads : bald_eh_frame_read.Records → List Rec → Prop
  | stop {it} : Reads it []
  | more {it it' : bald_eh_frame_read.Records} {r : Rec} {rs} (now : step it = ok (some (.Ok (.Record r)), it')) (small : r.format = .Dwarf32) (rest : Reads it' rs) : Reads it (r :: rs)

def stop (r : Rec) : Nat := r.offset.val + r.bytes.val.length

/-- From `p` on, the records follow each other. -/
def Chain : Nat → List Rec → Prop
  | _, [] => True
  | p, r :: rs => r.offset.val = p ∧ r.id_offset.val = p + 4 ∧ p + 8 ≤ stop r ∧ stop r ≤ Std.Usize.max ∧ Chain (stop r) rs

/-- Relocation `r` belongs to a record. -/
def In (rel : List Info) (c : Rec) (r : Info) : Prop := r ∈ rel ∧ c.offset.val ≤ addr r ∧ addr r < stop c

/-- Where a relocation is, as `usize`. -/
def place (r : Info) : Nat := (IScalar.hcast .Usize r.r_address : Std.Usize).val

/-- Relocation `r0` names function `n`, and no other of the record comes first. -/
structure Function (x : Object (σ := σ)) (rel : List Info) (sub : Std.U8) (f : Rec) (r0 : Info) (n : Nat) : Prop where
  own : In rel f r0
  plain : kind r0 ≠ sub
  leads : Leads x r0 n
  first : ∀ r, In rel f r → kind r ≠ sub → r0.r_address.val ≤ r.r_address.val ∧ (r.r_address.val = r0.r_address.val → r = r0)

/-- **The function of record `f` goes by its relocations and those of its CIE**, `c`. -/
def Follows (x : Object (σ := σ)) (rel : List Info) (sub : Std.U8) (f c : Rec) (named : Option NamedRow) : Prop :=
  c.id.val = 0 → c.offset.val + f.id.val = f.id_offset.val → (∃ r, In rel c r) → ∀ r0 n, Function x rel sub f r0 n → ∃ row, named = some row ∧
    ∀ r, kind r ≠ sub → In rel c r ∨ In rel f r ∧ place r ≠ f.id_offset.val + 4 → Names row n r

/-! ## Steps of the loop -/

theorem Chain.after {p : Nat} : ∀ {rs : List Rec}, Chain p rs → ∀ c ∈ rs, p ≤ c.offset.val
  | [], _, _, m => by cases m
  | r :: rs, h, c, m => by
    obtain ⟨a, _, b, _, more⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := more.after c m; omega

theorem vec_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  have h : Slice.index_usize v.slice i = ok x := h
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    rw [← ok_injective h]
    exact (Slice.getElem?_Usize_eq _ _).symm.trans e

theorem vec_set {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x back} (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) (y : α) :
    (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨o, b⟩, h1, h⟩ := bound h
  have h1 : Slice.index_mut_usize v.slice i = ok (o, b) := h1
  unfold Slice.index_mut_usize at h1
  obtain ⟨z, _, h1⟩ := bound h1
  cases ok_injective h1
  cases ok_injective h
  show (Slice.set v.slice i y).val = v.slice.val.set i.val y
  simp

theorem same_range {a b : core.ops.range.Range Std.Usize} {t} (h : core.cmp.PartialEq.ne.trait_default (core.ops.range.Range.Insts.CoreCmpPartialEqRange core.cmp.PartialEqUsize) a b = ok t) :
    t = false → a = b := by
  rintro rfl
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have eq (x y : Std.Usize) : core.cmp.PartialEqUsize.eq x y = ok (decide (x = y)) := by simp [core.cmp.PartialEqUsize, liftFun2]
  have h : (do let t ← core.ops.range.Range.Insts.CoreCmpPartialEqRange.eq core.cmp.PartialEqUsize ⟨a1, a2⟩ ⟨b1, b2⟩; ok (¬ t) : Result Bool) = ok false := h
  unfold core.ops.range.Range.Insts.CoreCmpPartialEqRange.eq at h
  simp only [eq, bind_ok, bind_tc_ok] at h
  by_cases h1 : a1 = b1
  · by_cases h2 : a2 = b2
    · rw [h1, h2]
    · simp [h1, h2] at h
  · simp [h1] at h

theorem range_clone (a : core.ops.range.Range Std.Usize) : core.ops.range.CloneRange.clone core.clone.CloneUsize a = ok a := by
  unfold core.ops.range.CloneRange.clone
  simp [core.clone.CloneUsize, core.clone.impls.CloneUsize.clone, liftFun1]

omit [Calls σ] in
/-- The row, made if it isn't there. -/
theorem row_made {named : Option NamedRow} {x : Object (σ := σ)} {row back} (h : named_row named x = ok (row, back)) :
    (∀ y, back y = some y) ∧ ∀ a, named = some a → a = row := by
  unfold named_row core.option.Option.get_or_insert_with at h
  cases named with
  | some a =>
    cases ok_injective h
    exact ⟨fun _ => rfl, fun _ e => (Option.some.inj e).symm⟩
  | none =>
    obtain ⟨y, _, h⟩ := bound h
    cases ok_injective h
    exact ⟨fun _ => rfl, fun _ e => by cases e⟩

/-! ## One turn of the loop -/

abbrev Spans := Cies (core.ops.range.Range Std.Usize)
abbrev LoopState := Rows × Option NamedRow × Slice Info × alloc.vec.Vec Reference × Spans × Cies (alloc.vec.Vec bald_macho_ids.InputSectionId) ×
  Option (Std.Usize × core.ops.range.Range Std.Usize) × bald_eh_frame_read.Records

def Grown (a b : Option NamedRow) : Prop := ∀ x, a = some x → ∃ y, b = some y ∧ Grows x y
theorem Grown.refl {a} : Grown a a := fun x h => ⟨x, h, .refl⟩
theorem Grown.trans {a b c} (h : Grown a b) (g : Grown b c) : Grown a c := fun x hx =>
  let ⟨_, hy, h⟩ := h x hx; let ⟨z, hz, g⟩ := g _ hy; ⟨z, hz, h.trans g⟩

/-- How the CIE of a record is looked up. -/
def Sought (cies : Spans) (last : Option (Std.Usize × core.ops.range.Range Std.Usize)) (r : Rec) (cie : Option (core.ops.range.Range Std.Usize)) : Prop :=
  ∀ c : Std.Usize, c.val + r.id.val = r.id_offset.val → (∃ span, last = some (c, span) ∧ cie = some span) ∨
    BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Std.Usize) core.cmp.OrdUsize core.cmp.OrdUsize cies c = ok cie

/-- What a CIE does. -/
def Common (sub : Std.U8) (relocs : List Info) (r : Rec) (named : Option NamedRow) (cies : Spans) (last : Option (Std.Usize × core.ops.range.Range Std.Usize))
    (named' : Option NamedRow) (cies' : Spans) (last' : Option (Std.Usize × core.ops.range.Range Std.Usize)) : Prop :=
  (relocs = [] ∧ named' = named ∧ cies' = cies ∧ last' = last) ∨
  ∃ (a : NamedRow) (span : core.ops.range.Range Std.Usize) (old : _), named' = some a ∧ last' = some (r.offset, span) ∧
    BTreeMap.insert core.alloc.AllocatorCloneGlobal core.cmp.OrdUsize cies r.offset span = ok (old, cies') ∧
    ∀ q ∈ relocs, kind q ≠ sub → ∃ k : Nat, span.start.val ≤ k ∧ k < span.«end».val ∧ a.relocations.val[k]? = some q

/-- What the record of a function does. -/
def Framed (x : Object (σ := σ)) (scattered : std.collections.hash.map.HashMap (Std.I32 × Std.U32) bald_macho_ids.InputSectionId) (sub : Std.U8) (relocs : Slice Info) (r : Rec) (named : Option NamedRow) (cies : Spans) (last : Option (Std.Usize × core.ops.range.Range Std.Usize))
    (named' : Option NamedRow) : Prop :=
  relocs.val = [] ∨ ∃ refs refs', frame_references x scattered relocs sub refs = ok refs' ∧ (refs'.val = [] ∨ ∃ (at_ : Std.I32) (n : bald_macho_ids.InputSectionId) (more : List Reference) (cie : _),
    refs'.val = (at_, n) :: more ∧ Sought cies last r cie ∧ ∀ span, cie = some span → ∃ a, named' = some a ∧
      (∀ b, named = some b → ∀ (k : Nat) q, span.start.val ≤ k → k < span.«end».val → b.relocations.val[k]? = some q → Names a (UScalar.val n) q) ∧
      ∀ q ∈ relocs.val, kind q ≠ sub → r.id_offset.val + 4 ≤ Std.Usize.max → place q ≠ r.id_offset.val + 4 → Names a (UScalar.val n) q)

omit [Calls σ] in
/-- The CIE of a record is the last one, or in the map. -/
theorem sought_exact {r : Rec} {cies : Spans} {last last1 : Option (Std.Usize × core.ops.range.Range Std.Usize)} {rem rem2 : Slice Info} {it it2 : bald_eh_frame_read.Records} {sought : Option (core.ops.range.Range Std.Usize)}
    (run : (match last with
      | none => do
        let cie1 ← core.option.Option.and_then index_eh_frame.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionRangeUsize (Std.Usize.checked_sub r.id_offset (UScalar.cast .Usize r.id)) cies
        ok (rem, none, it, cie1)
      | some p1 => do
        let b4 ← core.option.PartialEqOption.eq core.cmp.PartialEqUsize (some p1.1) (Std.Usize.checked_sub r.id_offset (UScalar.cast .Usize r.id))
        let cie1 ← if b4 = true then do
            let r2 ← core.ops.range.CloneRange.clone core.clone.CloneUsize p1.2
            ok (some r2)
          else core.option.Option.and_then index_eh_frame.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionRangeUsize (Std.Usize.checked_sub r.id_offset (UScalar.cast .Usize r.id)) cies
        ok (rem, last, it, cie1)) = ok (rem2, last1, it2, sought)) : rem2 = rem ∧ last1 = last ∧ it2 = it ∧ Sought cies last r sought := by
  have value {c : Std.Usize} (h : c.val + r.id.val = r.id_offset.val) : Std.Usize.checked_sub r.id_offset (UScalar.cast .Usize r.id) = some c := by
    have top := r.id_offset.hBounds
    have fits : (UScalar.cast .Usize r.id : Std.Usize).val = r.id.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have := Std.Usize.checked_sub_bv_spec r.id_offset (UScalar.cast .Usize r.id)
    split at this
    · next z e => rw [e]; exact congrArg some (UScalar.eq_of_val_eq (by omega))
    · omega
  have looks {c : Std.Usize} {y} (h : core.option.Option.and_then index_eh_frame.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionRangeUsize (some c) cies = ok y) :
      BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Std.Usize) core.cmp.OrdUsize core.cmp.OrdUsize cies c = ok y := by
    have h : (do let o ← BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Std.Usize) core.cmp.OrdUsize core.cmp.OrdUsize cies c
                 core.option.OptionShared0T.cloned (core.clone.CloneRange core.clone.CloneUsize) o) = ok y := h
    obtain ⟨z, hz, h⟩ := bound h
    rw [hz, ← h]
    cases z with
    | none => rfl
    | some z => simp [core.option.OptionShared0T.cloned, range_clone]
  cases last with
  | none =>
    obtain ⟨y, h, run⟩ := bound run
    cases ok_injective run
    exact ⟨rfl, rfl, rfl, fun c hc => .inr (looks (value hc ▸ h))⟩
  | some p1 =>
    obtain ⟨b, hb, run⟩ := bound run
    obtain ⟨y, h, run⟩ := bound run
    cases ok_injective run
    refine ⟨rfl, rfl, rfl, fun c hc => ?_⟩
    rw [value hc] at hb h
    cases b with
    | true =>
      simp only [ite_true, range_clone, bind_ok, bind_tc_ok] at h
      cases ok_injective h
      have : p1.1 = c := by
        simpa [core.option.PartialEqOption.eq, core.cmp.PartialEqUsize, liftFun2] using hb
      exact .inl ⟨p1.2, by rw [← this], rfl⟩
    | false => exact .inr (looks h)

/-- What an iterator gives is appended. -/
theorem extend_loop {T I : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) : ∀ {v w : alloc.vec.Vec T},
    loop (alloc.vec.Vec.extendStep it) (v, i) = ok w → w.val = v.val ++ xs := by
  induction h with
  | nil stop =>
    intro v w run
    rw [loop.eq_def] at run
    simp [alloc.vec.Vec.extendStep, stop] at run
    rw [run]; simp
  | @cons i j x xs step _ ih =>
    intro v w run
    have go : alloc.vec.Vec.extendStep it (v, i) = (do let out ← alloc.vec.Vec.push v x; ok (.cont (out, j))) := by
      simp [alloc.vec.Vec.extendStep, step]
    rw [loop.eq_def, go] at run
    cases p : alloc.vec.Vec.push v x with
    | ret u =>
      rw [p] at run
      simp only [bind_ok, bind_tc_ok] at run
      rw [ih run, PartialLoop.pushed _ p, List.append_assoc]; rfl
    | _ => simp [p] at run

theorem extended {T I : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) {v w : alloc.vec.Vec T}
    (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket it) v i = ok w) : w.val = v.val ++ xs := by
  unfold alloc.vec.Vec.extend at run
  obtain ⟨j, e, run⟩ := bound run
  cases ok_injective e
  exact extend_loop h run

/-- The relocations of a CIE that the row gets. -/
theorem kept_relocations {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) {sub : Std.U8} (v : alloc.vec.Vec Info) (relocs : Slice Info) {w}
    (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorCopied
      (core.iter.traits.iterator.IteratorSliceIter Info) bald_macho_types.RelocationInfo.Insts.CoreMarkerCopy) index_eh_frame.closure_2.Insts.CoreOpsFunctionFnMutTupleShared8RelocationInfoBool))
      v ⟨⟨⟨relocs, 0⟩⟩, (sub, look)⟩ = ok w) : w.val = v.val ++ relocs.val.filter fun r => kind r != sub := by
  have yields := ((core.iter.traits.iterator.Iterator.Yields.ofSlice relocs 0).copied bald_macho_types.RelocationInfo.Insts.CoreMarkerCopy).filter
    index_eh_frame.closure_2.Insts.CoreOpsFunctionFnMutTupleShared8RelocationInfoBool (sub, look) (fun r => kind r != sub) (fun r _ => by
      show (do let i1 ← bald_macho_types.RelocationInfo.r_type r
               if i1 != sub then do
                 let mo ← bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look
                 let b ← is_scattered mo r
                 ok (¬ b, (sub, look))
               else ok (false, (sub, look)) : Result (Bool × index_eh_frame.closure_2)) = _
      rw [kind_is, at_]
      simp only [bind_ok, bind_tc_ok, solid wide]
      cases kind r != sub <;> rfl)
  rw [List.drop_zero] at yields
  exact extended yields run

theorem appended {v w : alloc.vec.Vec Info} {l : List Info} (h : w.val = v.val ++ l) {q} (mem : q ∈ l) :
    ∃ k : Nat, (alloc.vec.Vec.len v).val ≤ k ∧ k < (alloc.vec.Vec.len w).val ∧ w.val[k]? = some q := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨v.val.length + j, by simp, by simp [h]; omega, ?_⟩
  rw [h, List.getElem?_append_right (by omega)]
  simpa using hj

/-- The relocations of a record that the row gets. -/
theorem own_relocations {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) {sub : Std.U8} {loc : Std.Usize} (v : alloc.vec.Vec Info)
    (relocs : Slice Info) {w} (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorCopied
      (core.iter.traits.iterator.IteratorSliceIter Info) bald_macho_types.RelocationInfo.Insts.CoreMarkerCopy) index_eh_frame.closure_4.Insts.CoreOpsFunctionFnMutTupleShared9RelocationInfoBool))
      v ⟨⟨⟨relocs, 0⟩⟩, (sub, loc, look)⟩ = ok w) : w.val = v.val ++ relocs.val.filter fun r => kind r != sub && place r != loc.val := by
  have yields := ((core.iter.traits.iterator.Iterator.Yields.ofSlice relocs 0).copied bald_macho_types.RelocationInfo.Insts.CoreMarkerCopy).filter
    index_eh_frame.closure_4.Insts.CoreOpsFunctionFnMutTupleShared9RelocationInfoBool (sub, loc, look) (fun r => kind r != sub && place r != loc.val) (fun r _ => by
      show (do let i1 ← bald_macho_types.RelocationInfo.r_type r
               if i1 != sub then do
                 let i3 ← lift (IScalar.hcast .Usize r.r_address)
                 if i3 != loc then do
                   let mo ← bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look
                   let b ← is_scattered mo r
                   ok (¬ b, (sub, loc, look))
                 else ok (false, (sub, loc, look))
               else ok (false, (sub, loc, look)) : Result (Bool × index_eh_frame.closure_4)) = _
      rw [kind_is, at_]
      have same : ((IScalar.hcast .Usize r.r_address : Std.Usize) != loc) = (place r != loc.val) := by
        unfold place; rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
      simp only [lift, bind_ok, bind_tc_ok, solid wide, same]
      cases kind r != sub <;> cases place r != loc.val <;> rfl)
  rw [List.drop_zero] at yields
  exact extended yields run

/-- A new link in front of the list of a function. -/
theorem pushed_link {a : NamedRow} {f h y : Std.Usize} {span : core.ops.range.Range Std.Usize} {v3 set} (h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) a.heads f = ok h)
    (h2 : alloc.vec.Vec.push a.links ⟨span, h⟩ = ok v3) (h3 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize) a.heads f = ok (y, set)) :
    Grows a ⟨set (alloc.vec.Vec.len v3), v3, a.relocations⟩ ∧ ∀ (k : Nat) r, span.start.val ≤ k → k < span.«end».val → a.relocations.val[k]? = some r →
      Names ⟨set (alloc.vec.Vec.len v3), v3, a.relocations⟩ f.val r :=
  linked (vec_at h1) (PartialLoop.pushed _ h2) (by simp) (vec_set h3 _)

/-- **What one turn does.** -/
theorem turn {look : bald_macho_atom_lookup.AtomLookup (σ := σ)} {x : Object (σ := σ)}
    (at_ : bald_macho_atom_lookup.AtomLookup.Insts.CoreOpsDerefDerefMachoObject.deref look = ok x) (wide : x.cputype.val ≠ 12) {o sub scattered}
    {row named remaining references cies direct last it out}
    (run : index_eh_frame_loop0.body look o sub scattered row named remaining references cies direct last it = ok out) :
    (∃ row', out = .done (row', named) ∧ ∀ r it', step it = ok (some (.Ok (.Record r)), it') → r.format ≠ .Dwarf32) ∨
    ∃ r it' e relocs remaining' row' named' refs' cies' direct' last', step it = ok (some (.Ok (.Record r)), it') ∧ bald_eh_frame_read.Record.end r = ok e ∧
      take_before remaining (UScalar.cast .U64 e) = ok (relocs, remaining') ∧ out = .cont (row', named', remaining', refs', cies', direct', last', it') ∧ Grown named named' ∧
      (r.id.val = 0 → Common sub relocs.val r named cies last named' cies' last') ∧
      (r.id.val ≠ 0 → cies' = cies ∧ last' = last ∧ Framed x scattered sub relocs r named cies last named') := by
  unfold index_eh_frame_loop0.body at run
  obtain ⟨⟨entry, it'⟩, now, run⟩ := bound run
  dsimp only [uncurry] at run
  cases entry with
  | none => cases ok_injective run; exact .inl ⟨_, rfl, fun r it' h => by cases ok_injective (now.symm.trans h)⟩
  | some entry =>
  cases entry with
  | Err _ => cases ok_injective run; exact .inl ⟨_, rfl, fun r it' h => by cases ok_injective (now.symm.trans h)⟩
  | Ok entry =>
  cases entry with
  | Terminator _ => cases ok_injective run; exact .inl ⟨_, rfl, fun r it' h => by cases ok_injective (now.symm.trans h)⟩
  | Record r =>
  dsimp only at run
  simp only [bald_eh_frame_read.Record.impl.format, bind_ok, bind_tc_ok] at run
  obtain ⟨b, hb, run⟩ := bound run
  have hb : b = true → r.format ≠ .Dwarf32 := by
    rintro rfl e
    rw [e] at hb
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat, bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat.eq] at hb
  cases b with
  | true =>
    simp only [ite_true] at run
    cases ok_injective run
    exact .inl ⟨_, rfl, fun r' it'' h => by cases ok_injective (now.symm.trans h); exact hb rfl⟩
  | false =>
  right
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨e, he, run⟩ := bound run
  simp only [lift, bind_ok, bind_tc_ok] at run
  obtain ⟨⟨relocs, remaining'⟩, take, run⟩ := bound run
  dsimp only [uncurry] at run
  simp only [bald_eh_frame_read.Record.is_cie, bind_ok, bind_tc_ok, decide_eq_true_eq] at run
  have zero : r.id = 0#u64 ↔ r.id.val = 0 := by rw [UScalar.eq_equiv]; rfl
  by_cases cie : r.id = 0#u64
  · rw [ite_eq_left cie] at run
    obtain ⟨i2, h2, run⟩ := bound run
    cases ok_injective h2
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨direct1, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨direct2, _, run⟩ := bound run
    obtain ⟨b3, h3, run⟩ := bound run
    have h3 : b3 = decide (relocs.val.length = 0) := (ok_injective h3).symm
    cases b3 with
    | true =>
      simp only [ite_true] at run
      cases ok_injective run
      exact ⟨r, it', e, relocs, remaining', _, _, _, _, _, _, now, he, take, rfl, .refl, fun _ => .inl ⟨by simpa using h3.symm, rfl, rfl, rfl⟩, fun no => absurd (zero.mp cie) no⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false, at_, bind_ok, bind_tc_ok] at run
    obtain ⟨⟨a, back⟩, h4, run⟩ := bound run
    obtain ⟨backs, made⟩ := row_made h4
    dsimp only [uncurry] at run
    obtain ⟨c, h5, run⟩ := bound run
    cases ok_injective h5
    obtain ⟨f2, h6, run⟩ := bound run
    cases ok_injective h6
    obtain ⟨v, h7, run⟩ := bound run
    have hv := kept_relocations at_ wide a.relocations relocs h7
    simp only [bald_eh_frame_read.Record.impl.offset, bind_ok, bind_tc_ok, range_clone] at run
    obtain ⟨⟨old, cies1⟩, h8, run⟩ := bound run
    dsimp only [uncurry] at run
    rw [backs] at run
    cases ok_injective run
    refine ⟨r, it', e, relocs, remaining', _, _, _, _, _, _, now, he, take, rfl, fun y hy => ⟨_, rfl, ?_⟩, fun _ => .inr ⟨_, _, old, rfl, rfl, h8, fun q mem plain => ?_⟩, fun no => absurd (zero.mp cie) no⟩
    · cases made y hy
      exact .more hv
    · exact appended hv (List.mem_filter.mpr ⟨mem, by simpa using plain⟩)
  · rw [ite_eq_right cie] at run
    have fde : (r.id != 0#u64) = true := by simpa using cie
    simp only [bald_eh_frame_read.Record.is_fde, bind_ok, bind_tc_ok, fde, ite_true] at run
    obtain ⟨b3, h3, run⟩ := bound run
    have h3 : b3 = decide (relocs.val.length = 0) := (ok_injective h3).symm
    cases b3 with
    | true =>
      simp only [ite_true] at run
      cases ok_injective run
      exact ⟨r, it', e, relocs, remaining', _, _, _, _, _, _, now, he, take, rfl, .refl, fun yes => absurd (zero.mpr yes) cie, fun _ => ⟨rfl, rfl, .inl (by simpa using h3.symm)⟩⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false, at_, bind_ok, bind_tc_ok] at run
    obtain ⟨refs, h4, run⟩ := bound run
    obtain ⟨o1, h5, run⟩ := bound run
    have h5 : o1 = refs.val.head? := by
      have := ok_injective h5
      rw [← this]
      simp [alloc.vec.Vec.deref]
    cases o1 with
    | none =>
      cases ok_injective run
      exact ⟨r, it', e, relocs, remaining', _, _, _, _, _, _, now, he, take, rfl, .refl, fun yes => absurd (zero.mpr yes) cie,
        fun _ => ⟨rfl, rfl, .inr ⟨_, _, h4, .inl (List.head?_eq_none_iff.mp h5.symm)⟩⟩⟩
    | some q =>
    obtain ⟨place_, function⟩ := q
    obtain ⟨more, h5⟩ : ∃ more, refs.val = (place_, function) :: more := by
      cases e : refs.val with
      | nil => rw [e] at h5; cases h5
      | cons a l => rw [e] at h5; cases h5; exact ⟨l, rfl⟩
    dsimp only at run
    simp only [bald_eh_frame_read.Record.impl.id_offset, bald_eh_frame_read.Record.impl.id, lift, bind_ok, bind_tc_ok] at run
    obtain ⟨⟨rem2, last1, it2, sought⟩, h6, go⟩ := bound run
    clear run
    obtain ⟨rfl, rfl, rfl, lookup⟩ := sought_exact h6
    obtain ⟨named1, h7, go⟩ := bound go
    have rest : ∃ row2, out = .cont (row2, named1, rem2, refs, cies, direct, last1, it2) := by
      obtain ⟨_, _, go⟩ := bound go
      obtain ⟨_, _, go⟩ := bound go
      -- Only one of the two modes checks a sum.
      repeat (first | (cases ok_injective go; exact ⟨_, rfl⟩) | (obtain ⟨_, _, go⟩ := bound go))
    obtain ⟨row2, rfl⟩ := rest
    cases sought with
    | none =>
      cases ok_injective h7
      exact ⟨r, it2, e, relocs, rem2, _, _, _, _, _, _, now, he, take, rfl, .refl, fun yes => absurd (zero.mpr yes) cie,
        fun _ => ⟨rfl, rfl, .inr ⟨_, _, h4, .inr ⟨_, _, _, _, h5, lookup, fun _ no => by cases no⟩⟩⟩⟩
    | some span =>
    dsimp only at h7
    obtain ⟨⟨a, back⟩, h8, h7⟩ := bound h7
    obtain ⟨backs, made⟩ := row_made h8
    dsimp only [uncurry] at h7
    first
      | (obtain ⟨loc, hl, h7⟩ := bound h7
         have hl : r.id_offset + 4#usize = ok loc := hl)
      | generalize hl : Std.Usize.wrapping_add r.id_offset 4#usize = loc at h7
    have locs : r.id_offset.val + 4 ≤ Std.Usize.max → loc.val = r.id_offset.val + 4 := fun small => by
      obtain ⟨z, plus, wrap, is⟩ := Straight.plusSize r.id_offset 4#usize (by simpa using small)
      have : loc = z := by first | exact ok_injective (hl.symm.trans plus) | exact hl.symm.trans wrap
      rw [this, is]; rfl
    obtain ⟨c, h9, h7⟩ := bound h7
    cases ok_injective h9
    obtain ⟨c, h9, h7⟩ := bound h7
    cases ok_injective h9
    obtain ⟨c, h9, h7⟩ := bound h7
    cases ok_injective h9
    obtain ⟨v, h9, h7⟩ := bound h7
    have hv := own_relocations at_ wide a.relocations relocs h9
    obtain ⟨n, h10, h7⟩ := bound h7
    have hn : n.val = UScalar.val function := by cases ok_injective h10; simp
    obtain ⟨old, h11, h7⟩ := bound h7
    have base : Grown named (some ⟨a.heads, a.links, v⟩) := fun y hy => by cases made y hy; exact ⟨_, rfl, .more hv⟩
    have before (b) (hb : named = some b) {k : Nat} {q} (h : b.relocations.val[k]? = some q) : v.val[k]? = some q := by
      cases made b hb; rw [hv]; exact prefix_at h
    obtain ⟨⟨v1, v2⟩, h12, h7⟩ := bound h7
    -- The relocations of the record itself.
    obtain ⟨step1, own⟩ : Grows ⟨a.heads, a.links, v⟩ ⟨v1, v2, v⟩ ∧ ∀ q ∈ relocs.val, kind q ≠ sub → place q ≠ loc.val → Names ⟨v1, v2, v⟩ (UScalar.val function) q := by
      have there {q} (mem : q ∈ relocs.val) (plain : kind q ≠ sub) (far : place q ≠ loc.val) := appended hv (List.mem_filter.mpr ⟨mem, by simp [plain, far]⟩)
      split at h12
      · obtain ⟨v3, h13, h12⟩ := bound h12
        obtain ⟨⟨y, set⟩, h14, h12⟩ := bound h12
        cases ok_injective h12
        obtain ⟨grows, names⟩ := pushed_link (a := ⟨a.heads, a.links, v⟩) h11 h13 h14
        refine ⟨grows, fun q mem plain far => ?_⟩
        obtain ⟨k, low, high, is⟩ := there mem plain far
        rw [← hn]; exact names k q low high is
      · next same =>
        cases ok_injective h12
        refine ⟨.refl, fun q mem plain far => ?_⟩
        obtain ⟨k, low, high, _⟩ := there mem plain far
        have : alloc.vec.Vec.len a.relocations = alloc.vec.Vec.len v := UScalar.eq_of_val_eq (by simpa using same)
        rw [this] at low; omega
    have finish {b : NamedRow} (is : named1 = some b) (step2 : Grows ⟨v1, v2, v⟩ b)
        (names : ∀ (k : Nat) q, span.start.val ≤ k → k < span.«end».val → v.val[k]? = some q → Names b (UScalar.val function) q) :
        Grown named named1 ∧ ∃ a, named1 = some a ∧
          (∀ b, named = some b → ∀ (k : Nat) q, span.start.val ≤ k → k < span.«end».val → b.relocations.val[k]? = some q → Names a (UScalar.val function) q) ∧
          ∀ q ∈ relocs.val, kind q ≠ sub → r.id_offset.val + 4 ≤ Std.Usize.max → place q ≠ r.id_offset.val + 4 → Names a (UScalar.val function) q :=
      ⟨base.trans fun y hy => by cases hy; exact ⟨b, is, step1.trans step2⟩, b, is, fun c hc k q low high h => names k q low high (before c hc h),
        fun q mem plain small far => step2.names _ _ (own q mem plain (by rw [locs small]; exact far))⟩
    suffices Grown named named1 ∧ ∃ a, named1 = some a ∧
        (∀ b, named = some b → ∀ (k : Nat) q, span.start.val ≤ k → k < span.«end».val → b.relocations.val[k]? = some q → Names a (UScalar.val function) q) ∧
        ∀ q ∈ relocs.val, kind q ≠ sub → r.id_offset.val + 4 ≤ Std.Usize.max → place q ≠ r.id_offset.val + 4 → Names a (UScalar.val function) q from
      ⟨r, it2, e, relocs, rem2, _, _, _, _, _, _, now, he, take, rfl, this.1, fun yes => absurd (zero.mpr yes) cie,
        fun _ => ⟨rfl, rfl, .inr ⟨_, _, h4, .inr ⟨_, _, _, _, h5, lookup, fun _ yes => by cases yes; exact this.2⟩⟩⟩⟩
    have link {i9 v3 y set} (h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1 n = ok i9) (h2 : alloc.vec.Vec.push v2 ⟨span, i9⟩ = ok v3)
        (h3 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1 n = ok (y, set)) (h4 : named1 = some ⟨set (alloc.vec.Vec.len v3), v3, v⟩) := by
      obtain ⟨grows, names⟩ := pushed_link (a := ⟨v1, v2, v⟩) h1 h2 h3
      exact finish h4 grows (hn ▸ names)
    split at h7
    · obtain ⟨i9, h13, h7⟩ := bound h7
      obtain ⟨v3, h14, h7⟩ := bound h7
      obtain ⟨⟨y, set⟩, h15, h7⟩ := bound h7
      exact link h13 h14 h15 (by rw [← ok_injective h7]; exact backs _)
    next same =>
    split at h7
    · obtain ⟨i9, h13, h7⟩ := bound h7
      obtain ⟨v3, h14, h7⟩ := bound h7
      obtain ⟨⟨y, set⟩, h15, h7⟩ := bound h7
      exact link h13 h14 h15 (by rw [← ok_injective h7]; exact backs _)
    next some_ =>
    have some_ : old.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
    obtain ⟨last_, minus, wrap, is⟩ := Straight.minusSize old 1#usize (by show 1 ≤ old.val; omega)
    simp only [minus, wrap, bind_ok, bind_tc_ok] at h7
    obtain ⟨nl, h13, h7⟩ := bound h7
    obtain ⟨b4, h14, h7⟩ := bound h7
    split at h7
    · obtain ⟨i9, h15, h7⟩ := bound h7
      obtain ⟨v3, h16, h7⟩ := bound h7
      obtain ⟨⟨y, set⟩, h17, h7⟩ := bound h7
      exact link h15 h16 h17 (by rw [← ok_injective h7]; exact backs _)
    · next no =>
      -- The CIE is already in front.
      have front := same_range h14 (by simpa using no)
      rw [ite_eq_right same] at h12
      cases ok_injective h12
      refine finish (by rw [← ok_injective h7]; exact backs _) .refl fun k q low high h => ?_
      have at_link := vec_at h13
      rw [is] at at_link
      exact ⟨old, by rw [← hn]; exact vec_at h11, .here some_ at_link (by rw [front]; exact low) (by rw [front]; exact high) h⟩

end MachoUnwindFrames
