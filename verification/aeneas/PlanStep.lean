import PlanVerdict
import PlanParts

/-! **What a plan does for one section** (`planned_section`, the step of `build_patch_file`). It joins the verdict of `inspect` to the part that the
plan then has. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open bald_input_cache_patch_plan.bald_input_patch_compare (Comparison)
open PlanVerdict (Sized Windowed Alone Sound)
open PlanParts (Record Id Fresh got)
namespace PlanStep
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the last link recorded of section `i`. -/
structure Recorded (pb : Record) (i : Std.Usize) (check : bald_input_fingerprint.SectionCheck) (old : Previous) : Prop where
  check : old.check = check
  flags : Slice.index_usize pb.flags i = ok old.flags
  size : pb.sizes.val[i.val]? = some old.size
  hash : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash i = ok old.sechash
  windows : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash i = ok old.winhash

/-- The place and size that the last link gave the section in the output. -/
def job (pb : Record) (s : Id) := std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Id) bald_input_types.SectionId.Insts.CoreCmpEq pb.jobs s

/-- A write of the new value at `field`, or no write if there is no field or the recorded value is the new one already.
Without overflow checks, a sum of offsets wraps. -/
def renewed (field : Option Std.Usize) (old new : Std.U64) (blob : Std.Usize) : Option (Std.Usize × Std.U64) → Prop
  | some (at_,value) => value = new ∧ ∃ o, field = some o ∧ at_.val = (blob.val + o.val) % UScalar.size .Usize
  | none => field = none ∨ old = new

/-- The part renews the hashes of section `i` in the cache, in the fields that `fields` names. The old ones are
`hash_` and `windows_`. -/
structure Renews (fields : bald_input_cache_fingerprint.PatchHashFieldOffsets) (sec : Fresh) (blob : Std.Usize) (hash_ windows_ : Std.U64) (part : PatchSec) : Prop where
  hash : renewed fields.section hash_ sec.sechash blob (part.section_hash.map fun h => (h.offset,h.value))
  windows : renewed fields.relocation_window windows_ sec.winhash blob (part.window_hash.map fun h => (h.offset,h.value))

/-- What each outcome guarantees. A section of its old size that gets a part is no table. `made` are the parts that the step added, `seen` is the comparison with the old file and `kind` the table that the
section is, if any, as in `Asked`. -/
def Planned.Good (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data output : Slice Std.U8) (i : Std.Usize) (s : Id) (sec : Fresh)
    (w : bald_input_patch_spans.union.WindowUnion) (blob : Std.Usize) (incremental : Bool) (old : Previous) (seen : Comparison) (kind : Option Table)
    (made : List PatchSec) : Planned → Prop
  | .Nothing => made = [] ∧ Alone old sec seen
  | .Defer k => made = [] ∧ Sized old sec ∧ kind = some k
  | .Unplaced => ∃ part, made = [part] ∧ part.output = none ∧ job pb s = ok none ∧ Renewed part ∧ (Sized old sec → kind = none)
  -- Same size and same relocation windows, and the part that `restored` makes.
  | .Kept => ∃ part out_off size how o, made = [part] ∧ job pb s = ok (some (out_off,size)) ∧ Windowed old sec ∧
      (how = .Changed ∨ old.check = .Output ∧ how = seen) ∧
      restored pb s sec (out_off,size) (w,how) incremental = ok (some o) ∧ part.output = some o ∧ Renewed part ∧ (Sized old sec → kind = none)
  -- The size or the windows changed, and the part is that of `grown`.
  | .Grown tail routes => ∃ part out_off size g, made = [part] ∧ job pb s = ok (some (out_off,size)) ∧ ¬ Windowed old sec ∧ incremental = true ∧
      grown pb fp data (i,s,sec) (out_off,size) blob output = ok (some g) ∧ part.output = some g.output ∧ tail = g.tail ∧ routes = g.route_changes ∧
      Renewed part ∧ (Sized old sec → kind = none)
where Renewed (part : PatchSec) : Prop :=
  ∃ fields, bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s = ok (some fields) ∧ Renews fields sec blob old.sechash old.winhash part

/-- One of the two operations of the overflow modes. -/
macro "either" : tactic => `(tactic| first | exact Or.inl rfl | exact Or.inr rfl)

omit [Foreign σ] [Calls σ] in
/-- A sum of offsets that returned, with and without overflow checks. -/
theorem sum {a b x : Std.Usize} {r : Result Std.Usize} (h : r = ok x) (added : r = a + b ∨ r = lift (a.wrapping_add b)) :
    x.val = (a.val + b.val) % UScalar.size .Usize := by
  rcases added with rfl | rfl
  · have := UScalar.add_equiv a b
    rw [h] at this
    rw [← this.2.1]
    exact (Nat.mod_eq_of_lt (by rw [UScalar.size]; exact x.hBounds)).symm
  · obtain rfl := ok_injective h
    exact Std.Usize.wrapping_add_val_eq a b

/-- The hashes that the cache has for section `i`, if it has them. -/
structure Hashed (pb : Record) (i : Std.Usize) (hash_ windows_ : Std.U64) : Prop where
  hash : ∀ v, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash i = ok v → hash_ = v
  windows : ∀ v, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash i = ok v → windows_ = v

omit [Foreign σ] [Calls σ] in
/-- The value of a computation, and `d` if it does not return. -/
theorem answer {α : Type} (m : Result α) (d : α) : ∃ v, (∀ x, m = ok x → v = x) ∧ (v = d ∨ m = ok v) := by
  cases m with
  | ret v => exact ⟨v,fun x h => by simpa using h,.inr rfl⟩
  | vis _ _ => exact ⟨d,fun x h => by simp at h,.inl rfl⟩
  | div => exact ⟨d,fun x h => by simp at h,.inl rfl⟩

omit [Calls σ] in
theorem hashed (pb : Record) (i : Std.Usize) : ∃ hash_ windows_, Hashed pb i hash_ windows_ := by
  obtain ⟨a,ha,_⟩ := answer (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash i) 0#u64
  obtain ⟨b,hb,_⟩ := answer (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash i) 0#u64
  exact ⟨a,b,ha,hb⟩

omit [Calls σ] in
theorem Recorded.hashed {pb : Record} {i : Std.Usize} {check} {old : Previous} (was : Recorded pb i check old) : Hashed pb i old.sechash old.winhash :=
  ⟨fun _ h => ok_injective (was.hash.symm.trans h),fun _ h => ok_injective (was.windows.symm.trans h)⟩

omit [Calls σ] in
theorem hashes_sound {pb : Record} {i : Std.Usize} {sec : Fresh} {fields} {blob : Std.Usize} {hash_ windows_ : Std.U64} {a b out}
    (was : Hashed pb i hash_ windows_) (run : new_hashes pb i sec fields blob = ok (a,b)) : Renews fields sec blob hash_ windows_ ⟨out,a,b⟩ := by
  unfold new_hashes at run
  step_ run as first ef
  have one : renewed fields.section hash_ sec.sechash blob (first.map fun h => (h.offset,h.value)) := by
    cases f : fields.section with
    | none => rw [f] at ef; obtain rfl := ok_injective ef; exact .inl rfl
    | some o =>
      rw [f] at ef; dsimp only at ef
      step_ ef as v ev
      obtain rfl := was.hash _ ev
      split at ef
      · step_ ef as x ex
        obtain rfl := ok_injective ef
        exact ⟨rfl,o,rfl,sum ex (by simp)⟩
      · rename_i same
        obtain rfl := ok_injective ef
        simp only [bne_iff_ne,ne_eq,Decidable.not_not] at same
        exact .inr same.symm
  cases f : fields.relocation_window with
  | none =>
    rw [f] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨one,.inl f⟩
  | some o =>
    rw [f] at run; dsimp only at run
    step_ run as v ev
    obtain rfl := was.windows _ ev
    split at run
    · step_ run as x ex
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
      exact ⟨one,rfl,o,f,sum ex (by simp)⟩
    · rename_i same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
      simp only [bne_iff_ne,ne_eq,Decidable.not_not] at same
      exact ⟨one,.inr same.symm⟩

/-- Go on behind a `?` in a function that also returns the parts. -/
macro "wanted" run:ident "as" x:ident e:ident : tactic => `(tactic| (
  step_ $run as o $e
  rcases o with _ | $x <;> (step_ $run as c ec; have ec := ok_injective ec; subst ec; dsimp only at $run:ident)
  on_goal 1 => (
    step_ $run as c ec
    have ec := ok_injective ec
    subst ec
    exact absurd (Prod.mk.inj (ok_injective $run)).1 (by simp))))

/-- What the step asks about a section: `seen` is the answer of `compare_output`, with the place of the section and the deletions in it, if it returns, and
`kind` is the table that the section is. Its number is `s`. -/
structure Asked (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data output : Slice Std.U8) (i : Std.Usize) (s : Id) (sec : Fresh)
    (w : bald_input_patch_spans.union.WindowUnion) (seen : Comparison) (kind : Option Table) : Prop where
  sees : ∀ view place dels x, bald_input_patch_spans.union.WindowUnion.view w = ok view → job pb s = ok place → PlanParts.deleted pb s = ok dels →
    bald_input_cache_patch_plan.bald_input_patch_compare.compare_output view sec data place dels output = ok x → seen = x
  /-- Any other answer than `Changed` is one that it gave. -/
  said : seen = .Changed ∨ ∃ view place dels, bald_input_patch_spans.union.WindowUnion.view w = ok view ∧ job pb s = ok place ∧ PlanParts.deleted pb s = ok dels ∧
    bald_input_cache_patch_plan.bald_input_patch_compare.compare_output view sec data place dels output = ok seen
  knows : ∀ target sym frame, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target i = ok target →
    core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) pb.symtab_idx = ok sym →
    core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) pb.eh_shndx = ok frame →
    kind = if target.isSome then some .Relocations else if sym then some .Symbols else if frame then some .Frames else none
  /-- Which table it is, if it is one. -/
  told : ∀ k, kind = some k → match k with
    | .Relocations => ∃ t, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target i = ok (some t)
    | .Symbols => pb.symtab_idx = some s
    | .Frames => pb.eh_shndx = some s

omit [Foreign σ] [Calls σ] in
private theorem same_id {s : Id} {o : Option Id} (h : core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) o = ok true) : some s = o := by
  cases o with
  | none => simp [core.option.PartialEqOption.eq] at h
  | some t => simpa [core.option.PartialEqOption.eq,bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq] using h

/-- **One section of a plan.** If the step returns a value, it is `Good`, and the step added its part, if any, behind the earlier ones. -/
theorem planned_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8} {i : Std.Usize} {s : Id} {sec : Fresh} {check}
    {w : bald_input_patch_spans.union.WindowUnion} {blob : Std.Usize} {incremental : Bool} {p : Planned} {parts all : alloc.vec.Vec PatchSec}
    (run : planned_section (pb,fp,data,output) (i,s,sec,check) w blob incremental parts = ok (some p,all)) :
    ∃ old seen kind made, Recorded pb i check old ∧ Asked pb fp data output i s sec w seen kind ∧ all.val = parts.val ++ made ∧ Planned.Good pb fp data output i s sec w blob incremental old seen kind made p := by
  unfold planned_section at run
  step_ run as flags e1
  step_ run as size e2
  step_ run as hash e3
  step_ run as windows e4
  wanted run as edit ee
  obtain ⟨seen,sees,said⟩ := answer (planned_section.closure.Insts.CoreOpsFunctionFnOnceTupleComparison.call_once (w,sec,data,pb,s,output) ()) .Changed
  obtain ⟨kind,knows,named⟩ := answer (planned_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionTable.call_once (fp,i,s,pb) ()) none
  have good := PlanVerdict.inspect_said (compares := planned_section.closure.Insts.CoreOpsFunctionFnOnceTupleComparison)
    (tables := planned_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionTable) sees knows ee
  have asks : Asked pb fp data output i s sec w seen kind := by
    refine ⟨fun view place dels x e1 e2 e3 e4 => sees x ?_,said.imp_right fun h => ?_,fun target sym frame e1 e2 e3 => knows _ ?_,fun k is => ?_⟩
    · change (do
        let view ← bald_input_patch_spans.union.WindowUnion.view w
        let place ← job pb s
        let dels ← PlanParts.deleted pb s
        bald_input_cache_patch_plan.bald_input_patch_compare.compare_output view sec data place dels output) = ok x
      rw [e1,bind_ok,e2,bind_ok,e3,bind_ok,e4]
    · change (do
        let view ← bald_input_patch_spans.union.WindowUnion.view w
        let place ← job pb s
        let dels ← PlanParts.deleted pb s
        bald_input_cache_patch_plan.bald_input_patch_compare.compare_output view sec data place dels output) = ok seen at h
      obtain ⟨view,e1,h⟩ := got h
      obtain ⟨place,e2,h⟩ := got h
      obtain ⟨dels,e3,h⟩ := got h
      exact ⟨view,place,dels,e1,e2,e3,h⟩
    · change (do
        let target ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target i
        if target.isSome then ok (some Table.Relocations) else do
          let sym ← core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) pb.symtab_idx
          if sym then ok (some Table.Symbols) else do
            let frame ← core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) pb.eh_shndx
            if frame then ok (some Table.Frames) else ok none) = _
      simp only [e1,e2,e3]
      cases target <;> cases sym <;> cases frame <;> simp
    · subst is
      have h := named.resolve_left (by simp)
      change (do
        let target ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target i
        if target.isSome then ok (some Table.Relocations) else do
          let sym ← core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) pb.symtab_idx
          if sym then ok (some Table.Symbols) else do
            let frame ← core.option.PartialEqOption.eq bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId (some s) pb.eh_shndx
            if frame then ok (some Table.Frames) else ok none) = ok (some k) at h
      obtain ⟨target,e1,h⟩ := got h
      cases target with
      | some t => obtain rfl := Option.some.inj (ok_injective h); exact ⟨t,e1⟩
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at h
        obtain ⟨sym,e2,h⟩ := got h
        cases sym with
        | true => obtain rfl := Option.some.inj (ok_injective h); exact (same_id e2).symm
        | false =>
          simp only [Bool.false_eq_true,ite_false] at h
          obtain ⟨frame,e3,h⟩ := got h
          cases frame with
          | true => obtain rfl := Option.some.inj (ok_injective h); exact (same_id e3).symm
          | false => cases ok_injective h
  have was : Recorded pb i check ⟨check,flags,size,hash,windows⟩ := ⟨rfl,e1,PlanParts.sized e2,e3,e4⟩
  have pushed {x : PatchSec} {v} (h : alloc.vec.Vec.push parts x = ok v) : v.val = parts.val ++ [x] := by
    unfold alloc.vec.Vec.push at h
    simp only at h
    split at h
    · obtain rfl := ok_injective h; simp
    · simp at h
  have done {q v} (h : ok (some q,v) = ok (some p,all)) : q = p ∧ v = all := by
    obtain ⟨a,b⟩ := Prod.mk.inj (ok_injective h); exact ⟨Option.some.inj a,b⟩
  refine ⟨⟨check,flags,size,hash,windows⟩,seen,kind,?_⟩
  cases edit with
  | Skip => obtain ⟨rfl,rfl⟩ := done run; exact ⟨[],was,asks,by simp,rfl,good⟩
  | Defer k => obtain ⟨rfl,rfl⟩ := done run; exact ⟨[],was,asks,by simp,rfl,good⟩
  | Restore how =>
    dsimp only at run
    wanted run as fields ef
    step_ run as ⟨a,b⟩ eh
    step_ run as place ep
    cases place with
    | none =>
      dsimp only at run
      step_ run as v ev
      obtain ⟨rfl,rfl⟩ := done run
      exact ⟨_,was,asks,pushed ev,_,rfl,rfl,ep,⟨fields,ef,hashes_sound was.hashed eh⟩,fun _ => good.2.2.1⟩
    | some place =>
      dsimp only at run
      wanted run as o eo
      step_ run as v ev
      obtain ⟨rfl,rfl⟩ := done run
      exact ⟨_,was,asks,pushed ev,_,place.1,place.2,how,o,rfl,ep,good.1,good.2.2.2,eo,rfl,⟨fields,ef,hashes_sound was.hashed eh⟩,fun _ => good.2.2.1⟩
  | Resize =>
    dsimp only at run
    wanted run as fields ef
    step_ run as ⟨a,b⟩ eh
    step_ run as place ep
    cases place with
    | none =>
      dsimp only at run
      step_ run as v ev
      obtain ⟨rfl,rfl⟩ := done run
      exact ⟨_,was,asks,pushed ev,_,rfl,rfl,ep,⟨fields,ef,hashes_sound was.hashed eh⟩,good.2.2⟩
    | some place =>
      dsimp only at run
      split at run
      · rename_i inc
        wanted run as g eg
        step_ run as v ev
        obtain ⟨rfl,rfl⟩ := done run
        exact ⟨_,was,asks,pushed ev,_,place.1,place.2,g,rfl,ep,good.1,inc,eg,rfl,rfl,rfl,⟨fields,ef,hashes_sound was.hashed eh⟩,good.2.2⟩
      · simp at run

#print axioms hashes_sound
#print axioms planned_sound

end PlanStep
