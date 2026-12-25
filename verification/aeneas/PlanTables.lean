import PartialLoop
import PlanStep
import PlanRoutes

/-! **What a plan does for relocation tables that changed** (`relocation_parts`, a loop of `build_patch_file`). Such a table is not in the output. Its
section was written anew, or only the symbols of its relocations changed. -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id Fresh got)
namespace PlanTables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Section `t` has its size, its relocation windows and its place in the output, and what its relocations say changed only as far as
`scalar_changes` allows. The words `words` go into the cache, which starts at `blob`: those of each change, in the recorded relocations. -/
structure Rerouted (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (blob : Std.Usize) (incremental : Bool) (t : Std.Usize) (words : List PlanRoutes.Word) : Prop where
  slack : pb.incremental = true ∧ incremental = true
  parts : ∃ (s : Id) (sec : Fresh) (size : Std.U32), bald_input_types.SectionId.from_usize_unchecked t = ok s ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs t = ok sec ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pb.sizes t = ok size ∧ (UScalar.cast .U64 sec.body.len).val = size.val ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash t = ok sec.winhash ∧
    PlanParts.deleted pb s = ok none ∧ (∃ place, PlanStep.job pb s = ok (some (place,UScalar.cast .U64 sec.body.len))) ∧
    ∃ old rela new changes, bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s = ok (some old) ∧ sec.rela = some rela ∧
      bald_input_fingerprint.RelaRecords.bytes rela data = ok (some new) ∧ bald_elf_incr_route.scalar_changes fp.arch old.bytes new = ok (some changes) ∧
      words = PlanRoutes.renamed (blob.val + old.offset.val) changes.val

open PlanStep in
theorem rerouted_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data : Slice Std.U8} {t blob : Std.Usize} {incremental : Bool} {p a b}
    (run : rerouted pb fp data t blob incremental p = ok (some (),a,b)) :
    ∃ words, PlanRoutes.seen a.val = PlanRoutes.seen p.1.val ++ words ∧ Rerouted pb fp data blob incremental t words := by
  have no {α : Type} {x y : α} (h : ok (none,x) = ok (some (),y)) : False := absurd (Prod.mk.inj (ok_injective h)).1 (by simp)
  unfold rerouted at run
  step_ run as s es
  step_ run as sec e_
  step_ run as gone eg
  split at run
  case isFalse => exact (no run).elim
  rename_i slack
  split at run
  case isFalse => exact (no run).elim
  rename_i slack'
  step_ run as len el
  obtain rfl := ok_injective el
  step_ run as size ez
  step_ run as size' el
  obtain rfl := ok_injective el
  split at run
  · exact (no run).elim
  rename_i same
  step_ run as windows ew
  split at run
  · exact (no run).elim
  rename_i same'
  obtain rfl : gone = none := by
    cases gone with
    | none => rfl
    | some _ => exact (no run).elim
  rw [ite_eq_right (by simp [core.option.Option.is_some])] at run
  step_ run as place ep
  step_ run as other eo
  split at run
  · exact (no run).elim
  rename_i here
  simp only [bne_iff_ne,ne_eq,Decidable.not_not] at same same'
  obtain ⟨at_,rfl⟩ : ∃ at_, place = some (at_,UScalar.cast .U64 sec.body.len) := by
    cases place with
    | none => obtain rfl := ok_injective eo; exact absurd rfl here
    | some place =>
      refine ⟨place.1,?_⟩
      unfold core.option.Option.is_none_or at eo
      dsimp only at eo
      unfold rerouted.closure.Insts.CoreOpsFunctionFnOnceTupleShared6PairU64U64Bool.call_once at eo
      step_ eo as w ew'
      obtain rfl := ok_injective ew'
      have e : (place.2 != UScalar.cast .U64 sec.body.len) = other := ok_injective eo
      rw [← e] at here
      simp only [bne_iff_ne,ne_eq,Decidable.not_not] at here
      rw [← here]
  wanted run as old e1
  step_ run as rela' er
  have rela_ : sec.rela = rela' := by simpa [core.option.Option.as_ref] using er
  rcases rela' with _ | rela <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
  · step_ run as c ec
    obtain rfl := ok_injective ec
    exact (no run).elim
  wanted run as new e2
  wanted run as changes e3
  step_ run as _ _a
  obtain ⟨checks,routes⟩ := p
  exact ⟨_,PlanRoutes.route_checks_sound run,⟨slack,slack'⟩,s,sec,size,es,e_,ez,by rw [same]; exact core.convert.num.FromU64U32.from_val_eq size,by rw [same']; exact ew,eg,⟨at_,ep⟩,old,rela,new,changes,e1,rela_,e2,e3,rfl⟩

/-- Table `i` is that of a section that changed in its slot, or of one whose relocations only name other symbols. The words `words` of its records go into the cache. -/
def Settled (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (blob : Std.Usize) (resized : Slice Bool) (incremental : Bool) (i : Std.Usize)
    (words : List PlanRoutes.Word) : Prop :=
  ∃ (s : Id) (t : Std.Usize), alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target i = ok (some s) ∧
    bald_input_types.SectionId.index s = ok t ∧ (Slice.index_usize resized t = ok true ∧ words = [] ∨ Rerouted pb fp data blob incremental t words)

/-- The part `m` for the table in section `i` writes nothing to the output, and writes the table's new hashes to each field that the cache has for them. -/
def Refreshes (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (blob : Std.Usize) (i : Std.Usize) (m : PatchSec) : Prop :=
  m.output = none ∧ ∃ s sec fields, bald_input_types.SectionId.from_usize_unchecked i = ok s ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs i = ok sec ∧
    bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s = ok (some fields) ∧ ∀ hash_ windows_, PlanStep.Renews fields sec blob hash_ windows_ m

omit [Calls σ] in
private theorem refreshed_sound {fields : bald_input_cache_fingerprint.PatchHashFieldOffsets} {sec : Fresh} {blob : Std.Usize} {a b m}
    (first : core.option.Option.map relocation_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize fields.section blob = ok a)
    (second : core.option.Option.map relocation_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize fields.relocation_window blob = ok b)
    (run : refreshed a sec.sechash b sec.winhash = ok m) : m.output = none ∧ ∀ hash_ windows_, PlanStep.Renews fields sec blob hash_ windows_ m := by
  unfold refreshed at run
  step_ run as x ex
  step_ run as y ey
  obtain rfl := ok_injective run
  refine ⟨rfl,fun _ _ => ⟨?_,?_⟩⟩
  · cases f : fields.section with
    | none =>
      rw [f] at first
      obtain rfl := ok_injective first
      obtain rfl := ok_injective ex
      exact .inl rfl
    | some o =>
      rw [f] at first
      obtain ⟨at_,ea,first⟩ := got first
      obtain rfl := ok_injective first
      obtain ⟨m,em,ex⟩ := got ex
      obtain rfl := ok_injective em
      obtain rfl := ok_injective ex
      exact ⟨rfl,o,rfl,PlanParts.sum (a := blob) (b := o) ea (by either)⟩
  · cases f : fields.relocation_window with
    | none =>
      rw [f] at second
      obtain rfl := ok_injective second
      obtain rfl := ok_injective ey
      exact .inl rfl
    | some o =>
      rw [f] at second
      obtain ⟨at_,ea,second⟩ := got second
      obtain rfl := ok_injective second
      obtain ⟨m,em,ey⟩ := got ey
      obtain rfl := ok_injective em
      obtain rfl := ok_injective ey
      exact ⟨rfl,o,rfl,PlanParts.sum (a := blob) (b := o) ea (by either)⟩

theorem Refreshes.quiet {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {blob : Std.Usize} {is : List Std.Usize} {made : List PatchSec}
    (h : List.Forall₂ (Refreshes pb fp blob) is made) : ∀ m ∈ made, m.output = none := by
  induction h with
  | nil => simp
  | cons one _ ih => exact List.forall_mem_cons.mpr ⟨one.1,ih⟩

/-- **The relocation tables that changed.** Each is `Settled`, and has one part, which `Refreshes` its hashes. -/
theorem relocation_parts_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data : Slice Std.U8} {tables : alloc.vec.Vec Std.Usize}
    {resized : Slice Bool} {blob : Std.Usize} {incremental : Bool} {p drifted parts a b drifted'} {all : alloc.vec.Vec PatchSec}
    (run : relocation_parts (pb,fp,data) tables resized blob incremental p (drifted,parts) = ok (some (),a,b,drifted',all)) :
    (∃ made, all.val = parts.val ++ made ∧ List.Forall₂ (Refreshes pb fp blob) tables.val made) ∧
    ∃ words, PlanRoutes.seen a.val = PlanRoutes.seen p.1.val ++ words.flatten ∧ List.Forall₂ (Settled pb fp data blob resized incremental) tables.val words := by
  unfold relocation_parts at run
  step_ run as it ei
  obtain rfl := ok_injective ei
  unfold relocation_parts_loop at run
  have ends := PartialLoop.returns
    (fun x : alloc.vec.Vec Std.Usize × alloc.vec.Vec (Std.Usize × Std.U32) × alloc.vec.Vec bald_elf_incr_route.Change × alloc.vec.Vec Id × alloc.vec.Vec PatchSec =>
      ∃ before made, tables.val = before ++ x.1.val ∧ x.2.2.2.2.val = parts.val ++ made ∧ List.Forall₂ (Refreshes pb fp blob) before made ∧
        ∃ words, PlanRoutes.seen x.2.1.val = PlanRoutes.seen p.1.val ++ words.flatten ∧ List.Forall₂ (Settled pb fp data blob resized incremental) before words)
    (fun r => ∀ a b d all, r = (some (),a,b,d,all) → (∃ made, all.val = parts.val ++ made ∧ List.Forall₂ (Refreshes pb fp blob) tables.val made) ∧
      ∃ words, PlanRoutes.seen a.val = PlanRoutes.seen p.1.val ++ words.flatten ∧ List.Forall₂ (Settled pb fp data blob resized incremental) tables.val words)
    ?_ ⟨[],[],by simp,by simp,.nil,[],by simp,.nil⟩ run
  · exact ends _ _ _ _ rfl
  rintro ⟨it,c1,c2,d,all⟩ r ⟨before,made,rest,sum,renews,words,said,each⟩ body
  dsimp only at rest sum said
  unfold relocation_parts_loop.body at body
  step_ body as ⟨found,it'⟩ ef
  unfold alloc.vec.into_iter.IteratorIntoIter.next at ef
  split at ef
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
    obtain rfl := ok_injective body
    rintro _ _ _ _ ⟨⟩
    have : tables.val = before := by rw [rest,eq,List.append_nil]
    rw [this]
    exact ⟨⟨made,sum,renews⟩,words,said,each⟩
  rename_i i tl eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
  step_ body as s1 e1
  step_ body as t0 et
  rcases t0 with _ | s <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
  · step_ body as c ec
    obtain rfl := ok_injective ec
    obtain rfl := ok_injective body
    rintro _ _ _ _ ⟨⟩
  step_ body as t ei'
  step_ body as big eb
  -- The part that follows, once the section is settled.
  have more {c1' c2 d all' ps ws} {it' : alloc.vec.Vec Std.Usize} (tl_ : it'.val = tl) (ok_ : Slice.index_usize resized t = ok true ∧ ws = [] ∨ Rerouted pb fp data blob incremental t ws)
      (told : PlanRoutes.seen c1'.val = PlanRoutes.seen c1.val ++ ws)
      (fresh : Refreshes pb fp blob i ps) (ep : alloc.vec.Vec.push all ps = ok all') (h : r = cont (it',c1',c2,d,all')) :
      ∃ before made it' c1 c2 d all', r = cont (it',c1,c2,d,all') ∧ tables.val = before ++ it'.val ∧ all'.val = parts.val ++ made ∧ List.Forall₂ (Refreshes pb fp blob) before made ∧
        ∃ words, PlanRoutes.seen c1.val = PlanRoutes.seen p.1.val ++ words.flatten ∧ List.Forall₂ (Settled pb fp data blob resized incremental) before words := by
    refine ⟨before ++ [i],made ++ [ps],it',c1',c2,d,all',h,by rw [rest,eq,tl_]; simp,by rw [PartialLoop.pushed _ ep,sum]; simp,List.rel_append renews (.cons fresh .nil),
      words ++ [ws],by rw [told,said]; simp,List.rel_append each (.cons ⟨s,t,et,ei',ok_⟩ .nil)⟩
  cases big with
  | true =>
    rw [ite_eq_left rfl] at body
    step_ body as f0 ef0
    rcases f0 with _ | fields <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ _ _ _ ⟨⟩
    step_ body as first e5
    step_ body as sec e_
    step_ body as second e6
    step_ body as ps er
    step_ body as all' ep
    obtain ⟨before,made,it',_,_,_,_,rfl,done⟩ := more (alloc.vec.Vec.from_val _ _) (.inl ⟨eb,rfl⟩) (List.append_nil _).symm ⟨(refreshed_sound e5 e6 er).1,s1,sec,fields,e1,e_,ef0,(refreshed_sound e5 e6 er).2⟩ ep (ok_injective body).symm
    exact ⟨before,made,done⟩
  | false =>
    rw [ite_eq_right (by simp)] at body
    step_ body as ⟨u,c1',c2'⟩ e
    rcases u with _ | u <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ _ _ _ ⟨⟩
    obtain ⟨ws,told,again⟩ := rerouted_sound e
    step_ body as _ _a
    step_ body as d' _a
    step_ body as f0 ef0
    rcases f0 with _ | fields <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ _ _ _ ⟨⟩
    step_ body as first e5
    step_ body as sec e_
    step_ body as second e6
    step_ body as ps er
    step_ body as all' ep
    obtain ⟨before,made,it',_,_,_,_,rfl,done⟩ := more (alloc.vec.Vec.from_val _ _) (.inr again) told ⟨(refreshed_sound e5 e6 er).1,s1,sec,fields,e1,e_,ef0,(refreshed_sound e5 e6 er).2⟩ ep (ok_injective body).symm
    exact ⟨before,made,done⟩

#print axioms rerouted_sound
#print axioms relocation_parts_sound

end PlanTables
