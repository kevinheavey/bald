import ParFold
import PartialPicks
import MachoLinkUtil

/-! Which pointers Bald finds in the data of the objects, and what dyld has to do for each. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_link_util
open PartialLoop ParFold
namespace MachoPointerFound
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A request to dyld. -/
inductive Row where
  | slide (r : bald_macho_opcodes.Rebase)
  | bind (r : NamedBind)
  | share (r : bald_macho_opcodes.WeakBind)

/-- All requests, each as often as it is made. -/
def rows (d : DataPointers) : Multiset Row :=
  Multiset.ofList (d.rebases.val.map .slide)+Multiset.ofList (d.direct_binds.val.map .bind)+Multiset.ofList (d.weak_binds.val.map .share)

theorem row_push {d : DataPointers} :
    (∀ r v, alloc.vec.Vec.push d.rebases r = ok v → rows { d with rebases := v } = rows d+{.slide r}) ∧
    (∀ r v, alloc.vec.Vec.push d.direct_binds r = ok v → rows { d with direct_binds := v } = rows d+{.bind r}) ∧
    ∀ r v, alloc.vec.Vec.push d.weak_binds r = ok v → rows { d with weak_binds := v } = rows d+{.share r} := by
  refine ⟨fun r v h => ?_,fun r v h => ?_,fun r v h => ?_⟩ <;> have := pushed _ h <;> simp only [rows,this,List.map_append,List.map_cons,List.map_nil,
    ← Multiset.coe_add,← Multiset.coe_singleton] <;> ac_rfl

/-- What becomes of the pointer that a relocation makes, if anything. -/
def Makes (input : PointerInputs) (o : Std.Usize) (obj : bald_macho_input.MachoObject) (sec : bald_macho_input.MachoSection)
    (start : Std.U64) (p : bald_macho_read.pairs.PairedRelocation) (r : Option Row) : Prop :=
  ∃ asks still, need input o p.reloc = ok asks ∧ stays input sec asks = ok still ∧ if still then r = none else
    ∃ signing address narrow spot, auth_and_addend obj sec p.reloc = ok (.Ok signing) ∧ Sum start (IScalar.hcast .U64 p.reloc.r_address) address ∧
      is_narrow obj sec p.reloc = ok narrow ∧ field_spot input obj sec address asks narrow = ok (.Ok spot) ∧
      match spot, asks with
      | none, _ | _, .Constant => r = none
      | some s, .Own => r = some (.slide ⟨s.1,s.2,signing.map (·.1)⟩)
      | some s, .Import n ordinal => ∃ addend called text weak, bind_addend obj sec p signing = ok (.Ok addend) ∧
          bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names n = ok called ∧
          alloc.slice.Slice.to_vec core.clone.CloneU8 called = ok text ∧
          bald_macho_name_map.NameSet.contains input.weak_imports n = ok weak ∧
          r = some (.bind ⟨n,⟨s.1,s.2,ordinal,text,addend,weak,signing.map (·.1)⟩⟩)
      | some s, .Shared => ∃ addend symbol called text final, bind_addend obj sec p signing = ok (.Ok addend) ∧ (do
          let i ← bald_macho_types.RelocationInfo.symbolnum p.reloc
          let i ← bald_macho_ids.SymbolId.from_raw i
          let i ← bald_macho_ids.SymbolId.index i
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) obj.symbols i) = ok symbol ∧
          bald_macho_input.MachoObject.sym_name obj symbol = ok called ∧ alloc.slice.Slice.to_vec core.clone.CloneU8 called = ok text ∧
          without_thumb obj symbol addend signing.isSome = ok final ∧ r = some (.share ⟨s.1,s.2,text,final,signing.map (·.1)⟩)

private theorem sum_is {x y z : Std.U64} : ((x + y : Result Std.U64) = ok z ∨ (lift (Std.U64.wrapping_add x y) : Result Std.U64) = ok z) → Sum x y z :=
  Or.imp_right same

/-- A question mark goes on only with a value. -/
theorem tried {T E X : Type} {r : core.result.Result T E} {go : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result X} {y : X}
    (h : (core.result.Result.Insts.CoreOpsTry.branch r >>= go) = ok y) (stop : ∀ e, go (.Break (.Err e)) ≠ ok y) : ∃ v, r = .Ok v ∧ go (.Continue v) = ok y := by
  cases r with
  | Ok v => exact ⟨v,rfl,(Straight.pass (r := core.result.Result.Insts.CoreOpsTry.branch (.Ok v)) (x := .Continue v) rfl go).symm.trans h⟩
  | Err e => exact absurd ((Straight.pass (r := core.result.Result.Insts.CoreOpsTry.branch (.Err e)) (x := .Break (.Err e)) rfl go).symm.trans h) (stop e)

/-- The way out of an error. -/
macro "leaves" : tactic => `(tactic| (intro e h; obtain ⟨q,one,h⟩ := bound h; obtain ⟨_,_,one⟩ := bound one; cases same one; cases same h))

theorem made {input : PointerInputs} {o k : Std.Usize} {obj sec} {start : Std.U64} {p} {d d' : DataPointers}
    (object : input.objects.val[o.val]? = some obj) (part : obj.sections.val[k.val]? = some sec)
    (run : add_pointer input o k start p d = ok (.Ok (),d')) : ∃ r, Makes input o obj sec start p r ∧ rows d' = rows d+Multiset.ofList r.toList := by
  have quiet : d = d' → rows d' = rows d+Multiset.ofList (none : Option Row).toList := by rintro rfl; simp
  unfold add_pointer at run
  obtain ⟨obj',h,run⟩ := bound run
  obtain rfl : obj = obj' := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,object] at h
    exact same h
  obtain ⟨sec',h,run⟩ := bound run
  obtain rfl : sec = sec' := by
    have := got _ h
    rw [part] at this
    exact Option.some.inj this
  obtain ⟨_,signed,run⟩ := bound run
  have go_ := tried run (by leaves); clear run; obtain ⟨signing,rfl,run⟩ := go_; dsimp only at run
  obtain ⟨asks,needs,run⟩ := bound run
  obtain ⟨still,rests,run⟩ := bound run
  cases still with
  | true =>
    refine ⟨none,⟨asks,true,needs,rests,rfl⟩,quiet ?_⟩
    simp only [ite_true] at run
    split at run
    · obtain ⟨_,_,run⟩ := bound run
      split at run
      · obtain ⟨_,_,run⟩ := bound run; cases same run
      · exact congrArg Prod.snd (same run)
    · exact congrArg Prod.snd (same run)
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨i,h,run⟩ := bound run
    cases same h
    obtain ⟨address,sum,run⟩ := bound run
    obtain ⟨narrow,thin,run⟩ := bound run
    obtain ⟨_,spotted,run⟩ := bound run
    have go_ := tried run (by leaves); clear run; obtain ⟨spot,rfl,run⟩ := go_; dsimp only at run
    have sum : Sum start (IScalar.hcast .U64 p.reloc.r_address) address := by first
      | exact .inl sum
      | exact .inr (same sum)
    have all {r} (h : match spot, asks with
      | none, _ | _, .Constant => r = none
      | some s, .Own => r = some (.slide ⟨s.1,s.2,signing.map (·.1)⟩)
      | some s, .Import n ordinal => ∃ addend called text weak, bind_addend obj sec p signing = ok (.Ok addend) ∧
          bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names n = ok called ∧
          alloc.slice.Slice.to_vec core.clone.CloneU8 called = ok text ∧
          bald_macho_name_map.NameSet.contains input.weak_imports n = ok weak ∧
          r = some (.bind ⟨n,⟨s.1,s.2,ordinal,text,addend,weak,signing.map (·.1)⟩⟩)
      | some s, .Shared => ∃ addend symbol called text final, bind_addend obj sec p signing = ok (.Ok addend) ∧ (do
          let i ← bald_macho_types.RelocationInfo.symbolnum p.reloc
          let i ← bald_macho_ids.SymbolId.from_raw i
          let i ← bald_macho_ids.SymbolId.index i
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) obj.symbols i) = ok symbol ∧
          bald_macho_input.MachoObject.sym_name obj symbol = ok called ∧ alloc.slice.Slice.to_vec core.clone.CloneU8 called = ok text ∧
          without_thumb obj symbol addend signing.isSome = ok final ∧ r = some (.share ⟨s.1,s.2,text,final,signing.map (·.1)⟩)) :
        Makes input o obj sec start p r := ⟨asks,false,needs,rests,signing,address,narrow,spot,signed,sum,thin,spotted,h⟩
    cases spot with
    | none => exact ⟨none,all rfl,quiet (congrArg Prod.snd (same run))⟩
    | some s =>
      obtain ⟨seg,off⟩ := s
      obtain ⟨auth,mapped,run⟩ := bound run
      have mapped : auth = signing.map (·.1) := by
        cases signing with
        | none => exact (same mapped).symm
        | some s => obtain ⟨_,h,mapped⟩ := bound mapped; cases same h; exact (same mapped).symm
      subst mapped
      cases asks with
      | Constant => exact ⟨none,all rfl,quiet (congrArg Prod.snd (same run))⟩
      | Own =>
        obtain ⟨v,push,run⟩ := bound run
        cases same run
        exact ⟨_,all rfl,row_push.1 _ _ push⟩
      | Import n ordinal =>
        obtain ⟨_,added,run⟩ := bound run
        have go_ := tried run (by leaves); clear run; obtain ⟨addend,rfl,run⟩ := go_; dsimp only at run
        obtain ⟨called,named,run⟩ := bound run
        obtain ⟨text,copied,run⟩ := bound run
        obtain ⟨weak,marked,run⟩ := bound run
        obtain ⟨v,push,run⟩ := bound run
        cases same run
        exact ⟨_,all ⟨addend,called,text,weak,added,named,copied,marked,rfl⟩,
          row_push.2.1 _ _ push⟩
      | Shared =>
        obtain ⟨_,added,run⟩ := bound run
        have go_ := tried run (by leaves); clear run; obtain ⟨addend,rfl,run⟩ := go_; dsimp only at run
        obtain ⟨i1,h1,run⟩ := bound run
        obtain ⟨i2,h2,run⟩ := bound run
        obtain ⟨i3,h3,run⟩ := bound run
        obtain ⟨symbol,h4,run⟩ := bound run
        obtain ⟨called,named,run⟩ := bound run
        obtain ⟨text,copied,run⟩ := bound run
        obtain ⟨final,thumb,run⟩ := bound run
        obtain ⟨v,push,run⟩ := bound run
        cases same run
        exact ⟨_,all ⟨addend,symbol,called,text,final,added,by rw [h1,bind_ok,h2,bind_ok,h3,bind_ok]; exact h4,named,copied,
          by simpa using thumb,rfl⟩,
          row_push.2.2 _ _ push⟩
#print axioms made

def pairs : core.iter.traits.iterator.Iterator bald_macho_read.pairs.PairedRelocations bald_macho_read.pairs.PairedRelocation where
  next := bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next

/-- The relocations of a section, with their pairs. -/
abbrev Reads (s : bald_macho_read.pairs.PairedRelocations) (ps : List bald_macho_read.pairs.PairedRelocation) : Prop :=
  pairs.Yields s ps

/-- Whether Bald takes a relocation of a section for a pointer that dyld may have to fill in. -/
def Pointer (input : PointerInputs) (o k : Std.Usize) (p : bald_macho_read.pairs.PairedRelocation) : Prop :=
  is_pointer input o k p = ok (.Ok true) ∧ owns_fixups input.out_sections input.placements o k = ok true

/-- The number of an object, of its section, and of the relocation there. -/
abbrev Key := Std.Usize × Std.Usize × Nat

/-- A relocation that Bald takes for a pointer, in section `k` of object `o`, which starts at `start`. -/
structure Place (input : PointerInputs) (o k : Std.Usize) (j : Nat) (obj : bald_macho_input.MachoObject) (sec : bald_macho_input.MachoSection) (start : Std.U64)
    (p : bald_macho_read.pairs.PairedRelocation) : Prop where
  object : input.objects.val[o.val]? = some obj
  part : obj.sections.val[k.val]? = some sec
  there : ∃ s ps, pointer_section input o k = ok (some (start,s)) ∧ Reads s ps ∧ ps[j]? = some p
  pointer : Pointer input o k p

/-- What the relocations add that `Some` holds for: at most one request each. -/
structure Gives (input : PointerInputs) (Some : Key → Prop) (d d' : Multiset Row) (es : List (Key × Row)) : Prop where
  rows : d' = d+Multiset.ofList (es.map (·.2))
  once : (es.map (·.1)).Nodup
  own : ∀ e ∈ es, Some e.1 ∧ ∃ obj sec start p, Place input e.1.1 e.1.2.1 e.1.2.2 obj sec start p ∧ Makes input e.1.1 obj sec start p (some e.2)
  all : ∀ o k j obj sec start p, Some (o,k,j) → Place input o k j obj sec start p → ∃ r, Makes input o obj sec start p r ∧ ∀ q, r = some q → ((o,k,j),q) ∈ es

theorem Gives.none_ {input Some d} (no : ∀ o k j obj sec start p, Some (o,k,j) → ¬ Place input o k j obj sec start p) : Gives input Some d d [] :=
  ⟨by simp,by simp,by simp,fun _ _ _ _ _ _ _ h place => absurd place (no _ _ _ _ _ _ _ h)⟩

theorem Gives.then_ {input} {A B C : Key → Prop} {a b c : Multiset Row} {es fs} (h : Gives input A a b es) (h' : Gives input B b c fs)
    (both : ∀ x, C x ↔ A x ∨ B x) (apart : ∀ x, A x → ¬ B x) : Gives input C a c (es++fs) where
  rows := by rw [h'.rows,h.rows,List.map_append,← Multiset.coe_add,add_assoc]
  once := by
    rw [List.map_append,List.nodup_append]
    refine ⟨h.once,h'.once,?_⟩
    rintro x mx y my rfl
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mx
    obtain ⟨f,mf,is⟩ := List.mem_map.mp my
    exact apart _ (h.own e me).1 (is ▸ (h'.own f mf).1)
  own e m := by
    rcases List.mem_append.mp m with m | m
    · exact ⟨(both _).mpr (.inl (h.own e m).1),(h.own e m).2⟩
    · exact ⟨(both _).mpr (.inr (h'.own e m).1),(h'.own e m).2⟩
  all o k j obj sec start p in_ place := by
    rcases (both _).mp in_ with in_ | in_
    · obtain ⟨r,makes,has⟩ := h.all o k j obj sec start p in_ place
      exact ⟨r,makes,fun q e => List.mem_append_left _ (has q e)⟩
    · obtain ⟨r,makes,has⟩ := h'.all o k j obj sec start p in_ place
      exact ⟨r,makes,fun q e => List.mem_append_right _ (has q e)⟩

theorem Gives.of_iff {input} {A B : Key → Prop} {a b : Multiset Row} {es} (h : Gives input A a b es)
    (same_ : ∀ o k j obj sec start p, Place input o k j obj sec start p → (B (o,k,j) ↔ A (o,k,j))) : Gives input B a b es where
  rows := h.rows
  once := h.once
  own e m := by
    obtain ⟨is,obj,sec,start,p,place,rest⟩ := h.own e m
    exact ⟨(same_ _ _ _ _ _ _ _ place).mpr is,obj,sec,start,p,place,rest⟩
  all o k j obj sec start p in_ place := h.all o k j obj sec start p ((same_ _ _ _ _ _ _ _ place).mp in_) place

/-- **What a section adds.** -/
theorem pointed {input : PointerInputs} {o k : Std.Usize} {obj sec} {d d' : DataPointers}
    (object : input.objects.val[o.val]? = some obj) (part : obj.sections.val[k.val]? = some sec)
    (reads : ∀ start s, pointer_section input o k = ok (some (start,s)) → ∃ ps, Reads s ps)
    (run : section_pointers input o k d = ok (.Ok (),d')) : ∃ es, Gives input (fun x => x.1 = o ∧ x.2.1 = k) (rows d) (rows d') es := by
  unfold section_pointers at run
  obtain ⟨found,sect,run⟩ := bound run
  cases found with
  | none =>
    obtain rfl := congrArg Prod.snd (same run)
    refine ⟨[],.none_ ?_⟩
    rintro o' k' j obj' sec' start p ⟨rfl,rfl⟩ place
    obtain ⟨_,_,there,_⟩ := place.there
    rw [sect] at there; cases same there
  | some f =>
    obtain ⟨start,s⟩ := f
    obtain ⟨ps,yields⟩ := reads start s sect
    -- The relocations of this section are those of `ps`.
    have here_ {j : Nat} {obj' sec' start' p} (place : Place input o k j obj' sec' start' p) : obj' = obj ∧ sec' = sec ∧ start' = start ∧ ps[j]? = some p := by
      obtain ⟨s',ps',there,yields',at_⟩ := place.there
      rw [sect] at there
      cases same there
      obtain rfl := yields.unique yields'
      obtain rfl := Option.some.inj (place.object.symm.trans object)
      exact ⟨rfl,Option.some.inj (place.part.symm.trans part),rfl,at_⟩
    let Upto (n : Nat) : Key → Prop := fun x => (x.1 = o ∧ x.2.1 = k) ∧ x.2.2 < n
    let Adds (n : Nat) (e : DataPointers) : Prop := ∃ es, Gives input (Upto n) (rows d) (rows e) es
    suffices Adds ps.length d' by
      obtain ⟨es,gives⟩ := this
      refine ⟨es,gives.of_iff ?_⟩
      rintro o' k' j obj' sec' start' p place
      refine ⟨fun is => ⟨is,?_⟩,fun h => h.1⟩
      obtain ⟨rfl,rfl⟩ := is
      exact (List.getElem?_eq_some_iff.mp (here_ place).2.2.2).1
    obtain ⟨⟨r,d1,b⟩,inner,last⟩ := bound run
    clear run
    obtain ⟨rfl,rfl⟩ : r = .Ok () ∧ d1 = d' := by
      cases b <;> (cases same last; exact ⟨rfl,rfl⟩)
    unfold section_pointers_loop at inner
    have := PartialPicks.sweeps (it := pairs)
      (S := DataPointers × Bool) (pack := fun i s => (s.1,s.2,i))
      (fun rest s => (s.2 = true → owns_fixups input.out_sections input.placements o k = ok true) ∧
        ∃ before, ps = before ++ rest ∧ Adds before.length s.1)
      (fun (r : core.result.Result Unit anyhow.Error × DataPointers × Bool) => r.1 = .Ok () → Adds ps.length r.2.1)
      ?_ ?_ yields (s := (d,false)) ⟨by simp,[],rfl,[],.none_ fun _ _ _ _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)⟩ inner rfl
    · exact this
    · rintro i j p rest ⟨dd,owned⟩ r next ⟨own,before,split_,adds⟩ h
      have h : section_pointers_loop.body input input.text_segment_index input.image_base input.text_vmsize input.no_pie o k start dd owned i = ok r := h
      unfold section_pointers_loop.body at h
      rw [show bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next i = _ from next] at h
      simp only [bind_ok,uncurry_apply_pair] at h
      obtain ⟨t,tested,h⟩ := bound h
      -- One more relocation is done.
      have at_ : ps[before.length]? = some p := by rw [split_]; simp
      have more {e : DataPointers} {es} (one : Gives input (· = (o,k,before.length)) (rows dd) (rows e) es) : ∃ before, ps = before ++ rest ∧ Adds before.length e := by
        obtain ⟨fs,adds⟩ := adds
        refine ⟨before++[p],by simp [split_],_,adds.then_ one ?_ ?_⟩
        · rintro ⟨a,b,c⟩
          simp only [Upto,List.length_append,List.length_singleton,Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl,rfl⟩,lt⟩
            by_cases h : c < before.length
            · exact .inl ⟨⟨rfl,rfl⟩,h⟩
            · exact .inr ⟨rfl,rfl,by omega⟩
          · rintro (⟨⟨rfl,rfl⟩,lt⟩ | ⟨rfl,rfl,rfl⟩)
            · exact ⟨⟨rfl,rfl⟩,by omega⟩
            · exact ⟨⟨rfl,rfl⟩,by omega⟩
        · rintro _ h rfl
          exact Nat.lt_irrefl _ h.2
      cases t with
      | Err e =>
        refine .inr ?_
        obtain ⟨cf,h1,h⟩ := bound h
        cases same h1
        obtain ⟨q,one,h⟩ := bound h
        obtain ⟨_,_,one⟩ := bound one
        cases same one
        exact ⟨_,(same h).symm,nofun⟩
      | Ok t =>
        obtain ⟨cf,h1,h⟩ := bound h
        cases same h1
        cases t with
        | false =>
          refine .inl ⟨(dd,owned),(same h).symm,own,more (es := []) (.none_ ?_)⟩
          rintro _ _ _ obj' sec' start' q h place
          cases h
          obtain rfl := Option.some.inj ((here_ place).2.2.2.symm.trans at_)
          have is := place.pointer.1
          rw [tested] at is
          cases same is
        | true =>
          have go (owns : owns_fixups input.out_sections input.placements o k = ok true) (h : (do
              let (r1,pointers1) ← add_pointer input o k start p dd
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (pointers1,true,j))
              | core.ops.control_flow.ControlFlow.Break residual => do
                let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
                ok (done (r2,pointers1,false))) = ok r) :
              (∃ s' : DataPointers × Bool, r = cont (s'.1,s'.2,j) ∧ (s'.2 = true → owns_fixups input.out_sections input.placements o k = ok true) ∧
                ∃ before, ps = before ++ rest ∧ Adds before.length s'.1) ∨
              ∃ b, r = done b ∧ (b.1 = .Ok () → Adds ps.length b.2.1) := by
            obtain ⟨⟨t,e⟩,added,h⟩ := bound h
            obtain ⟨cf,h1,h⟩ := bound h
            cases t with
            | Err _ =>
              cases same h1
              obtain ⟨q,one,h⟩ := bound h
              obtain ⟨_,_,one⟩ := bound one
              cases same one
              exact .inr ⟨_,(same h).symm,nofun⟩
            | Ok _ =>
              cases same h1
              obtain ⟨r',makes,has⟩ := made object part added
              refine .inl ⟨(e,true),(same h).symm,fun _ => owns,more (es := r'.toList.map ((o,k,before.length),·)) ⟨?_,?_,?_,?_⟩⟩
              · rw [has]; cases r' <;> rfl
              · cases r' <;> simp
              · intro x m
                obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
                obtain rfl := Option.mem_toList.mp mem
                exact ⟨rfl,obj,sec,start,p,⟨object,part,⟨_,ps,sect,yields,at_⟩,tested,owns⟩,makes⟩
              · rintro _ _ _ obj' sec' start' q h place
                cases h
                obtain ⟨rfl,rfl,rfl,there⟩ := here_ place
                obtain rfl := Option.some.inj (there.symm.trans at_)
                exact ⟨r',makes,by rintro q rfl; simp⟩
          cases owned with
          | true => exact go (own rfl) h
          | false =>
            obtain ⟨b,owns,h⟩ := bound h
            cases b with
            | true => exact go owns h
            | false =>
              refine .inr ⟨_,(same h).symm,fun _ => ?_⟩
              obtain ⟨fs,adds⟩ := adds
              refine ⟨fs,adds.of_iff ?_⟩
              rintro a b c obj' sec' start' q place
              have no := place.pointer.2
              refine ⟨fun h => ?_,fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2 (by rw [split_]; simp)⟩⟩
              obtain ⟨⟨rfl,rfl⟩,_⟩ := h
              rw [owns] at no; cases same no
    · rintro i j ⟨dd,owned⟩ r next ⟨_,before,split_,adds⟩ h
      have h : section_pointers_loop.body input input.text_segment_index input.image_base input.text_vmsize input.no_pie o k start dd owned i = ok r := h
      unfold section_pointers_loop.body at h
      rw [show bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next i = _ from next] at h
      simp only [bind_ok,uncurry_apply_pair] at h
      refine ⟨_,(same h).symm,fun _ => ?_⟩
      rw [split_,List.append_nil]; exact adds
#print axioms pointed

/-- The relocations of every section can be read. -/
def Readable (input : PointerInputs) : Prop := ∀ o k start s, pointer_section input o k = ok (some (start,s)) → ∃ ps, Reads s ps

theorem one_section {input : PointerInputs} {o k : Std.Usize} {obj} {d d' : DataPointers} (reads : Readable input)
    (object : input.objects.val[o.val]? = some obj) (inside : k.val < obj.sections.val.length)
    (run : section_pointers input o k d = ok (.Ok (),d')) : ∃ es, Gives input (fun x => x.1 = o ∧ x.2.1 = k) (rows d) (rows d') es :=
  pointed object (List.getElem?_eq_getElem inside) (fun start s => reads o k start s) run

theorem fresh_empty {d : DataPointers} (fresh : DataPointers.Insts.CoreDefaultDefault.default = ok d) : rows d = 0 := by
  unfold DataPointers.Insts.CoreDefaultDefault.default at fresh
  obtain ⟨_,h1,fresh⟩ := bound fresh
  obtain ⟨_,h2,fresh⟩ := bound fresh
  obtain ⟨_,h3,fresh⟩ := bound fresh
  cases same h1; cases same h2; cases same h3; cases same fresh
  simp [rows]

/-- **What an object adds.** -/
theorem one_object {input : PointerInputs} {o : Std.Usize} {obj} {d' : DataPointers} (reads : Readable input)
    (object : input.objects.val[o.val]? = some obj) (run : object_pointers input o = ok (.Ok d')) :
    ∃ d es, rows d = 0 ∧ Gives input (fun x => x.1 = o) (rows d) (rows d') es := by
  unfold object_pointers at run
  obtain ⟨d,fresh,run⟩ := bound run
  obtain ⟨obj',h,run⟩ := bound run
  obtain rfl : obj = obj' := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,object] at h
    exact same h
  suffices ∃ es, Gives input (fun x => x.1 = o) (rows d) (rows d') es from ⟨d,_,fresh_empty fresh,this.choose_spec⟩
  obtain ⟨ks,yields,values⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len obj.sections)
  have inside (k : Std.Usize) : k ∈ ks ↔ k.val < obj.sections.val.length := by
    have : k ∈ ks ↔ k.val ∈ ks.map UScalar.val := by
      constructor
      · exact List.mem_map_of_mem
      · intro h
        obtain ⟨j,mem,e⟩ := List.mem_map.mp h
        rwa [← UScalar.eq_of_val_eq e]
    rw [this,values]
    simp [List.mem_range'_1]
  unfold object_pointers_loop at run
  have done := PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) (S := DataPointers) (pack := Prod.mk)
    (fun rest s => ∃ before, ks = before ++ rest ∧ ∃ es, Gives input (fun x => x.1 = o ∧ x.2.1 ∈ before) (rows d) (rows s) es)
    (fun (r : core.result.Result DataPointers anyhow.Error) => ∀ e, r = .Ok e → ∃ es, Gives input (fun x => x.1 = o ∧ x.2.1 ∈ ks) (rows d) (rows e) es)
    ?_ ?_ yields (s := d) ⟨[],rfl,[],.none_ (by simp)⟩ run d' rfl
  · obtain ⟨es,gives⟩ := done
    refine ⟨es,gives.of_iff ?_⟩
    rintro a k j obj' sec start p place
    refine ⟨fun is => ⟨is,(inside k).mpr ?_⟩,fun h => h.1⟩
    obtain rfl : a = o := is
    obtain rfl := Option.some.inj (place.object.symm.trans object)
    exact (List.getElem?_eq_some_iff.mp place.part).1
  · rintro i j k rest dd r next ⟨before,split_,gives⟩ h
    have h : object_pointers_loop.body input input.text_segment_index input.image_base input.text_vmsize input.no_pie o i dd = ok r := h
    unfold object_pointers_loop.body at h
    rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    obtain ⟨⟨t,e⟩,added,h⟩ := bound h
    obtain ⟨cf,h1,h⟩ := bound h
    cases t with
    | Err _ =>
      cases same h1
      obtain ⟨q,one,h⟩ := bound h
      obtain ⟨_,_,one⟩ := bound one
      cases same one
      exact .inr ⟨_,(same h).symm,nofun⟩
    | Ok _ =>
      cases same h1
      have lt := (inside k).mp (by rw [split_]; simp)
      obtain ⟨es,gives⟩ := gives
      obtain ⟨fs,one⟩ := one_section reads object lt added
      refine .inl ⟨e,(same h).symm,before++[k],by simp [split_],_,gives.then_ one (fun x => ?_) ?_⟩
      · simp only [List.mem_append,List.mem_singleton]; tauto
      · rintro x ⟨_,m⟩ ⟨_,rfl⟩
        have nodup : ks.Nodup := (List.Nodup.of_map _ (values ▸ List.nodup_range'))
        rw [split_] at nodup
        exact (List.nodup_append.mp nodup).2.2 _ m _ List.mem_cons_self rfl
  · rintro i j dd r next ⟨before,split_,gives⟩ h
    have h : object_pointers_loop.body input input.text_segment_index input.image_base input.text_vmsize input.no_pie o i dd = ok r := h
    unfold object_pointers_loop.body at h
    rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    refine ⟨_,(same h).symm,?_⟩
    intro e h
    cases h
    rw [split_,List.append_nil]; exact gives
#print axioms one_object

private theorem extended {T : Type} {v w u : alloc.vec.Vec T} (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v w = ok u) :
    u.val = v.val++w.val := by
  obtain ⟨i,h,run⟩ := bound run
  cases same h
  refine PartialPicks.sweeps (pack := fun i s => (s,i)) (fun rest (s : alloc.vec.Vec T) => s.val++rest = v.val++w.val)
    (fun (u : alloc.vec.Vec T) => u.val = v.val++w.val) ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofVec w) rfl run
  · intro i j y rest s r next here h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨s',push,h⟩ := bound h
    exact .inl ⟨s',(same h).symm,by rw [pushed _ push,← here]; simp⟩
  · intro i j s r next here h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    exact ⟨s,(same h).symm,by simpa using here⟩

theorem joined_rows {v : List DataPointers} {s d : DataPointers} {i} (yields : (core.iter.traits.iterator.IteratorVecIntoIter DataPointers).Yields i v)
    (run : collect_pointers_loop i s = ok d) : rows d = rows s+(v.map rows).sum := by
  unfold collect_pointers_loop at run
  refine PartialPicks.over (fun rest t => rows t+(rest.map rows).sum = rows s+(v.map rows).sum) (fun d => rows d = rows s+(v.map rows).sum) ?_ ?_ yields rfl run
  · intro i j e rest s r next here h
    have h : collect_pointers_loop.body i s = ok r := h
    unfold collect_pointers_loop.body at h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨v1,h1,h⟩ := bound h
    obtain ⟨v2,h2,h⟩ := bound h
    obtain ⟨v3,h3,h⟩ := bound h
    refine ⟨_,(same h).symm,?_⟩
    rw [← here]
    simp only [rows,extended h1,extended h2,extended h3,List.map_append,← Multiset.coe_add,List.map_cons,List.sum_cons]
    ac_rfl
  · intro i j s r next here h
    have h : collect_pointers_loop.body i s = ok r := h
    unfold collect_pointers_loop.body at h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    exact ⟨s,(same h).symm,by simpa using here⟩

/-- **All pointers of a link**: each has its row, and there are no other rows. -/
theorem found {par : bald_par.Par} {input : PointerInputs} {out : DataPointers} (reads : Readable input)
    (run : collect_pointers par input = ok (.Ok out)) : ∃ es, Gives input (fun _ => True) 0 (rows out) es := by
  unfold collect_pointers at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨all,every,run⟩ := bound run
  obtain ⟨cf,h,run⟩ := bound run
  cases all with
  | Err e =>
    cases same h
    obtain ⟨_,_,run⟩ := bound run
    cases same run
  | Ok v =>
    cases same h
    obtain ⟨d,fresh,run⟩ := bound run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨last,joined,run⟩ := bound run
    obtain rfl : last = out := by cases same run; rfl
    have room := input.objects.property
    obtain ⟨ys,num,at_,places⟩ := ParLaws.numbered_ok input.objects.val 0 (by omega)
    have each_ := each_back (ParLaws.collect_fine (ParLaws.gives_enumerate (ParLaws.gives_iter par input.objects) num) _ _ every)
    have len : ys.length = input.objects.val.length := by rw [← at_,List.length_map]
    have second (n : Nat) (h : n < ys.length) : input.objects.val[n]? = some ys[n].2 := by rw [← at_]; simp [h]
    have first (n : Nat) (h : n < ys.length) : ys[n].1.val = n := by
      have := congrArg (·[n]?) places
      simpa [h,show n < input.objects.val.length by omega] using this
    obtain ⟨len',get⟩ := List.forall₂_iff_get.mp each_
    rw [List.length_map] at len'
    -- Each part is what its object adds.
    have part (n : Nat) (h : n < v.val.length) : ∃ es, Gives input (fun x => x.1.val = n) 0 (rows v.val[n]) es := by
      have run := get n (by omega) (by simpa using h)
      simp only [List.get_eq_getElem,List.getElem_map] at run
      have h' : n < ys.length := by omega
      obtain ⟨e,es,empty,gives⟩ := one_object (o := ys[n].1) (obj := ys[n].2) reads (by rw [first n h']; exact second n h') run
      rw [empty] at gives
      refine ⟨es,gives.of_iff fun o k j obj sec start p _ => ⟨fun is => UScalar.eq_of_val_eq (is.trans (first n h').symm),fun is => ?_⟩⟩
      rw [show o = ys[n].1 from is]; exact first n h'
    have parts : ∀ n, (le : n ≤ v.val.length) → ∃ es, Gives input (fun x => x.1.val < n) 0 ((v.val.take n).map rows).sum es := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨[],by simp,by simp,by simp,by simp⟩
      | succ n ih =>
        intro le
        obtain ⟨es,before⟩ := ih (by omega)
        obtain ⟨fs,gives⟩ := part n (by omega)
        refine ⟨es++fs,?_⟩
        rw [List.take_succ_eq_append_getElem (by omega),List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
        refine before.then_ (B := fun x => x.1.val = n) ⟨?_,gives.once,gives.own,gives.all⟩ (fun x => ?_) fun x lt e => ?_
        · rw [gives.rows,zero_add]
        · show x.1.val < n+1 ↔ x.1.val < n ∨ x.1.val = n
          omega
        · exact absurd (show x.1.val = n from e) (Nat.ne_of_lt lt)
    obtain ⟨es,gives⟩ := parts v.val.length (Nat.le_refl _)
    have sum := joined_rows (core.iter.traits.iterator.Iterator.Yields.ofVec v) joined
    rw [fresh_empty fresh,zero_add] at sum
    rw [List.take_length,← sum] at gives
    refine ⟨es,gives.of_iff fun o k j obj sec start p place => ⟨fun _ => ?_,fun _ => trivial⟩⟩
    · have := (List.getElem?_eq_some_iff.mp place.object).1
      show o.val < _
      omega
#print axioms found
end MachoPointerFound
