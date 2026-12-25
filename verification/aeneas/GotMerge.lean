import GotStream
import AllPaths
import LoopRun
/-! What a file adds to the table of the GOT. An address that has a slot of its own among the IFUNCs is left out, and all other demands get their slots
as if they came one by one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types FirstUses SlotPlaces AllPaths
set_option linter.unusedSimpArgs false
namespace GotTables
variable {σ : Type} [Foreign σ] [ForeignCalls σ]
open bald_got_key (GotEntry GotTarget)

/-- The demand stays in this table. -/
def stays (may : GotTarget → Bool) : GotEntry → Bool
  | .Addr target => may target
  | _ => true

/-- The value of the slot does not have the addend of one relocation. The scan for x86-64 asks for no such slot. -/
def plain : GotEntry → Bool
  | .AddrAt _ _ | .DtpOffAt _ _ | .TpOffAt _ _ => false
  | _ => true

/-- One round of a loop, and then the others. -/
theorem looped {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {P : β → Prop}
    (once : Every (body x) fun r => match r with | .cont y => Every (loop body y) P | .done z => P z) : Every (loop body x) P := by
  rw [loop.eq_def]
  exact Every.step fun r run => by
    have := once r run
    cases r with
    | cont y => exact this
    | done z => exact Every.value this

abbrev again {T : Type} (inst : core.ops.function.Fn T GotTarget Bool) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (r : bald_resolve_types.Resolution (σ := σ)) (retain : T) (it : core.slice.iter.Iter GotEntry) (t : GotTable) :=
  got.add_each_loop (σ := σ) inst r it t retain files r.lld_symbol_ranks r.lazy_definitions r.lazy_default_versions r.globals r.values r.file_globals r.shards.maps r.shards.keyed r.start_stop_defined r.start_stop_renamed r.linker_aliases r.defsym_aliases r.has_common r.mixed_tls r.undefined r.undefined_tail r.positional_history r.strong_dynamic_references r.absolute_assigned r.fixed_assigned r.moving_absolute_assigned r.script_symbols r.dso_name_globals r.rejected_symbols r.active_script_provides r.script_locals r.inherited_version_nodes r.original_script_defs r.discarded_dynamic_sizes r.excluded_visibility r.gc_parents r.gc_dead_globals r.undefined_assigned r.script_sections r.cross_ref_sections r.debug_unwraps

private theorem each {T : Type} {inst : core.ops.function.Fn T GotTarget Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {res : bald_resolve_types.Resolution (σ := σ)} {retain : T} {may : GotTarget → Bool} (call : ∀ g b, inst.call retain g = ok b → may g = b) (s : Slice GotEntry) :
    ∀ (todo : List GotEntry) (i : Nat) (l : List GotEntry) (t : GotTable), s.val.drop i = todo → Holds t l → Room t.word.val (l ++ todo.filter (stays may)) →
      (∀ e ∈ todo, plain e = true) → Every (again inst files res retain ⟨s,i⟩ t) fun r => r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ todo.filter (stays may)) := by
  intro todo
  induction todo with
  | nil =>
    intro i l t rest h _ _
    unfold again got.add_each_loop
    refine looped ?_
    simp only [got.add_each_loop.body,LoopRounds.noItem s i rest,bind_ok,uncurry]
    exact Every.value ⟨rfl,Kept.rfl t,by simpa using h⟩
  | cons e todo ih =>
    intro i l t rest h room simple
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i e todo rest
    have simple' := fun x m => simple x (List.mem_cons_of_mem _ m)
    unfold again got.add_each_loop
    refine looped ?_
    simp only [got.add_each_loop.body,next,bind_ok,uncurry]
    have skip (no : stays may e = false) : Every (again inst files res retain ⟨s,i+1⟩ t) fun r => r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ (e::todo).filter (stays may)) := by
      rw [List.filter_cons_of_neg (by simp [no])] at room ⊢
      exact ih (i+1) l t rest' h room simple'
    have take (yes : stays may e = true) : Every (GotTable.add t e) fun u =>
        Every (again inst files res retain ⟨s,i+1⟩ u) fun r => r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ (e::todo).filter (stays may)) := by
      rw [List.filter_cons_of_pos yes] at room ⊢
      have split_ : l ++ e :: todo.filter (stays may) = l ++ [e] ++ todo.filter (stays may) := by simp
      rw [split_] at room ⊢
      obtain ⟨u,run,kept,h'⟩ := h.add e room.before
      intro u' run'
      rw [run] at run'
      cases (ok.injEq .. ▸ run' : u = u')
      exact (ih (i+1) (l++[e]) u rest' h' (by rw [kept.word]; exact room) simple').imp fun r ⟨a,b,c⟩ =>
        ⟨a,kept.trans b,c⟩
    unfold again got.add_each_loop at skip take
    rcases e with target|_|_|_|_|_|_|_|_|_|_|_
    case Addr =>
      refine Every.step fun q run => ?_
      have answer : q = (⟨s,i+1⟩,!may target) := by
        revert run
        refine fun run => (?_ : Every _ fun q => q = (⟨s,i+1⟩,!may target)) q run
        refine Every.step fun b asked => ?_
        rw [call target b asked]
        cases b <;> simp only [bind_ok,ite_true,ite_false,Bool.false_eq_true] <;> exact Every.value rfl
      subst answer
      cases m : may target <;> simp only [Bool.not_true,Bool.not_false,uncurry,ite_true,ite_false,Bool.false_eq_true]
      · exact Every.value (skip m)
      · exact Every.step fun u run => Every.value (take m u run)
    case AddrAt => simp [plain] at simple
    case TpOffAt => simp [plain] at simple
    case DtpOffAt => simp [plain] at simple
    all_goals
      simp only [bind_ok,uncurry,ite_false,Bool.false_eq_true]
      exact Every.step fun u run => Every.value (take rfl u run)

private abbrev names {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool) :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT GotEntry)
    (got.merge.closure_1.Insts.CoreOpsFunctionFnMutTupleShared8GotEntryGlobalId inst)

/-- The next name of a stream of ordinary addresses. Another entry stops the program. -/
private theorem named {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool) (s : Slice GotEntry) (i : Nat) :
    Every ((names inst).iteratorInst.next ⟨⟨s,i⟩,()⟩) fun r => match r.1 with
      | none => s.val.drop i = []
      | some g => ∃ rest, s.val.drop i = .Addr (.Global g) :: rest ∧ r.2 = ⟨⟨s,i+1⟩,()⟩ ∧ s.val.drop (i+1) = rest := by
  show Every (core.iter.adapters.map.Map.next _ _ _) _
  unfold core.iter.adapters.map.Map.next
  cases rest : s.val.drop i with
  | nil =>
    have := LoopRounds.noItem s i rest
    simp only [this,bind_ok,uncurry]
    exact Every.value trivial
  | cons e es =>
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i e es rest
    simp only [next,bind_ok,uncurry,got.merge.closure_1.Insts.CoreOpsFunctionFnMutTupleShared8GotEntryGlobalId.call_mut]
    rcases e with (g|_)|_|_|_|_|_|_|_|_|_|_|_
    case Addr.Global => simp only [bind_ok]; exact Every.value ⟨es,rfl,rfl,rest'⟩
    all_goals exact Every.step fun _ x => by simp at x

private theorem typed {T F : Type} {inst' : core.ops.function.Fn T bald_input_types.GlobalId Bool} {inst : core.ops.function.Fn F bald_input_types.GlobalId Bool}
    {keep : F} {may : GotTarget → Bool} (call : ∀ g b, inst.call keep g = ok b → may (.Global g) = b) (t : GotTable) (s : Slice GotEntry) :
    ∀ (todo : List GotEntry) (i : Nat) (l : List GotEntry) (v n slots), s.val.drop i = todo → Holds (with_ t v n slots) l → Room t.word.val (l ++ todo.filter (stays may)) →
      Every (GotTable.extend_global_targets_loop (names inst') inst ⟨⟨s,i⟩,()⟩ v n t.word keep slots) fun r =>
        r.2.2.val.length = slots.val.length ∧ Holds (with_ t r.1 r.2.1 r.2.2) (l ++ todo.filter (stays may)) := by
  intro todo
  induction todo with
  | nil =>
    intro i l v n slots rest h _
    unfold GotTable.extend_global_targets_loop
    refine looped ?_
    simp only [GotTable.extend_global_targets_loop.body]
    refine Every.step fun r run => ?_
    have := named inst' s i r run
    obtain ⟨o,it⟩ := r
    cases o with
    | none => exact Every.value ⟨rfl,by simpa using h⟩
    | some g => simp [rest] at this
  | cons e todo ih =>
    intro i l v n slots rest h room
    -- One round leaves a table with one demand more or as many, and the rest of the stream.
    have once : Every (GotTable.extend_global_targets_loop.body (names inst') inst t.word keep ⟨⟨s,i⟩,()⟩ v n slots) fun r =>
        ∃ v' n' slots' l', r = .cont (⟨⟨s,i+1⟩,()⟩,v',n',slots') ∧ slots'.val.length = slots.val.length ∧ Holds (with_ t v' n' slots') l' ∧ l' ++ todo.filter (stays may) = l ++ (e::todo).filter (stays may) := by
      unfold GotTable.extend_global_targets_loop.body
      refine Every.step fun r run => ?_
      have := named inst' s i r run
      obtain ⟨o,it⟩ := r
      cases o with
      | none => simp [rest] at this
      | some g =>
        obtain ⟨_,a,b,rest'⟩ := this
        rw [rest] at a; cases a
        simp only at b
        subst b
        simp only [uncurry]
        refine Every.step fun m asked => ?_
        have m_ := call g m asked
        cases m <;> simp only [ite_true,ite_false,Bool.false_eq_true]
        · exact Every.value ⟨v,n,slots,l,rfl,rfl,h,by rw [List.filter_cons_of_neg (by simp [stays,m_])]⟩
        · have split_ : l ++ [.Addr (.Global g)] ++ todo.filter (stays may) = l ++ (.Addr (.Global g) :: todo).filter (stays may) := by
            rw [List.filter_cons_of_pos (by simp [stays,m_])]; simp
          rw [← split_] at room
          simp only [bald_input_types.GlobalId.index,lift,bind_ok]
          by_cases lt : g.val < slots.val.length
          · simp only [lend_cell lt,bind_ok,uncurry,AddressSlot.occupied,AddressSlot.EMPTY]
            by_cases free : slots.val[g.val] = vacant
            · have free' : slots.val[g.val] = core.num.U64.MAX := free
              simp only [free',bne_self_eq_false,ite_false,Bool.false_eq_true]
              obtain ⟨room_,few,_,_⟩ := h.fits room.before (by rw [cell lt,ite_eq_left free])
              obtain ⟨m,sum,sum',vm⟩ := Straight.plus64 n t.word (by change n.val+t.word.val < _ at room_; scalar_tac)
              obtain ⟨w,push,vw⟩ := Straight.result (alloc.vec.Vec.push_spec v (.Addr (.Global g),n) few)
              simp only [push,sum,sum',lift,bind_ok]
              exact Every.value ⟨w,m,_,_,rfl,by simp,cell_new h lt room.before free vw vm,split_⟩
            · have used : (slots.val[g.val] != core.num.U64.MAX) = true := by simpa using (show ¬ slots.val[g.val] = core.num.U64.MAX from free)
              simp only [used,ite_true,set_same lt]
              exact Every.value ⟨v,n,slots,_,rfl,rfl,cell_old h lt room.before free,split_⟩
          · refine Every.step fun x y => ?_
            have : slots.val[g.val]? = none := List.getElem?_eq_none (by omega)
            simp [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,this] at y
    have rest' := (LoopRounds.item s i e todo rest).2.1
    unfold GotTable.extend_global_targets_loop
    refine looped (once.imp ?_)
    rintro _ ⟨v',n',slots',l',rfl,len,h',same⟩
    have := ih (i+1) l' v' n' slots' rest' h' (by rw [same]; exact room)
    rw [same] at this
    unfold GotTable.extend_global_targets_loop at this
    exact this.imp fun r x => ⟨x.1.trans len,x.2⟩

/-- The address of this target keeps its slot here: it is no IFUNC, or the loader chooses the definition, or the output has one address for the IFUNC. -/
noncomputable def retained {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (flags : Slice Std.U8)
    (iplt : bald_iplt_table.IpltTable) (how : bald_elf_types.Arch × Bool × Bool × Bool) (has_ifuncs : Bool) (imported : T) (target : GotTarget) : Bool :=
  open Classical in decide (retain_got_address (core.ops.function.FnShared inst) (files,flags,iplt) target how has_ifuncs imported = ok true)

theorem ifunc_bit : bald_reloc_scan.GF_IFUNC = ok 16#u8 := by
  unfold bald_reloc_scan.GF_IFUNC; rfl

omit [ForeignCalls σ] in
/-- A name that is no IFUNC keeps its slot. -/
theorem retained_plain {T : Type} {inst : core.ops.function.Fn T bald_input_types.GlobalId Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {flags : Slice Std.U8}
    {iplt how has_ifuncs} {imported : T} {g : bald_input_types.GlobalId} (inside : g.val < flags.val.length) (no : flags.val[g.val] &&& 16#u8 = 0#u8) :
    retained inst files flags iplt how has_ifuncs imported (.Global g) = true := by
  obtain ⟨arch,lld,pic,canonical⟩ := how
  have here : Slice.index_usize flags (UScalar.cast .Usize g) = ok flags.val[g.val] := LoopRun.peek (by rw [wide]; exact List.getElem?_eq_getElem inside)
  have : is_ifunc files flags iplt (.Global g) = ok false := by
    simp [is_ifunc,bald_input_types.GlobalId.index,lift,here,ifunc_bit,no]
  simp only [retained,decide_eq_true_eq]
  unfold retain_got_address
  cases has_ifuncs <;> simp [this]

theorem merged {T : Type} {inst : core.ops.function.Fn T bald_input_types.GlobalId Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {res : bald_resolve_types.Resolution (σ := σ)}
    {flags : Slice Std.U8} {iplt : bald_iplt_table.IpltTable} {arch : bald_elf_types.Arch} {lld pic canonical has_ifuncs deferred : Bool} {imported : T} {t : GotTable} {l : List GotEntry}
    (h : Holds t l) (s : Slice GotEntry) (simple : ∀ e ∈ s.val, plain e = true)
    (room : Room t.word.val (l ++ s.val.filter (stays (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported))))
    (flagged : ∀ slots, t.global_addr = some (.Global slots) → slots.val.length ≤ flags.val.length) :
    Every (got.merge inst t s deferred (files,res,flags,iplt) (arch,lld,pic,canonical,has_ifuncs) imported) fun r =>
      r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ s.val.filter (stays (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported))) := by
  generalize keep : retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported = may at room ⊢
  have asked (g : GotTarget) (b : Bool) (run : (got.merge.closure.Insts.CoreOpsFunctionFnTupleGotTargetBool inst).call (files,flags,iplt,arch,lld,pic,canonical,has_ifuncs,imported) g = ok b) :
      may g = b := by
    change retain_got_address (core.ops.function.FnShared inst) (files,flags,iplt) g (arch,lld,pic,canonical) has_ifuncs imported = ok b at run
    rw [← keep]
    unfold retained
    rw [run]
    cases b <;> simp
  -- What is done for the entries if they are no ordinary stream.
  have rest : Every (Bind.bind (GotTable.extend_global_addresses (got.merge.closure_3.Insts.CoreOpsFunctionFnTupleGlobalIdBool inst) t s flags) fun (b,u) =>
      if b then ok (core.result.Result.Ok (),u) else got.add_each (σ := σ) (got.merge.closure.Insts.CoreOpsFunctionFnTupleGotTargetBool inst) u s (files,res)
        (files,flags,iplt,arch,lld,pic,canonical,has_ifuncs,imported)) fun r => r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ s.val.filter (stays may)) := by
    let ordinary : bald_input_types.GlobalId → Bool := fun g => decide (∃ x, flags.val[g.val]? = some x ∧ x &&& 16#u8 = 0#u8)
    have all (yes : taken t ordinary s.val = true) : s.val.filter (stays may) = s.val := by
      refine List.filter_eq_self.2 fun e mem => ?_
      unfold taken at yes
      split at yes
      · have := List.all_eq_true.1 yes e mem
        unfold dense at this
        split at this
        · simp only [Bool.and_eq_true,decide_eq_true_eq,ordinary] at this
          obtain ⟨_,x,here,no⟩ := this
          obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.1 here
          rw [stays,← keep]
          exact retained_plain inside (by rw [is]; exact no)
        · cases this
      · cases yes
    obtain ⟨u,run,kept,h'⟩ := h.stream (may := ordinary) (inst := got.merge.closure_3.Insts.CoreOpsFunctionFnTupleGlobalIdBool inst) (allowed := flags)
      (fun slots is g lt => by
        have inside : g.val < flags.val.length := Nat.lt_of_lt_of_le lt (flagged slots is)
        have here : Slice.index_usize flags (UScalar.cast .Usize g) = ok flags.val[g.val] := LoopRun.peek (by rw [wide]; exact List.getElem?_eq_getElem inside)
        simp [got.merge.closure_3.Insts.CoreOpsFunctionFnTupleGlobalIdBool.call,bald_input_types.GlobalId.index,lift,here,ifunc_bit,ordinary,inside])
      s (fun yes => by rw [all yes] at room; exact room)
    refine Every.known run ?_
    cases yes : taken t ordinary s.val <;> rw [yes] at h'
    · have loop_ := (each (files := files) (res := res) asked s s.val 0 l u (by simp) h' (by rw [kept.word]; exact room) simple).imp fun r ⟨a,b,c⟩ =>
        (⟨a,kept.trans b,c⟩ :
          r.1 = core.result.Result.Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ s.val.filter (stays may)))
      refine Every.either (fun x => by cases x) fun _ => ?_
      unfold got.add_each
      exact Every.known rfl loop_
    · refine Every.value ⟨rfl,kept,?_⟩
      rw [all yes]
      exact h'
  unfold got.merge
  simp only [uncurry]
  cases deferred with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact rest
  | true =>
    simp only [ite_true,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
    refine Every.step fun r run => ?_
    -- Without a dense index the table stays as it is.
    have either : r.1 = true ∧ Kept t r.2 ∧ Holds r.2 (l ++ s.val.filter (stays may)) ∨ r = (false,t) := by
      revert run
      refine fun run => (?_ : Every _ fun r => r.1 = true ∧ Kept t r.2 ∧ Holds r.2 (l ++ s.val.filter (stays may)) ∨ r = (false,t)) r run
      unfold GotTable.extend_global_targets
      rcases dense_ : t.global_addr with _|(slots|slots|slots) <;>
        simp only [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut,lift,bind_ok,uncurry,Option.map_some]
      · exact Every.value (.inr (by cases t; cases dense_; rfl))
      · have h' : Holds (with_ t t.entries t.size slots) l := by unfold with_; rw [← dense_]; exact h
        refine Every.step fun q made => Every.value (.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,?_⟩,?_⟩)
        · have := (typed (fun g b go => asked (.Global g) b go) t s s.val 0 l t.entries t.size slots (by simp) h' room q made).1
          simp [span,this,dense_]
        exact (typed (fun g b go => asked (.Global g) b go) t s s.val 0 l t.entries t.size slots (by simp) h' room q made).2
      · exact Every.value (.inr (by cases t; cases dense_; rfl))
      · exact Every.value (.inr (by cases t; cases dense_; rfl))
    rcases either with ⟨yes,kept,h'⟩ | rfl
    · obtain ⟨b,u⟩ := r
      simp only at yes kept h'
      subst yes
      exact Every.value ⟨rfl,kept,h'⟩
    · exact rest
#print axioms merged
end GotTables
