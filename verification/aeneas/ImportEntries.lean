import LayoutDynImports
import Straight
import AllPaths
import LoopRounds
import ImportKinds
/-! The tables that an import enters: the GOT words that the loader fills, the PLT entries, the copies and the names that only the loader knows. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_imports AllPaths
namespace ImportEntries
variable {σ : Type} [Foreign σ] [ForeignCalls σ]
open bald_input_types (GlobalId)

/-- How one import is reached: whether it has a word in the GOT, and its other slot. -/
abbrev Row := GlobalId × Bool × Slot

def called : Row → Bool
  | (_,_,.Plt _) | (_,_,.RecoveredDirect true) => true
  | _ => false
def published : Row → Bool
  | (_,_,.Plt true) => true
  | _ => false
def copied : Row → Bool
  | (_,_,.Copy) => true
  | _ => false
def symbolic : Row → Bool
  | (_,_,.AbsImport) | (_,_,.RecoveredDirect _) => true
  | _ => false
def recovered : Row → Bool
  | (_,_,.RecoveredDirect _) => true
  | _ => false

/-- The names of the rows that a test picks, in order. -/
def pick (p : Row → Bool) (l : List Row) : List GlobalId := (l.filter p).map (·.1)

theorem pick_push (p : Row → Bool) (l : List Row) (r : Row) : pick p (l++[r]) = if p r then pick p l ++ [r.1] else pick p l := by
  unfold pick
  rw [List.filter_append]
  by_cases h : p r <;> simp [h]

theorem mem_pick {p : Row → Bool} {l : List Row} {g : GlobalId} : g ∈ pick p l ↔ ∃ r ∈ l, p r = true ∧ r.1 = g := by
  simp [pick,and_assoc]

/-- Each table has the imports that need it, in order. -/
structure Entered (t : ClassifiedImports) (canonical : alloc.vec.Vec GlobalId) (l : List Row) : Prop where
  words : t.glob_dat.val = pick (·.2.1) l
  calls : t.plt_syms.val = pick called l
  fixed : canonical.val = pick published l
  copies : t.copies.val.map (·.global) = pick copied l
  symbolic : t.abs_imports.val = pick symbolic l
  recovered : t.recovered_direct.val = pick recovered l

private theorem pushed {T : Type} (v : alloc.vec.Vec T) (x : T) (n : Nat) (h : v.val.length ≤ n) (small : n < 2^32-1) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by have : 2^32-1 ≤ Std.Usize.max := by scalar_tac
                                                   omega))

private theorem fits (v : alloc.vec.Vec GlobalId) (n : Nat) (h : v.val.length ≤ n) (small : n < 2^32-1) :
    ∃ o, bald_layout_types.PltSlotId.try_from_usize (alloc.vec.Vec.len v) = ok (some o) := by
  have fit : v.val.length ≤ Std.U32.max := by scalar_tac
  simp [bald_layout_types.PltSlotId.try_from_usize,core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,fit,
    core.result.Result.ok,core.option.Try.branch]

theorem enter {t : ClassifiedImports} {canonical : alloc.vec.Vec GlobalId} {l : List Row} (h : Entered t canonical l) (g : GlobalId) (got : Bool) (s : Slot)
    (few : l.length < 2^32-1) : ∃ t' c', file_import t canonical g got s = ok (.Ok (),t',c') ∧ t'.canonical_plts = t.canonical_plts ∧ Entered t' c' (l++[(g,got,s)]) := by
  have short (p : Row → Bool) : (pick p l).length ≤ l.length := by unfold pick; rw [List.length_map]; exact List.length_filter_le _ _
  obtain ⟨w,words,words'⟩ := pushed t.glob_dat g l.length (by rw [h.words]; exact short _) few
  obtain ⟨p,calls,calls'⟩ := pushed t.plt_syms g l.length (by rw [h.calls]; exact short _) few
  obtain ⟨c,fixed,fixed'⟩ := pushed canonical g l.length (by rw [h.fixed]; exact short _) few
  obtain ⟨y,copies,copies'⟩ := pushed t.copies ⟨g,false,false,false,0#u64⟩ l.length (by rw [← List.length_map (f := (·.global)),h.copies]; exact short _) few
  obtain ⟨a,abs,abs'⟩ := pushed t.abs_imports g l.length (by rw [h.symbolic]; exact short _) few
  obtain ⟨r,rec,rec'⟩ := pushed t.recovered_direct g l.length (by rw [h.recovered]; exact short _) few
  obtain ⟨o,slot⟩ := fits t.plt_syms l.length (by rw [h.calls]; exact short _) few
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  unfold file_import
  cases got <;> rcases s with (_|_)|_|(_|_)|_|_ <;>
    simp only [bind_ok,ite_true,ite_false,Bool.false_eq_true,words,calls,fixed,copies,abs,rec,slot,core.option.Option.is_none] <;>
    exact ⟨_,_,rfl,rfl,by constructor <;> simp [*,pick_push,called,published,copied,symbolic,recovered]⟩

/-- One round of a loop, and then the others. -/
theorem _root_.AllPaths.Every.round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {P : β → Prop}
    (once : Every (body x) fun r => match r with | .cont y => Every (loop body y) P | .done z => P z) : Every (loop body x) P := by
  rw [loop.eq_def]
  exact Every.step fun r run => by
    have := once r run
    cases r with
    | cont y => exact this
    | done z => exact Every.value this

/-- The rows that these outcomes enter. -/
def rows : List (GlobalId × Outcome) → List Row := List.filterMap fun p => match p.2 with
  | .Skip => none
  | .Got => some (p.1,true,.None)
  | .Import got s | .Untyped got s => some (p.1,got,s)

theorem rows_short (l : List (GlobalId × Outcome)) : (rows l).length ≤ l.length := List.length_filterMap_le _ _

private abbrev Pairs := core.iter.adapters.zip.Zip (core.slice.iter.Iter GlobalId) (alloc.vec.into_iter.IntoIter (core.result.Result Outcome anyhow.Error))

private theorem pair (s : Slice GlobalId) (i : Nat) (v : alloc.vec.Vec (core.result.Result Outcome anyhow.Error)) :
    Every (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter GlobalId)
      (core.iter.traits.iterator.IteratorVecIntoIter (core.result.Result Outcome anyhow.Error)) (⟨⟨s,i⟩,v⟩ : Pairs)) fun r => match r.1 with
      | none => s.val.drop i = [] ∨ v.val = []
      | some (g,o) => ∃ gs os w, s.val.drop i = g::gs ∧ v.val = o::os ∧ r.2 = ⟨⟨s,i+1⟩,w⟩ ∧ s.val.drop (i+1) = gs ∧ w.val = os := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  cases rest : s.val.drop i with
  | nil =>
    have := LoopRounds.noItem s i rest
    simp only [this,bind_ok,uncurry]
    exact Every.value (.inl trivial)
  | cons g gs =>
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i g gs rest
    simp only [next,bind_ok,uncurry]
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> rename_i left <;> simp only [bind_ok]
    · exact Every.value (.inr left)
    · exact Every.value ⟨gs,_,_,rfl,left,rfl,rest',by simp⟩

/-- What the loop makes of the imports that are left: each outcome enters the tables, in order. -/
def Assembled (globals : Std.Usize) (l : List Row) (left : List (GlobalId × core.result.Result Outcome anyhow.Error)) (r : core.result.Result ClassifiedImports anyhow.Error) : Prop :=
  ∀ t, r = .Ok t → ∃ outs canonical, left = outs.map (fun p => (p.1,.Ok p.2)) ∧ Entered t canonical (l ++ rows outs) ∧
    bald_layout_types.GlobalSet.from_indices canonical globals = ok t.canonical_plts

private theorem Entered.table {t : ClassifiedImports} {c : alloc.vec.Vec GlobalId} {l : List Row} (h : Entered t c l) (plts) : Entered {t with canonical_plts := plts} c l :=
  ⟨h.words,h.calls,h.fixed,h.copies,h.symbolic,h.recovered⟩

private theorem Assembled.next {n l l' g o left r} (h : Assembled (σ := σ) n l' left r) (is : l' = l ++ rows [(g,o)]) : Assembled (σ := σ) n l ((g,.Ok o)::left) r := by
  intro t ok_
  obtain ⟨outs,c,a,b,d⟩ := h t ok_
  refine ⟨(g,o)::outs,c,by rw [a]; rfl,?_,d⟩
  rw [is,List.append_assoc] at b
  have : rows ((g,o)::outs) = rows [(g,o)] ++ rows outs := by rw [← List.singleton_append]; exact List.filterMap_append
  rw [this]
  exact b
/-- The loop of `assemble`. -/
private abbrev again (files : Slice (bald_input_types.ObjectFile (σ := σ))) (resolution : bald_resolve_types.Resolution (σ := σ)) (n : Std.Usize)
    (iter : Pairs) (d : Option (bald_args_diagnostics.Diagnostics (σ := σ))) (t : ClassifiedImports) (c : alloc.vec.Vec GlobalId) :=
  assemble_loop (σ := σ) resolution iter files resolution.lld_symbol_ranks resolution.lazy_definitions resolution.lazy_default_versions resolution.globals resolution.values resolution.file_globals resolution.shards.maps resolution.shards.keyed resolution.start_stop_defined resolution.start_stop_renamed resolution.linker_aliases resolution.defsym_aliases resolution.has_common resolution.mixed_tls resolution.undefined resolution.undefined_tail resolution.positional_history resolution.strong_dynamic_references resolution.absolute_assigned resolution.fixed_assigned resolution.moving_absolute_assigned resolution.script_symbols resolution.dso_name_globals resolution.rejected_symbols resolution.active_script_provides resolution.script_locals resolution.inherited_version_nodes resolution.original_script_defs resolution.discarded_dynamic_sizes resolution.excluded_visibility resolution.gc_parents resolution.gc_dead_globals resolution.undefined_assigned resolution.script_sections resolution.cross_ref_sections resolution.debug_unwraps d t c n

private theorem filled (files : Slice (bald_input_types.ObjectFile (σ := σ))) (resolution : bald_resolve_types.Resolution (σ := σ)) (n : Std.Usize) (s : Slice GlobalId) :
    ∀ (gs : List GlobalId) (i : Nat) (v : alloc.vec.Vec (core.result.Result Outcome anyhow.Error)) (l : List Row) (d t c), s.val.drop i = gs → Entered t c l →
      l.length + gs.length < 2^32-1 → Every (again files resolution n ⟨⟨s,i⟩,v⟩ d t c) (Assembled (σ := σ) n l (gs.zip v.val)) := by
  intro gs
  induction gs with
  | nil =>
    intro i v l d t c rest h few
    unfold again assemble_loop
    refine Every.round ?_
    simp only
    unfold assemble_loop.body
    refine Every.step fun r run => ?_
    have := pair s i v r run
    obtain ⟨o,it⟩ := r
    cases o with
    | none =>
      simp only [uncurry]
      refine Every.step fun plts set => Every.value ?_
      rintro t' ⟨⟩
      exact ⟨[],c,by simp,by simpa [rows] using h.table plts,set⟩
    | some p => simp [rest] at this
  | cons g gs ih =>
    intro i v l d t c rest h few
    unfold again assemble_loop
    refine Every.round ?_
    simp only
    unfold assemble_loop.body
    refine Every.step fun r run => ?_
    have := pair s i v r run
    obtain ⟨o,it⟩ := r
    cases o with
    | none =>
      simp only [uncurry]
      refine Every.step fun plts set => Every.value ?_
      rintro t' ⟨⟩
      simp only [rest,reduceCtorEq,false_or] at this
      exact ⟨[],c,by simp [this],by simpa [rows] using h.table plts,set⟩
    | some p =>
      obtain ⟨g',o⟩ := p
      simp only at this
      obtain ⟨_,os,w,a,b,rfl,rest',left⟩ := this
      rw [rest] at a; cases a
      rw [b,List.zip_cons_cons]
      simp only [List.length_cons] at few
      cases o with
      | Err e =>
        simp only [uncurry]
        refine Every.step fun _ _ => Every.value ?_
        intro t' x; cases x
      | Ok o =>
        simp only [uncurry]
        refine Every.step fun _ _ => Every.step fun d' _ => ?_
        have go {t c l'} (h : Entered t c l') (is : l' = l ++ rows [(g,o)]) : Every (again files resolution n ⟨⟨s,i+1⟩,w⟩ d' t c) (Assembled (σ := σ) n l ((g,.Ok o)::gs.zip os)) := by
          have short := rows_short [(g,o)]
          simp only [List.length_singleton] at short
          have := ih (i+1) w l' d' t c rest' h (by rw [is,List.length_append]; omega)
          rw [left] at this
          exact this.imp fun r all => all.next is
        unfold again assemble_loop at go
        have one (got : Bool) (slot : Slot) (is : rows [(g,o)] = [(g,got,slot)]) : ∃ t' c', file_import t c g got slot = ok (.Ok (),t',c') ∧ Entered t' c' (l ++ rows [(g,o)]) := by
          obtain ⟨t',c',run,_,h'⟩ := enter h g got slot (by omega)
          exact ⟨t',c',run,by rw [is]; exact h'⟩
        cases o with
        | Skip => exact Every.value (go h (by simp [rows]))
        | Got =>
          obtain ⟨t',c',run,h'⟩ := one _ _ rfl
          simp only [run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          exact Every.value (go h' rfl)
        | Import got slot =>
          obtain ⟨t',c',run,h'⟩ := one _ _ rfl
          simp only [run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          exact Every.value (go h' rfl)
        | Untyped got slot =>
          obtain ⟨t',c',run,h'⟩ := one _ _ rfl
          simp only [run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          exact Every.value (go h' rfl)

/-- The tables of all imports: each has the imports that need it, in the order of their first use. An import without an error is entered with its outcome. -/
theorem assembled {files : Slice (bald_input_types.ObjectFile (σ := σ))} {resolution : bald_resolve_types.Resolution (σ := σ)} {d} {order : Slice GlobalId}
    {outcomes : alloc.vec.Vec (core.result.Result Outcome anyhow.Error)} (few : order.val.length < 2^32-1) :
    Every (assemble (σ := σ) files resolution d order outcomes) fun r => ∀ t, r = .Ok t → ∃ outs canonical, order.val.zip outcomes.val = outs.map (fun p => (p.1,.Ok p.2)) ∧
      Entered t canonical (rows outs) ∧ bald_layout_types.GlobalSet.from_indices canonical (alloc.vec.Vec.len resolution.globals) = ok t.canonical_plts := by
  unfold assemble
  refine Every.step fun plts _ => Every.step fun n _ => Every.step fun v kept => Every.step fun it start => Every.step fun pairs zip_ => ?_
  have empty : v.val = [] := by
    simp only [alloc.vec.Vec.reserve,ok.injEq] at kept
    rw [← kept]; rfl
  have start : pairs = ⟨⟨order,0⟩,outcomes⟩ := by
    simp only [core.slice.Slice.iter,ok.injEq] at start
    subst start
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,alloc.vec.IntoIteratorVec.into_iter] at zip_
    exact (ok.injEq .. ▸ (bind_tc_ok _ _).symm.trans zip_).symm
  subst start
  have := filled files resolution (alloc.vec.Vec.len resolution.globals) order order.val 0 outcomes [] d ⟨alloc.vec.Vec.new _,v,plts,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
    (alloc.vec.Vec.new _) (by simp) ⟨rfl,empty,rfl,rfl,rfl,rfl⟩ (by simpa using few)
  exact this.imp fun r all t is => by simpa only [List.nil_append] using all t is
/-- Each import enters the tables with one row. -/
theorem rows_once {outs : List (GlobalId × Outcome)} (once : (outs.map (·.1)).Nodup) : ((rows outs).map (·.1)).Nodup := by
  refine once.sublist ?_
  clear once
  induction outs with
  | nil => simp [rows]
  | cons p outs ih =>
    obtain ⟨g,o⟩ := p
    unfold rows at ih ⊢
    rw [List.filterMap_cons]
    cases o <;> simp only [List.map_cons]
    · exact ih.cons _
    all_goals exact ih.cons_cons _

/-- A name of a library with a copy has no PLT entry, and its address is not left to the loader. So it has one address in this file. -/
theorem one_address {t : ClassifiedImports} {canonical : alloc.vec.Vec GlobalId} {l : List Row} (h : Entered t canonical l) (once : (l.map (·.1)).Nodup) {g : GlobalId}
    (copy : g ∈ t.copies.val.map (·.global)) : g ∉ t.plt_syms.val ∧ g ∉ canonical.val ∧ g ∉ t.abs_imports.val := by
  rw [h.copies] at copy
  obtain ⟨r,mem,is,rfl⟩ := mem_pick.1 copy
  have other {p : Row → Bool} (no : ∀ q, copied q = true → p q = false) : r.1 ∉ pick p l := by
    intro x
    obtain ⟨q,mem',is',same⟩ := mem_pick.1 x
    obtain rfl : q = r := List.inj_on_of_nodup_map once mem' mem same
    rw [no q is] at is'; cases is'
  rw [h.calls,h.fixed,h.symbolic]
  refine ⟨other ?_,other ?_,other ?_⟩ <;> (rintro ⟨_,_,s⟩ x; cases s <;> simp_all [copied,called,published,symbolic])

#print axioms enter
#print axioms assembled
#print axioms one_address
end ImportEntries
