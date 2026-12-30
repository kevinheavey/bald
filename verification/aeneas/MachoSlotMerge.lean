import MachoSlotNamed
import MutPicks

/-! How Bald merges the requests for dyld, in the older form and in the one with chains. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open PartialLoop ParFold MachoSlotRows MachoSlotNamed
open core.iter.traits.iterator.Iterator (Yields)
namespace MachoSlotMerge
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Classical in
/-- Whether the table lists a name of these bytes. -/
noncomputable def has (c : Coalesced) (text : alloc.vec.Vec Std.U8) : Bool := decide (Coalesced.has c (alloc.vec.Vec.deref text) = ok true)

theorem has_is {c text b} (h : Coalesced.has c (alloc.vec.Vec.deref text) = ok b) : has c text = b := by
  cases b <;> simp [has,h]

theorem viewed {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref; simp

/-- An empty table lists nothing. -/
theorem empty {s : bald_macho_name_map.NameSet} {b : Bool} (h : bald_macho_name_map.NameSet.is_empty s = ok b) : b = decide (s.len = 0#usize) := (same h).symm

def asBind (library : bald_macho_ids.DylibOrdinal) (r : bald_macho_opcodes.WeakBind) : bald_macho_opcodes.Bind :=
  ⟨r.seg,r.seg_off,library,r.name,r.addend,false,r.auth⟩

def asWeak (r : bald_macho_opcodes.Bind) : bald_macho_opcodes.WeakBind := ⟨r.seg,r.seg_off,r.name,r.addend,r.auth⟩

def asRebase (r : bald_macho_opcodes.WeakBind) : bald_macho_opcodes.Rebase := ⟨r.seg,r.seg_off,r.auth⟩

theorem cloned (v : alloc.vec.Vec Std.U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨w,run,is⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  unfold alloc.vec.CloneVec.clone
  rw [run,← is]
  exact Straight.pass (r := ok v.slice) rfl _

/-- The library that stands for a search of all images. -/
def everywhere : bald_macho_ids.DylibOrdinal := core.convert.num.FromI64I8.from bald_macho_types.BIND_SPECIAL_DYLIB_WEAK_LOOKUP

/-- The names of the weak definitions of other images are looked up everywhere. -/
theorem chain_is {c : Coalesced} {v : alloc.vec.Vec bald_macho_opcodes.Bind} {ws w} (run : Coalesced.chain c v ws = ok w) :
    w.val = v.val.map (fun r => if decide (c.imports.len ≠ 0#usize) && has c r.name then { r with dylib_ordinal := everywhere } else r)++
      ws.val.map (asBind everywhere) := by
  unfold Coalesced.chain at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨b,none_,run⟩ := bound run
  have none_ := empty none_
  have last {iter} {u : alloc.vec.Vec bald_macho_opcodes.Bind} (h : alloc.vec.IntoIteratorVec.into_iter ws = ok iter) {l}
      (run : loop (fun (p : alloc.vec.into_iter.IntoIter bald_macho_opcodes.WeakBind × alloc.vec.Vec bald_macho_opcodes.Bind) =>
        Coalesced.chain_loop0.body l p.1 p.2) (iter,u) = ok w) : w.val = u.val++ws.val.map (asBind l) := by
    cases same h
    exact PartialPicks.pushes (pack := Prod.mk) run (by intro i s; delta Coalesced.chain_loop0.body; exact PartialPicks.forms (fun _ => rfl) fun _ _ => rfl) (Yields.ofVec ws)
  cases b with
  | true =>
    simp only [ite_true] at run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    rw [last h run]
    simp only [of_decide_eq_true none_.symm,ne_eq,not_true_eq_false,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,List.map_id']
    rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨back,relabel,run⟩ := bound run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    rw [last h run]
    refine congrArg (·++_) ?_
    have := MutPicks.relabelled rfl relabel (by intro i s; delta Coalesced.chain_loop1.body; exact MutPicks.forms (fun _ _ => rfl) fun _ _ _ => rfl) (fun r => has c r.name) fun r b h => has_is h
    refine this.trans ?_
    simp only [ne_eq,of_decide_eq_false none_.symm,not_false_eq_true,decide_true,Bool.true_and]
    rfl
#print axioms chain_is

/-- What goes into the older form: a place with a weak definition first gets its address here, and dyld looks once more for the names of the weak
definitions of other images. -/
theorem repeat_is {c : Coalesced} {v : Slice bald_macho_opcodes.Bind} {no_pie : Bool} {rs ws rs' ws'} (run : Coalesced.repeat c v no_pie rs ws = ok (rs',ws')) :
    rs'.val = rs.val++(if no_pie then [] else ws.val.map asRebase) ∧
      ws'.val = ws.val++(v.val.filter fun r => decide (c.imports.len ≠ 0#usize) && has c r.name).map asWeak := by
  have copies {b : Bool} {t : alloc.vec.Vec bald_macho_opcodes.WeakBind} (none_ : bald_macho_name_map.NameSet.is_empty c.imports = ok b)
      (h : if b then t = ws else loop (fun (p : core.slice.iter.Iter bald_macho_opcodes.Bind × alloc.vec.Vec bald_macho_opcodes.WeakBind) =>
        Coalesced.repeat_loop0.body c p.1 p.2) (⟨v,0⟩,ws) = ok t) :
      t.val = ws.val++(v.val.filter fun r => decide (c.imports.len ≠ 0#usize) && has c r.name).map asWeak := by
    have none_ := empty none_
    cases b with
    | true =>
      cases (show t = ws from h)
      simp [of_decide_eq_true none_.symm]
    | false =>
      have := PartialPicks.pushes_if (pack := Prod.mk) (show loop _ _ = _ from h) (f := asWeak) (ask := fun r => Coalesced.has c (alloc.vec.Vec.deref r.name))
        (by
          intro i s; delta Coalesced.repeat_loop0.body
          refine PartialPicks.forms (fun _ => rfl) fun r j => ?_
          simp only [cloned]
          exact PartialPicks.along fun b => by cases b <;> first | rfl | exact Straight.pass (r := ok r.name) rfl _)
        (Yields.ofSlice v 0) (fun r => has c r.name) fun r b h => has_is h
      rw [this]
      simp [of_decide_eq_false none_.symm]
  unfold Coalesced.repeat at run
  cases no_pie with
  | true =>
    simp only [ite_true] at run
    obtain ⟨b,none_,run⟩ := bound run
    refine ⟨?_,copies none_ ?_⟩
    · cases b with
      | true => cases same run; simp
      | false =>
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        cases same run; simp
    · cases b with
      | true => cases same run; rfl
      | false =>
        obtain ⟨_,h,run⟩ := bound run
        cases same h
        obtain ⟨_,h,run⟩ := bound run
        cases same run; exact h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨u,first_,run⟩ := bound run
    have first_ := PartialPicks.pushes (pack := Prod.mk) (f := asRebase) (show loop _ _ = _ from first_)
      (by intro i s; delta Coalesced.repeat_loop1.body; exact PartialPicks.forms (fun _ => rfl) fun _ _ => rfl) (Yields.ofSlice (alloc.vec.Vec.deref ws) 0)
    obtain ⟨b,none_,run⟩ := bound run
    refine ⟨?_,copies none_ ?_⟩
    · refine (?_ : rs'.val = u.val).trans (by rw [first_,List.drop_zero,viewed]; rfl)
      cases b with
      | true => cases same run; rfl
      | false =>
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        cases same run; rfl
    · cases b with
      | true => cases same run; rfl
      | false =>
        obtain ⟨_,h,run⟩ := bound run
        cases same h
        obtain ⟨_,h,run⟩ := bound run
        cases same run; exact h
#print axioms repeat_is

/-- The requests by name of the inputs come after those for slots. -/
theorem used_is {u u' : UsedImports} {ps : alloc.vec.Vec bald_macho_link_util.NamedBind} {v w : alloc.vec.Vec bald_macho_opcodes.Bind}
    (run : UsedImports.bind u ps v = ok (u',w)) : w.val = v.val++ps.val.map (·.bind) := by
  unfold UsedImports.bind at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold UsedImports.bind_loop at run
  refine PartialPicks.sweeps (S := _ × _) (pack := Prod.mk) (fun rest x => x.2.val++rest.map (·.bind) = v.val++ps.val.map (·.bind))
    (fun r => r.2.val = v.val++ps.val.map (·.bind)) ?_ ?_ (Yields.ofVec ps) (s := (u,v)) rfl run
  · rintro i j p rest ⟨u,w⟩ r next here h
    have h : UsedImports.bind_loop.body i u w = ok r := h
    unfold UsedImports.bind_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨u1,_,h⟩ := bound h
    obtain ⟨w1,push,h⟩ := bound h
    exact .inl ⟨(u1,w1),(same h).symm,by dsimp only at here ⊢; rw [pushed _ push,← here]; simp⟩
  · rintro i j ⟨u,w⟩ r next here h
    have h : UsedImports.bind_loop.body i u w = ok r := h
    unfold UsedImports.bind_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    exact ⟨_,(same h).symm,by simpa using here⟩
#print axioms used_is

/-- The slots in `__got` and `__thread_ptrs` for definitions of this image, by name. -/
def slotsOf (imports : bald_macho_core.Imports) : List (bald_macho_names.NameId × Std.U64) := imports.local_got.entries.val++imports.tlv.entries.val

/-- What the slots for definitions of this image add. -/
structure Locals (slots : Slots) (imports : bald_macho_core.Imports) (weak : bald_macho_name_map.NameSet) (gots : List Std.U64)
    (threads : List (Std.U64 × Std.U64)) (no_pie : Bool) (p q : bald_macho_link_util.DataPointers) : Prop where
  named : q.direct_binds = p.direct_binds
  shares : ∃ rs, q.weak_binds.val = p.weak_binds.val++rs ∧ List.Forall₂ (Shares slots) ((slotsOf imports).filter (among weak ·.1)) rs
  slides : ∃ rs, q.rebases.val = p.rebases.val++rs ∧ List.Forall₂
    (fun (z : Std.U64) r => Inside slots.segments z.val → spot slots.segments r.seg.val r.seg_off.val = some z.val)
    (if no_pie then [] else (threads.map (·.2)++gots).filter fun z => decide (¬ ∃ p ∈ slotsOf imports, among weak p.1 = true ∧ p.2 = z)) rs

theorem local_is {self : Slots} (laid : Laid self.segments) {imports weak gots threads no_pie p q} (sized : weak.len = 0#usize → ∀ n, among weak n = false)
    (run : Slots.local self imports weak gots threads no_pie p = ok (.Ok (),q)) : Locals self imports weak gots.val threads.val no_pie p q := by
  unfold Slots.local at run
  obtain ⟨none_,h,run⟩ := bound run
  cases same h
  obtain ⟨b,empty_,run⟩ := bound run
  have empty_ := empty empty_
  -- The slots that slide, once those that are shared are known.
  have slid {t : std.collections.hash.set.HashSet Std.U64} (keys : ∀ z, z ∈ t.keys ↔ ∃ p ∈ slotsOf imports, among weak p.1 = true ∧ p.2 = z) {v v1 v2}
      (h1 : Slots.slide_threads self threads t v = ok (.Ok (),v1)) (h2 : Slots.slide self gots t v1 = ok (.Ok (),v2)) :
      ∃ rs, v2.val = v.val++rs ∧ List.Forall₂ (fun (z : Std.U64) r => Inside self.segments z.val → spot self.segments r.seg.val r.seg_off.val = some z.val)
        ((threads.val.map (·.2)++gots.val).filter fun z => decide (¬ ∃ p ∈ slotsOf imports, among weak p.1 = true ∧ p.2 = z)) rs := by
    obtain ⟨rs1,e1,a1⟩ := slide_threads_is laid h1
    obtain ⟨rs2,e2,a2⟩ := slide_is laid h2
    refine ⟨rs1++rs2,by rw [e2,e1,List.append_assoc],?_⟩
    simp only [keys] at a1 a2
    rw [List.filter_append]
    exact List.rel_append a1 a2
  cases b with
  | true =>
    have no := sized (of_decide_eq_true empty_.symm)
    simp only [ite_true] at run
    have shares : ∃ rs, p.weak_binds.val = p.weak_binds.val++rs ∧ List.Forall₂ (Shares self) ((slotsOf imports).filter (among weak ·.1)) rs :=
      ⟨[],by simp,by simp [no]⟩
    cases no_pie with
    | true => cases same run; exact ⟨rfl,shares,[],by simp,by simp⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨⟨_,v⟩,h1,run⟩ := bound run
      replace run := tried run
      rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
      · obtain ⟨⟨_,v1⟩,h2,run⟩ := bound run
        replace run := tried run
        rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
        · cases same run
          exact ⟨rfl,shares,slid (by simp [no]) h1 h2⟩
        · leaves run
          cases same run
      · leaves run
        cases same run
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨⟨_,t1,w1⟩,s1,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
    · obtain ⟨_,h,run⟩ := bound run
      cases same h
      obtain ⟨⟨_,t2,w2⟩,s2,run⟩ := bound run
      replace run := tried run
      rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
      · obtain ⟨k1,rs1,e1,a1⟩ := share_is laid s1
        obtain ⟨k2,rs2,e2,a2⟩ := share_is laid s2
        have a1 : List.Forall₂ (Shares self) (imports.local_got.entries.val.filter (among weak ·.1)) rs1 := by rw [viewed] at a1; exact a1
        have a2 : List.Forall₂ (Shares self) (imports.tlv.entries.val.filter (among weak ·.1)) rs2 := by rw [viewed] at a2; exact a2
        have shares : ∃ rs, w2.val = p.weak_binds.val++rs ∧ List.Forall₂ (Shares self) ((slotsOf imports).filter (among weak ·.1)) rs :=
          ⟨rs1++rs2,by rw [e2,e1,List.append_assoc],by unfold slotsOf; rw [List.filter_append]; exact List.rel_append a1 a2⟩
        have keys (z) : z ∈ t2.keys ↔ ∃ p ∈ slotsOf imports, among weak p.1 = true ∧ p.2 = z := by
          rw [k2 z,k1 z]
          simp only [slotsOf,List.mem_append,or_and_right,exists_or,List.not_mem_nil,false_or]
          simp only [viewed]
        cases no_pie with
        | true => cases same run; exact ⟨rfl,shares,[],by simp,by simp⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at run
          obtain ⟨⟨_,v⟩,h1,run⟩ := bound run
          replace run := tried run
          rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
          · obtain ⟨⟨_,v1⟩,h2,run⟩ := bound run
            replace run := tried run
            rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
            · cases same run
              exact ⟨rfl,shares,slid keys h1 h2⟩
            · leaves run
              cases same run
          · leaves run
            cases same run
      · leaves run
        cases same run
    · leaves run
      cases same run
#print axioms local_is
end MachoSlotMerge
