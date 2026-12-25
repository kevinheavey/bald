import SegmentWants

/-! The claims of a segment, on the Rust that ships. `claim_segment` goes through the references that want a member, in order. It
writes those that load one to the front of the same list. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace SegmentLoop
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open AppendRows ClaimStep ClaimRows SegmentClaims SegmentWants
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

/-! ## The names of one member -/

abbrev Pair := Std.Usize × Std.U8
abbrev copied : core.iter.traits.iterator.Iterator (core.iter.adapters.copied.Copied (core.slice.iter.Iter Pair)) Pair :=
  core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Pair) (BuiltinCopy Pair)

theorem copied_next {it it'} {o : Option Pair} (run : copied.next it = ok (o,it')) : it'.it.slice = it.it.slice ∧
    (o = none → it.it.slice.val.length ≤ it.it.i) ∧ ∀ y, o = some y → it.it.slice.val[it.it.i]? = some y ∧ it'.it.i = it.it.i + 1 := by
  obtain ⟨⟨x,j⟩,next,run⟩ := bound (show (core.slice.iter.IteratorSliceIter.next it.it >>= fun p => ok (p.1,⟨p.2⟩)) = ok (o,it') from run)
  cases ok_inj run
  obtain ⟨a,b,c⟩ := PartialLoop.next_element _ next
  exact ⟨a,fun h => (b h).1,c⟩

/-- **What `claim_names` does with these names.** -/
theorem claimed_exact {t : Table} {q : Entry} {i : Std.Usize} {c c' : Chosen (σ := σ)} {it : core.iter.adapters.copied.Copied (core.slice.iter.Iter Pair)} (start : it.it.i = 0)
    (run : Chosen.claim_names (core.iter.traits.collect.IntoIterator.Blanket copied) c t q i it = ok c') :
    ∃ kind, After t.order i kind (it.it.slice.val.map Prod.fst) c c' ∧ (c.contested.1 = true → c'.contested.1 = true) := by
  unfold Chosen.claim_names at run
  obtain ⟨order,ho,run⟩ := bound run
  cases ok_inj (show ok t.order = ok order from ho)
  obtain ⟨scan,_,run⟩ := bound run
  obtain ⟨kind,_,run⟩ := bound run
  obtain ⟨it0,h,run⟩ := bound run
  cases ok_inj (show ok it = ok it0 from h)
  obtain ⟨f,looped,run⟩ := bound run
  refine ⟨kind,?_⟩
  unfold Chosen.claim_names_loop at looped
  have done : ∃ d : Chosen (σ := σ), f = fields d ∧ After t.order i kind (it.it.slice.val.map Prod.fst) c d ∧ (c.contested.1 = true → d.contested.1 = true) := by
    refine PartialLoop.returns (inv := fun x => x.1.it.slice = it.it.slice ∧ x.1.it.i ≤ it.it.slice.val.length ∧ ∃ d : Chosen (σ := σ), x.2 = fields d ∧
        After t.order i kind ((it.it.slice.val.take x.1.it.i).map Prod.fst) c d ∧ (c.contested.1 = true → d.contested.1 = true))
      (post := fun f => ∃ d : Chosen (σ := σ), f = fields d ∧ After t.order i kind (it.it.slice.val.map Prod.fst) c d ∧ (c.contested.1 = true → d.contested.1 = true)) ?step ?start looped
    case start => exact ⟨rfl,by rw [start]; omega,c,rfl,by rw [start]; exact .none c,id⟩
    clear looped run
    rintro ⟨j,f⟩ r ⟨slice,inside,d,rfl,after,stays⟩ step
    dsimp only at slice inside after
    unfold fields at step
    dsimp only at step
    unfold Chosen.claim_names_loop.body at step
    obtain ⟨⟨o,j'⟩,next,step⟩ := bound step
    obtain ⟨keeps,ends,gives⟩ := copied_next next
    cases o with
    | none =>
      cases ok_inj step
      have : it.it.slice.val.take j.it.i = it.it.slice.val := List.take_of_length_le (by have := ends rfl; rw [slice] at this; exact this)
      rw [this] at after
      exact ⟨d,rfl,after,stays⟩
    | some p =>
      obtain ⟨here,moved⟩ := gives _ rfl
      rw [slice] at here
      obtain ⟨d',one,step⟩ := bound step
      cases ok_inj step
      obtain ⟨k,w⟩ := p
      obtain ⟨second,stays'⟩ := name_exact one
      have lt := (List.getElem?_eq_some_iff.1 here).1
      refine ⟨keeps.trans slice,by rw [moved]; omega,d',rfl,?_,stays' ∘ stays⟩
      dsimp only
      rw [moved,List.take_add_one,here,List.map_append]
      exact after.trans second stays'
  obtain ⟨d,rfl,after,stays⟩ := done
  cases ok_inj run
  exact ⟨after,stays⟩

section
variable {M : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M)

/-! ## The loop -/

/-- The members with a flag are those of the list `taken`. -/
def Flagged (wanted : List Std.Usize) (flags : List Bool) (taken : List Std.Usize) : Prop :=
  flags.length = wanted.length ∧ ∀ (j : Nat) w b, wanted[j]? = some w → flags[j]? = some b → (b = true ↔ w ∈ taken)

theorem segment_exact {t : Table} {seg : Slice Entry} {c : Chosen (σ := σ)} {w : bald_resolve_extract_speculate.Wants} {claimed} {c' : Chosen (σ := σ)}
    (placed : Placed w.members.val w.slots.val w.tentative.val)
    (named : List.Forall₂ (fun i (ns : alloc.vec.Vec Pair) => NamesOf (σ := σ) members m t i (ns.val.map Prod.fst)) w.members.val w.names.val)
    (run : bald_resolve_extract_speculate.claim_segment members seg (c,t) m w = ok (claimed,c')) : Claiming members m t seg.val w.tentative.val [] c claimed.val c' := by
  unfold bald_resolve_extract_speculate.claim_segment at run
  dsimp only at run
  obtain ⟨order,ho,run⟩ := bound run
  cases ok_inj (show ok t.order = ok order from ho)
  obtain ⟨flags0,fill,run⟩ := bound run
  have blank : flags0.val = List.replicate w.members.val.length false := by
    have := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len w.members) (by rfl))
    obtain ⟨v,run',is⟩ := this
    cases ok_inj (run'.symm.trans fill)
    simpa using is.1
  obtain ⟨f,looped,run⟩ := bound run
  have done : ∃ (d : Chosen (σ := σ)) (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (n : Std.Usize), f = (d.shared_commons,d.reasons,d.causal_only,d.triggers,d.read_at,d.library_passes,d.drawing,d.followed,d.released_late,d.missed_late,d.released_needed,d.load_at,d.restart_on_conflict,d.map_walk,d.group_passes,d.weak_definers,d.weak_pairs,d.weak_order,d.providers,d.contested,d.order,d.lld_frontiers,d.lld_omit_member_causes,d.lld_picks,d.lld_conflict,d.last_lld_load,d.lld_shadowed,d.walked,d.drains,d.seeds,d.redefined,d.unproved,d.sweeps,d.group_shadows,d.visit,d.strong_definers,v,n) ∧
      Claiming members m t seg.val w.tentative.val [] c (v.val.take n.val) d := by
    clear run
    unfold bald_resolve_extract_speculate.claim_segment_loop at looped
    refine PartialLoop.returns (inv := fun x : Chosen (σ := σ) × alloc.vec.Vec (Std.Usize × Std.Usize) × alloc.vec.Vec Bool × Std.Usize × core.ops.range.Range Std.Usize =>
        x.2.2.2.2.end.val = w.tentative.val.length ∧ x.2.2.2.2.start.val ≤ w.tentative.val.length ∧ x.2.2.2.1.val ≤ x.2.2.2.2.start.val ∧ x.2.1.val.length = w.tentative.val.length ∧
        x.2.1.val.drop x.2.2.2.2.start.val = w.tentative.val.drop x.2.2.2.2.start.val ∧ ∃ taken, Flagged w.members.val x.2.2.1.val taken ∧ ∀ out d,
          Claiming members m t seg.val (w.tentative.val.drop x.2.2.2.2.start.val) taken x.1 out d → Claiming members m t seg.val w.tentative.val [] c (x.2.1.val.take x.2.2.2.1.val ++ out) d)
      (post := fun f => ∃ (d : Chosen (σ := σ)) (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (n : Std.Usize), f = (d.shared_commons,d.reasons,d.causal_only,d.triggers,d.read_at,d.library_passes,d.drawing,d.followed,d.released_late,d.missed_late,d.released_needed,d.load_at,d.restart_on_conflict,d.map_walk,d.group_passes,d.weak_definers,d.weak_pairs,d.weak_order,d.providers,d.contested,d.order,d.lld_frontiers,d.lld_omit_member_causes,d.lld_picks,d.lld_conflict,d.last_lld_load,d.lld_shadowed,d.walked,d.drains,d.seeds,d.redefined,d.unproved,d.sweeps,d.group_shadows,d.visit,d.strong_definers,v,n) ∧
        Claiming members m t seg.val w.tentative.val [] c (v.val.take n.val) d) ?step ?start looped
    case start =>
      refine ⟨by simp,by simp,by simp,rfl,rfl,[],⟨by rw [blank]; simp,fun j x b _ h => ?_⟩,fun out d h => by simpa using h⟩
      rw [blank] at h
      have := List.mem_of_getElem? h
      simp at this
      simp [this.2]
    clear looped blank
    rintro ⟨c1,v,flags,kept,it⟩ r ⟨last,le,small,size,rest,taken,⟨flen,flagged⟩,so_far⟩ step
    dsimp only at last le small size rest flen flagged so_far step
    unfold bald_resolve_extract_speculate.claim_segment_loop.body at step
    obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
    have what := LateRefs.next_exact next
    cases o with
    | none =>
      cases ok_inj step
      refine ⟨c1,v,kept,rfl,?_⟩
      have := so_far [] c1 (by rw [List.drop_eq_nil_of_le (by have := what.1; omega)]; exact .nil)
      simpa using this
    | some n =>
      obtain ⟨rfl,lt,moved,same⟩ := what
      obtain ⟨⟨off,i⟩,item,step⟩ := bound step
      have item := PartialLoop.got _ item
      have ln : it.start.val < w.tentative.val.length := by omega
      have item0 : w.tentative.val[it.start.val]? = some (off,i) := by
        have a := congrArg (·[0]?) rest
        simp only [List.getElem?_drop,Nat.add_zero] at a
        rw [← a]; exact item
      have split_ : w.tentative.val.drop it.start.val = (off,i) :: w.tentative.val.drop (it.start.val+1) := by
        obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.1 item0
        rw [List.drop_eq_getElem_cons h,e]
      obtain ⟨slot,at_,step⟩ := bound step
      have at_ := PartialLoop.got _ at_
      have mine : w.members.val[slot.val]? = some i := by
        have := placed.there
        obtain ⟨lens,all⟩ := List.forall₂_iff_get.1 this
        obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.1 at_
        obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.1 item0
        have := all it.start.val h1 h2
        simp only [List.get_eq_getElem] at this
        rw [e1,e2] at this
        exact this
      obtain ⟨b,look,step⟩ := bound step
      have look := PartialLoop.got _ look
      have rest' : v.val.drop (it.start.val+1) = w.tentative.val.drop (it.start.val+1) := by
        have := congrArg (List.drop 1) rest
        simpa [List.drop_drop] using this
      cases b with
      | true =>
        cases ok_inj step
        refine ⟨by rw [same]; exact last,by dsimp only; omega,by dsimp only; omega,size,by dsimp only; rw [moved]; exact rest',taken,⟨flen,flagged⟩,fun out d h => ?_⟩
        dsimp only at h ⊢
        rw [moved] at h
        exact so_far out d (by rw [split_]; exact .again ((flagged _ _ _ mine look).1 rfl) h)
      | false =>
        have fresh : i ∉ taken := fun h => by have := (flagged _ _ _ mine look).2 h; cases this
        rw [ite_eq_right (by decide)] at step
        obtain ⟨q,hq,step⟩ := bound step
        have hq : seg.val[off.val]? = some q := by
          unfold Slice.index_usize at hq
          split at hq
          · simp at hq
          · rename_i found
            exact (show seg.val[off.val]? = _ from found).trans (congrArg some (ok_inj hq))
        obtain ⟨⟨b1,admitted⟩,admits,step⟩ := bound step
        have admits : Chosen.admits c1 t q i = ok (b1,admitted) := admits
        cases b1 with
        | false =>
          cases ok_inj step
          refine ⟨by rw [same]; exact last,by dsimp only; omega,by dsimp only; omega,size,by dsimp only; rw [moved]; exact rest',taken,⟨flen,flagged⟩,fun out d h => ?_⟩
          dsimp only at h ⊢
          rw [moved] at h
          exact so_far out d (by rw [split_]; exact .refuse fresh hq admits h)
        | true =>
          obtain ⟨dup,_,step⟩ := bound step
          obtain ⟨⟨noted,it2⟩,redefined,step⟩ := bound step
          have quiet : it2 = it' ∧ noted.providers = admitted.providers ∧ noted.contested = admitted.contested ∧ noted.group_shadows = admitted.group_shadows := by
            clear step
            cases dup with
            | false => cases ok_inj redefined; exact ⟨rfl,rfl,rfl,rfl⟩
            | true =>
              rw [ite_eq_left rfl] at redefined
              obtain ⟨_,_,redefined⟩ := bound redefined
              obtain ⟨_,_,redefined⟩ := bound redefined
              obtain ⟨⟨b3,_⟩,_,redefined⟩ := bound redefined
              obtain ⟨x,note,redefined⟩ := bound redefined
              cases ok_inj redefined
              cases b3 with
              | false => cases ok_inj note; exact ⟨rfl,rfl,rfl,rfl⟩
              | true => exact ⟨rfl,redefined_same note⟩
          clear redefined
          obtain ⟨it_,providers,contested⟩ := quiet
          obtain ⟨⟨_,back⟩,mark,step⟩ := bound step
          have mark := (PartialLoop.got_mut _ mark).2
          obtain ⟨before,note,step⟩ := bound step
          have note : Chosen.note_lld_pick noted t q i = ok before := note
          obtain ⟨ns,hn,step⟩ := bound step
          have hn := PartialLoop.got _ hn
          obtain ⟨i3,h,step⟩ := bound step
          cases ok_inj (show ok (⟨ns.deref,0⟩ : core.slice.iter.Iter Pair) = ok i3 from h)
          obtain ⟨cp,h,step⟩ := bound step
          cases ok_inj (show ok (⟨⟨ns.deref,0⟩⟩ : core.iter.adapters.copied.Copied (core.slice.iter.Iter Pair)) = ok cp from h)
          obtain ⟨next_,claim,step⟩ := bound step
          have claim : Chosen.claim_names (core.iter.traits.collect.IntoIterator.Blanket copied) before t q i ⟨⟨ns.deref,0⟩⟩ = ok next_ := claim
          obtain ⟨kind,after,stays⟩ := claimed_exact rfl claim
          obtain ⟨⟨_,back1⟩,write,step⟩ := bound step
          have write := (PartialLoop.got_mut _ write).2
          obtain ⟨kept',plus,step⟩ := bound step
          have kept_ : kept'.val = kept.val + 1 := by
            have small : kept.val + 1 ≤ Std.Usize.max := by have := w.tentative.property; omega
            obtain ⟨z,checked,wraps,val⟩ := Straight.plusSize kept 1#usize (by scalar_tac)
            have plus : kept + 1#usize = ok kept' ∨ lift (Std.Usize.wrapping_add kept 1#usize) = ok kept' := by first | exact .inl plus | exact .inr plus
            rcases plus with h | h
            · cases ok_inj (checked.symm.trans h); exact val
            · cases ok_inj (show ok _ = ok kept' from h); rw [wraps]; exact val
          cases ok_inj step
          subst it_
          have names_ : NamesOf (σ := σ) members m t i (ns.val.map Prod.fst) := by
            obtain ⟨lens,all⟩ := List.forall₂_iff_get.1 named
            obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.1 mine
            obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.1 hn
            have := all slot.val h1 h2
            simp only [List.get_eq_getElem] at this
            rw [e1,e2] at this
            exact this
          have deref_ : ns.deref.val = ns.val := by simp [alloc.vec.Vec.deref]
          have after : After t.order i kind (ns.val.map Prod.fst) before next_ := by rw [← deref_]; exact after
          refine ⟨by rw [same]; exact last,by dsimp only; omega,by dsimp only; omega,?_,?_,taken ++ [i],⟨?_,?_⟩,fun out d h => ?_⟩
          · dsimp only; rw [write,List.length_set]; exact size
          · dsimp only; rw [write,moved,List.drop_set_of_lt (by omega)]; exact rest'
          · dsimp only; rw [mark,List.length_set]; exact flen
          · intro j x b hx hb
            dsimp only at hb
            rw [mark] at hb
            by_cases e : slot.val = j
            · subst e
              have : slot.val < flags.val.length := (List.getElem?_eq_some_iff.1 look).1
              rw [List.getElem?_set_self this] at hb
              cases hb
              cases Option.some.inj (mine.symm.trans hx)
              simp
            · rw [List.getElem?_set_ne e] at hb
              refine (flagged j x b hx hb).trans ⟨fun h => by simp [h],fun h => ?_⟩
              rcases List.mem_append.1 h with h | h
              · exact h
              · cases List.mem_singleton.1 h
                exact (e (placed.once _ _ _ mine hx)).elim
          · dsimp only at h ⊢
            rw [moved] at h
            have := so_far ((off,i) :: out) d (by rw [split_]; exact .claim fresh hq admits providers contested note names_ after stays h)
            rw [write,kept_,List.take_add_one,List.take_set_of_le (by omega),List.getElem?_set_self (by omega)]
            simpa using this
  obtain ⟨d,v,n,rfl,claims⟩ := done
  obtain ⟨short,cut,run⟩ := bound run
  have run := ok_inj run
  cases congrArg Prod.fst run
  cases congrArg Prod.snd run
  have : claimed.val = v.val.take n.val := by
    unfold alloc.vec.Vec.truncate at cut
    rw [← ok_inj cut]; simp
  rw [this]
  exact claims
#print axioms segment_exact
end
end SegmentLoop
