import PartialLoop
import UnwindRecord

/-! The table of personality functions: the place of each one's cell, by the function's index. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindFinish (step_eq)
open UnwindRecord
namespace UnwindNames

set_option linter.unusedSimpArgs false

/-- The cell of a personality function. One that a library defines has it among the imports. -/
def Slot (imports : bald_macho_core.Imports) (key : bald_macho_names.SymbolKey) (s : Std.U64) : Prop := match key with
  | .Name n => (imports.got n).or (imports.local_got n) = some s
  | .Local y => std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_macho_ids.InputSymbolId) bald_macho_ids.InputSymbolId.Insts.CoreCmpEq
      imports.local_got_symbol y = ok (some s)

theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem put_some {α : Type} (l : List α) (i : Nat) (x : α) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i <;> simp [List.set_opt,ih]

theorem get_mut_run {s : Slice Std.U32} {i : Std.Usize} {o back} (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s i = ok (o,back)) :
    (o = none ∨ ∃ x, o = some x ∧ i.val < s.val.length) ∧ ∀ y, i.val < s.val.length → (back (some y)).val = s.val.set i.val y := by
  simp only [core.slice.Slice.get_mut,core.slice.index.Usize.get_mut,Slice.getElem?_Usize_eq,ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨?_,fun y _ => by rw [Slice.set_opt_val_eq,put_some]⟩
  cases e : s.val[i.val]? with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x,rfl,(List.getElem?_eq_some_iff.mp e).1⟩

theorem wide (i : Std.U32) : (UScalar.cast .Usize i).val = i.val := by simp

/-- Each index has the place of its function's cell. -/
theorem names_run {inputs : UnwindInfoInputs} {names : alloc.vec.Vec Std.U32} (h : personalities inputs = ok (.Ok names))
    (apart : inputs.personality_indices.entries.Pairwise fun a b => a.2 ≠ b.2) : names.val.length = inputs.personality_indices.entries.length ∧
    ∀ k i s, (k,i) ∈ inputs.personality_indices.entries → Slot inputs.imports k s → ∃ v, names.val[UScalar.val i]? = some v ∧ inputs.base.val+v.val = s.val := by
  unfold personalities at h
  obtain ⟨n,len,h⟩ := bound h
  obtain ⟨zeros,made,h⟩ := bound h
  obtain ⟨it,start,h⟩ := bound h
  have hn : n.val = inputs.personality_indices.entries.length := by
    unfold std.collections.hash.map.HashMap.len at len
    split at len
    · rw [← same len]; simp
    · simp at len
  have hz : zeros.val.length = inputs.personality_indices.entries.length := by
    have := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 n rfl)
    obtain ⟨v,run,is,_⟩ := this
    rw [run] at made; rw [← same made,is,List.length_replicate,hn]
  have perm : it.Perm inputs.personality_indices.entries := by
    rw [← same start]; exact (core.slice.Slice.ties _).property
  suffices names.val.length = inputs.personality_indices.entries.length ∧ ∀ p ∈ it, ∀ s, Slot inputs.imports p.1 s →
      ∃ v, names.val[UScalar.val p.2]? = some v ∧ inputs.base.val+v.val = s.val from
    ⟨this.1,fun k i s mem slot => this.2 (k,i) (perm.mem_iff.mpr mem) s slot⟩
  have apart : it.Pairwise fun a b => a.2 ≠ b.2 := (perm.pairwise_iff fun h => Ne.symm h).mpr apart
  unfold personalities_loop at h
  refine PartialLoop.returns (fun (x : List _ × alloc.vec.Vec Std.U32) => x.2.val.length = inputs.personality_indices.entries.length ∧ ∃ before, before ++ x.1 = it ∧
      ∀ p ∈ before, ∀ s, Slot inputs.imports p.1 s → ∃ v, x.2.val[UScalar.val p.2]? = some v ∧ inputs.base.val+v.val = s.val)
    (fun r => ∀ names, r = .Ok names → names.val.length = inputs.personality_indices.entries.length ∧ ∀ p ∈ it, ∀ s, Slot inputs.imports p.1 s →
      ∃ v, names.val[UScalar.val p.2]? = some v ∧ inputs.base.val+v.val = s.val) ?_ ⟨hz,[],rfl,by simp⟩ h names rfl
  rintro ⟨rest,vs⟩ r ⟨size,before,all,have_⟩ step
  dsimp only at size all have_
  unfold personalities_loop.body at step
  cases rest with
  | nil =>
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,List.head?_nil,step_eq,bind_ok,uncurry] at step
    obtain rfl := same step
    rintro names ⟨⟩
    rw [List.append_nil] at all
    exact ⟨size,all ▸ have_⟩
  | cons p rest =>
    obtain ⟨key,i⟩ := p
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,List.head?_cons,List.tail_cons,step_eq,bind_ok,uncurry] at step
    obtain ⟨slot,found,step⟩ := bound step
    have is : ∀ s, Slot inputs.imports key s → slot = some s := by
      intro s hs
      cases key with
      | Name n =>
        simp only [Slot] at hs
        simp only [bald_macho_name_map.NameMap.get,step_eq,bind_ok] at found
        cases g : inputs.imports.got n with
        | none =>
          rw [g] at found hs
          simp only [core.option.Option.or_else,personalities.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared2U64,
            personalities.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared2U64.call_once,bald_macho_name_map.NameMap.get] at found
          rw [← same found]; simpa using hs
        | some y =>
          rw [g] at found hs
          simp only [core.option.Option.or_else] at found
          rw [← same found]; simpa using hs
      | Local y =>
        simp only [Slot] at hs
        exact (same (hs.symm.trans found)).symm
    have more : before ++ [(key,i)] ++ rest = it := by simpa using all
    cases slot with
    | none =>
      obtain rfl := same step
      refine ⟨size,_,more,fun p mem s hs => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact have_ p mem s hs
      · obtain rfl := List.mem_singleton.mp mem
        cases is s hs
    | some y =>
      dsimp only at step
      simp only [lift,step_eq,bind_ok] at step
      have sub := U64.checked_sub_bv_spec y inputs.base
      cases d : U64.checked_sub y inputs.base with
      | none =>
        rw [d] at step
        obtain ⟨_,_,step⟩ := bound step
        obtain ⟨_,_,step⟩ := bound step
        obtain rfl := same step
        rintro _ ⟨⟩
      | some off =>
        rw [d] at step sub
        obtain ⟨r1,fits,step⟩ := bound step
        cases r1 with
        | Err e =>
          obtain ⟨_,_,step⟩ := bound step
          obtain ⟨_,_,step⟩ := bound step
          obtain rfl := same step
          rintro _ ⟨⟩
        | Ok v =>
          obtain ⟨i1,number,step⟩ := bound step
          obtain ⟨⟨o,back⟩,got,step⟩ := bound step
          obtain ⟨inside,put⟩ := get_mut_run got
          rcases inside with rfl | ⟨x,rfl,lt⟩
          · obtain ⟨_,_,step⟩ := bound step
            obtain ⟨_,_,step⟩ := bound step
            obtain rfl := same step
            rintro _ ⟨⟩
          · obtain rfl := same step
            have hv : v.val = off.val := by
              have ⟨_,run,is⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec off)
              have := same (run.symm.trans fits)
              subst this
              by_cases small : off.val ≤ U32.max
              · obtain ⟨x,eq,is⟩ := is.1 small; cases eq; exact is
              · cases is.2 (by omega)
            have hi : i1.val = UScalar.val i := by rw [← same number]; exact wide i
            have put := put v lt
            refine ⟨?_,_,more,fun p mem s hs => ?_⟩
            · change (back (some v)).val.length = _
              rw [put,List.length_set]; exact size
            change ∃ w, (back (some v)).val[_]? = some w ∧ _
            rw [put,show vs.slice.val = vs.val from rfl]
            rcases List.mem_append.mp mem with mem | mem
            · obtain ⟨w,at_,is⟩ := have_ p mem s hs
              have other : p.2 ≠ i := by
                rw [← all] at apart
                exact (List.pairwise_append.mp apart).2.2 p mem (key,i) (by simp)
              refine ⟨w,?_,is⟩
              rw [List.getElem?_set_ne (fun h => other (UScalar.eq_of_val_eq (by omega)))]
              exact at_
            · obtain rfl := List.mem_singleton.mp mem
              cases is s hs
              have lt : i1.val < vs.val.length := lt
              refine ⟨v,by rw [hi] at lt ⊢; exact List.getElem?_set_self lt,?_⟩
              simp only at sub
              omega
#print axioms names_run
end UnwindNames
