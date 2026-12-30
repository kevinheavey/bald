import MachoDylibUses

/-! An older home of a library's names takes its place (`$ld$previous$`), if the image uses it. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
open MachoDylibCombine (step got rounds indexed at_ at_mut)
open MachoDylibUses (From from_is)
namespace MachoDylibHomes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem counted {i n : Std.Usize} {v : Nat} (room : i.val < v) (most : v ≤ Std.Usize.max) (run : i + 1#usize = ok n ∨ lift (Std.Usize.wrapping_add i 1#usize) = ok n) : n.val = i.val+1 := by
  obtain ⟨w,checked,wrapped,value⟩ := Straight.plusSize i 1#usize (by change _ + 1 ≤ _; omega)
  rcases run with run | run
  · rw [checked] at run; rw [← got run]; exact value
  · rw [wrapped] at run; rw [← got run]; exact value

/-- Some import comes from the older library. -/
def Used (imported : bald_macho_name_map.NameSet) (ordinals : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (count : Std.Usize) (k : Nat) : Prop :=
  ∃ n, bald_macho_name_map.NameSet.contains imported n = ok true ∧ From ordinals count n k

theorem provides_is {edge : bald_macho_types.PreviousDylib} {imported ordinals names} {count : Std.Usize} (less : edge.provider.val < count.val)
    (few : count.val < 2^63) (run : provides edge imported ordinals names = ok true) : Used imported ordinals count edge.provider.val := by
  unfold provides provides_loop at run
  refine rounds (left := fun i : Std.Usize => edge.symbols.val.length - i.val) (keeps := fun _ => True) (post := fun b => b = true → Used imported ordinals count edge.provider.val) ?_ ?_ _ _ trivial run rfl
  · intro index next _ body
    unfold provides_loop.body at body
    dsimp only at body
    split at body
    · rename_i more
      have more : index.val < edge.symbols.val.length := by have : index.val < (alloc.vec.Vec.len edge.symbols).val := more; simpa using this
      have most := edge.symbols.property
      obtain ⟨v,_,body⟩ := step body
      obtain ⟨o,_,body⟩ := step body
      have on {r : Std.Usize} (h : (do let i ← index + 1#usize; ok (ControlFlow.cont (β := Bool) i)) = ok (.cont r) ∨
          (do let i ← lift (Std.Usize.wrapping_add index 1#usize); ok (ControlFlow.cont (β := Bool) i)) = ok (.cont r)) : r.val = index.val+1 := by
        rcases h with h | h <;> obtain ⟨n,sum,h⟩ := step h <;> obtain rfl : n = r := by simpa using h
        · exact counted more most (.inl sum)
        · exact counted more most (.inr sum)
      refine ⟨trivial,?_⟩
      suffices next.val = index.val+1 by omega
      cases o with
      | none => exact on (by first | exact .inl body | exact .inr body)
      | some n =>
        dsimp only at body
        obtain ⟨b,_,body⟩ := step body
        cases b with
        | false => exact on (by first | exact .inl (by simpa using body) | exact .inr (by simpa using body))
        | true =>
          simp only [ite_true] at body
          obtain ⟨o1,_,body⟩ := step body
          obtain ⟨b1,_,body⟩ := step body
          cases b1 with
          | true => simp at body
          | false => exact on (by first | exact .inl (by simpa using body) | exact .inr (by simpa using body))
    · simp at body
  · rintro index r _ body rfl
    unfold provides_loop.body at body
    dsimp only at body
    split at body
    · obtain ⟨v,_,body⟩ := step body
      obtain ⟨o,_,body⟩ := step body
      cases o with
      | none => obtain ⟨_,_,body⟩ := step body; simp at body
      | some n =>
        dsimp only at body
        obtain ⟨b,there,body⟩ := step body
        cases b with
        | false => simp only [Bool.false_eq_true,ite_false] at body; obtain ⟨_,_,body⟩ := step body; simp at body
        | true =>
          simp only [ite_true] at body
          obtain ⟨o1,get,body⟩ := step body
          obtain ⟨b1,same,body⟩ := step body
          cases b1 with
          | false => simp only [Bool.false_eq_true,ite_false] at body; obtain ⟨_,_,body⟩ := step body; simp at body
          | true =>
            refine ⟨n,there,(from_is ⟨o1,get⟩).mpr ?_⟩
            cases o1 with
            | none => simp [core.option.Option.is_some_and] at same
            | some o =>
              refine ⟨o,get,?_,less⟩
              have same : provides.closure.Insts.CoreOpsFunctionFnOnceTupleShared5DylibOrdinalBool.call_once edge o = ok true := by
                simpa [core.option.Option.is_some_and] using same
              unfold provides.closure.Insts.CoreOpsFunctionFnOnceTupleShared5DylibOrdinalBool.call_once at same
              obtain ⟨raw,raw_,same⟩ := step same
              obtain rfl : o = raw := by simpa [bald_macho_ids.DylibOrdinal.raw] using raw_
              obtain ⟨wide,wide_,same⟩ := step same
              obtain ⟨w,w_,value⟩ := Straight.result (UScalar.hcast_inBounds_spec .I64 edge.provider (by scalar_tac))
              rw [wide_] at w_
              obtain rfl := got w_
              obtain ⟨next,sum,same⟩ := step same
              have equal : o = next := by simpa using same
              rw [equal]
              obtain ⟨z,checked,wrapped,is⟩ := Straight.plusI64 wide 1#i64 (by have : (1#i64 : Std.I64).val = 1 := rfl; omega) (by have : (1#i64 : Std.I64).val = 1 := rfl; omega)
              have : z = next := by first | (rw [checked] at sum; exact got sum) | (rw [wrapped] at sum; exact got sum)
              rw [← this,is,value]; rfl
    · simp at body

theorem took_back {α} {v : Slice α} {i : Std.Usize} {x : α} {back : α → Slice α} (run : Slice.index_mut_usize v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold Slice.index_mut_usize at run
  obtain ⟨y,one,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : y = x ∧ Slice.set v i = back := by simpa using run
  exact ⟨indexed one,fun y => by simp⟩

/-- A library that is still listed as asked for, or not any more. -/
def released (u : bald_macho_core.DylibUse) (b : Bool) : bald_macho_core.DylibUse := { u with autolinked := u.autolinked || b }

/-- `fulfil` changes only the libraries whose names have an older home that the image uses. -/
theorem fulfil_is {previous : Slice bald_macho_types.PreviousDylib} {imported ordinals names} {uses uses' : Slice bald_macho_core.DylibUse} {count : Std.Usize}
    (inside : ∀ e ∈ previous.val, e.provider.val < count.val) (few : count.val < 2^63) (run : fulfil previous imported ordinals names uses = ok uses') :
    uses'.val.length = uses.val.length ∧ ∀ (k : Nat) u, uses.val[k]? = some u → ∃ b, uses'.val[k]? = some (released u b) ∧
      (b = true → ∃ e ∈ previous.val, e.parent.val = k ∧ Used imported ordinals count e.provider.val) := by
  unfold fulfil fulfil_loop at run
  refine rounds (left := fun x : Slice bald_macho_core.DylibUse × Std.Usize => previous.val.length - x.2.val)
    (keeps := fun x => x.1.val.length = uses.val.length ∧ ∀ (k : Nat) u, uses.val[k]? = some u → ∃ b, x.1.val[k]? = some (released u b) ∧
      (b = true → ∃ e ∈ previous.val, e.parent.val = k ∧ Used imported ordinals count e.provider.val))
    (post := fun r => r.val.length = uses.val.length ∧ ∀ (k : Nat) u, uses.val[k]? = some u → ∃ b, r.val[k]? = some (released u b) ∧
      (b = true → ∃ e ∈ previous.val, e.parent.val = k ∧ Used imported ordinals count e.provider.val)) ?_ ?_ _ _ ?_ run
  · rintro ⟨now,index⟩ ⟨after,next⟩ ⟨long,each⟩ body
    unfold fulfil_loop.body at body
    dsimp only at body long each ⊢
    split at body
    · rename_i more
      have more : index.val < previous.val.length := by have : index.val < (Slice.len previous).val := more; simpa using this
      obtain ⟨edge,edge_,body⟩ := step body
      have edge_ := List.mem_of_getElem? (indexed edge_)
      obtain ⟨b,gives,body⟩ := step body
      obtain ⟨u1,put,body⟩ := step body
      obtain ⟨n,sum,body⟩ := step body
      obtain ⟨rfl,rfl⟩ : u1 = after ∧ n = next := by simpa using body
      have next_ : n.val = index.val+1 := counted more previous.property (by first | exact .inl sum | exact .inr sum)
      refine ⟨?_,by omega⟩
      cases b with
      | false =>
        obtain rfl : now = u1 := by simpa using put
        exact ⟨long,each⟩
      | true =>
        simp only [ite_true] at put
        obtain ⟨⟨old,back⟩,took,put⟩ := step put
        obtain rfl : back { old with autolinked := true } = u1 := by simpa using put
        obtain ⟨old_,back_⟩ := took_back took
        rw [back_]
        refine ⟨by rw [List.length_set]; exact long,fun k u u_ => ?_⟩
        obtain ⟨b,now_,why⟩ := each k u u_
        by_cases mine : edge.parent.val = k
        · subst mine
          rw [now_] at old_
          obtain rfl := Option.some.inj old_
          refine ⟨true,?_,fun _ => ⟨edge,edge_,rfl,provides_is (inside edge edge_) few gives⟩⟩
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp now_).1]
          simp [released]
        · exact ⟨b,by rw [List.getElem?_set_ne mine]; exact now_,why⟩
    · simp at body
  · rintro ⟨now,index⟩ r ⟨long,each⟩ body
    unfold fulfil_loop.body at body
    dsimp only at body long each ⊢
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      simp at body
    · obtain rfl : now = r := by simpa using body
      exact ⟨long,each⟩
  · exact ⟨rfl,fun k u h => ⟨false,by rw [h]; simp [released],fun no => by cases no⟩⟩

#print axioms provides_is
#print axioms fulfil_is
end MachoDylibHomes
