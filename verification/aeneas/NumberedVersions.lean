import LoaderNames
import VersionText

/-! The versions that a file needs from its libraries: each has a number of its own, and a record with this number and its name. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open bald_layout_types (VersionRequirement DynStringOffset)
open PartialLoop (Gives bound)
open LoaderNames (closed append_exact)
open MapLooks (look)
open VersionText (Plain inserted)
namespace NumberedVersions
variable {N : Type} [DecidableEq N]

/-- The record has the name and its hash. -/
def Says (table : List Std.U8) (r : VersionRequirement) (text : Slice Std.U8) : Prop :=
  bald_elf_hash.elf_hash text = ok r.hash ∧ closed text <+: table.drop r.«name».val

theorem Says.more {table : List Std.U8} {r : VersionRequirement} {text : Slice Std.U8} (here : Says table r text) (more : List Std.U8) :
    Says (table ++ more) r text := by
  refine ⟨here.1,here.2.trans ?_⟩
  rw [List.drop_append]
  exact List.prefix_append _ _

/-- The versions in the list have the numbers from `first` on, and records that say so. -/
structure State (bytes : N → Slice Std.U8) (base : Nat) (start : List Std.U8) (has : needs.Needs N) (table : List Std.U8) : Prop where
  first : has.first.val = base
  few : base + has.list.val.length ≤ 2^15
  known : ∀ a i, look has.numbers a = some i → ∃ (k : Nat) (e : needs.Need N), has.list.val[k]? = some e ∧ e.version = a ∧ i.val = base + k
  each : ∀ (k : Nat) (e : needs.Need N), has.list.val[k]? = some e → (∃ i, look has.numbers e.version = some i ∧ i.val = base + k) ∧
    e.record.index.val = base + k ∧ Says table e.record (bytes e.version.2)
  grown : start <+: table

/-- What had a number keeps it, and a record that isn't weak stays so. -/
def Grows (l l' : List (needs.Need N)) : Prop :=
  ∀ (k : Nat) (e : needs.Need N), l[k]? = some e → ∃ e' : needs.Need N, l'[k]? = some e' ∧ e'.version = e.version ∧ (e.record.flags = 0#u16 → e'.record.flags = 0#u16)

omit [DecidableEq N] in
theorem Grows.same (l : List (needs.Need N)) : Grows l l := fun _ e h => ⟨e,h,rfl,id⟩

omit [DecidableEq N] in
theorem Grows.trans {a b c : List (needs.Need N)} (one : Grows a b) (two : Grows b c) : Grows a c := by
  intro k e h
  obtain ⟨e1,h1,v1,f1⟩ := one k e h
  obtain ⟨e2,h2,v2,f2⟩ := two k e1 h1
  exact ⟨e2,h2,v2.trans v1,f2 ∘ f1⟩

theorem read_at {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y at_
    obtain rfl : y = x := by simpa using ran
    simpa using at_

/-- `n` is the number of this version. If a use of it is firm, then the record isn't weak: a loader refuses a library without the version. -/
def Has (base : Nat) (l : List (needs.Need N)) (a : DsoId × N) (firm : Bool) (n : Std.U16) : Prop :=
  ∃ (k : Nat) (e : needs.Need N), l[k]? = some e ∧ e.version = a ∧ n.val = base + k ∧ (firm = true → e.record.flags = 0#u16)

omit [DecidableEq N] in
theorem Has.more {base : Nat} {l l' : List (needs.Need N)} {a : DsoId × N} {firm : Bool} {n : Std.U16} (here : Has base l a firm n)
    (grows : Grows l l') : Has base l' a firm n := by
  obtain ⟨k,e,at_,is,num,flags⟩ := here
  obtain ⟨e',at_',is',flags'⟩ := grows k e at_
  exact ⟨k,e',at_',is'.trans is,num,flags' ∘ flags⟩

section
variable {inst : needs.Name N} {bytes : N → Slice Std.U8} (plain : Plain inst bytes)

theorem appended (table : alloc.vec.Vec Std.U8) (text : Slice Std.U8) :
    Gives (needs.append_checked table text) fun r => ∀ o, r.1 = .Ok o → o.val = table.val.length ∧ r.2.val = table.val ++ closed text := by
  have most : (UScalar.cast .Usize core.num.U32.MAX).val = Std.U32.max := by
    simp [core.num.U32.MAX]
    rw [Std.U32.max_eq]; rfl
  unfold needs.append_checked
  refine Gives.step fun limit is_limit => ?_
  obtain rfl : UScalar.cast .Usize core.num.U32.MAX = limit := by simpa [lift] using is_limit
  refine Gives.step fun b small => Gives.step fun b1 refused => ?_
  obtain rfl : (!b) = b1 := by simpa [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not] using refused
  cases b with
  | false => exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun o h => by cases h
  | true =>
    have room : table.val.length + text.val.length < Std.U32.max := by
      by_cases short : Slice.len text < UScalar.cast .Usize core.num.U32.MAX
      · rw [ite_eq_left short] at small
        obtain ⟨i3,again,small⟩ := bound small
        obtain ⟨i5,minus,small⟩ := bound small
        obtain rfl : UScalar.cast .Usize core.num.U32.MAX = i3 := by simpa [lift] using again
        have short' : text.val.length < Std.U32.max := by rw [← most]; simpa using short
        obtain ⟨z,checked,wrapped,is_z⟩ := Straight.minusSize (UScalar.cast .Usize core.num.U32.MAX) (Slice.len text) (by rw [most]; simp; omega)
        obtain rfl : z = i5 := by simpa [checked,wrapped,lift] using minus
        have small : alloc.vec.Vec.len table < z := by simpa using small
        have small : table.val.length < z.val := by simpa using small
        rw [is_z,most] at small
        simp at small
        omega
      · rw [ite_eq_right short] at small; simp at small
    obtain ⟨o',t',run,is_o,is_t⟩ := append_exact table text (by simp only [closed,List.length_append,List.length_singleton]; omega)
    refine Gives.step fun ⟨o,t⟩ ran => Gives.ret fun o1 h => ?_
    obtain ⟨rfl,rfl⟩ : o' = o ∧ t' = t := by simpa using run.symm.trans ran
    obtain rfl : o' = o1 := by simpa using h
    exact ⟨is_o,is_t⟩

theorem counted (n : Std.Usize) : Gives (needs.validate_version_count n) fun r => ∀ u, r = .Ok u → n.val ≤ 2^15 := by
  have most : (UScalar.cast .Usize bald_elf_types.VERSYM_HIDDEN).val = 2^15 := by simp [bald_elf_types.VERSYM_HIDDEN]
  unfold needs.validate_version_count
  refine Gives.step fun limit is_limit => ?_
  obtain rfl : UScalar.cast .Usize bald_elf_types.VERSYM_HIDDEN = limit := by simpa [lift] using is_limit
  refine Gives.step fun b refused => ?_
  obtain rfl : (!decide (n ≤ UScalar.cast .Usize bald_elf_types.VERSYM_HIDDEN)) = b := by
    simpa [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not] using refused
  by_cases le : n ≤ UScalar.cast .Usize bald_elf_types.VERSYM_HIDDEN
  · intro r _ u _
    rw [← most]; exact le
  · simp only [le,decide_false,Bool.not_false,ite_true]
    exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun o h => by cases h

/-- The part of a function behind a `?`. -/
theorem passed {T E β : Type} {r : core.result.Result T E} {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result β} {post : β → Prop}
    (good : ∀ x, r = .Ok x → Gives (f (.Continue x)) post) (bad : ∀ e, r = .Err e → Gives (f (.Break (.Err e))) post) :
    Gives (core.result.Result.Insts.CoreOpsTry.branch r >>= f) post := by
  cases r with
  | Ok x =>
    refine Gives.step fun y eq => ?_
    obtain rfl := (show _ = y by simpa [core.result.Result.Insts.CoreOpsTry.branch] using eq)
    exact good x rfl
  | Err e =>
    refine Gives.step fun y eq => ?_
    obtain rfl := (show _ = y by simpa [core.result.Result.Insts.CoreOpsTry.branch] using eq)
    exact bad e rfl

/-- An error comes out as an error. -/
theorem failed {T E : Type} (e : E) : Gives (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e)) fun r => ∀ x, r ≠ .Ok x := by
  intro r ran x h
  subst h
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran

include plain

theorem same_key (a b : DsoId × N) : (Pair.Insts.CoreCmpEq bald_input_types.DsoId.Insts.CoreCmpEq inst.corecmpEqInst).partialEqInst.eq a b =
    ok (decide (a = b)) := by
  obtain ⟨d,n⟩ := a
  obtain ⟨e,m⟩ := b
  by_cases x : d = e <;> by_cases y : n = m <;>
    simp [core.tuple.PartialEqPair.eq,bald_input_types.DsoId.Insts.CoreCmpPartialEqDsoId.eq,plain.same,x,y]

/-- A version gets the number that it has, or the next one, a record and room for its name. The others keep theirs. -/
theorem number {base : Nat} {start : List Std.U8} {has : needs.Needs N} {table : alloc.vec.Vec Std.U8}
    (state : State bytes base start has table.val) (a : DsoId × N) (weak : Bool) :
    Gives (needs.Needs.number inst has table a weak) fun r => ∀ i, r.1 = .Ok i → State bytes base start r.2.1 r.2.2.val ∧
      Grows has.list.val r.2.1.list.val ∧ (∀ e ∈ r.2.1.list.val, (∃ e' ∈ has.list.val, e'.version = e.version) ∨ e.version = a) ∧
      Has base r.2.1.list.val a (!weak) i := by
  unfold needs.Needs.number
  refine Gives.step fun found got => ?_
  have there : look has.numbers a = found := by simpa using (MapLooks.found _ has.numbers a (same_key plain a)).symm.trans got
  cases found with
  | some index =>
    obtain ⟨k,e,at_k,is,num⟩ := state.known _ _ there
    cases weak with
    | true =>
      refine Gives.ret fun i h => ?_
      obtain rfl : index = i := by simpa using h
      exact ⟨state,.same _,fun e h => .inl ⟨e,h,rfl⟩,k,e,at_k,is,num,by simp⟩
    | false =>
      have ge : has.first.val ≤ index.val := by rw [state.first]; omega
      obtain ⟨z,checked,wrapped,is_z⟩ := Straight.minus16 index has.first ge
      refine Gives.step fun i minus => Gives.step fun place wide => Gives.step fun ⟨e',put⟩ change => Gives.ret fun j h => ?_
      obtain rfl : z = i := by simpa [checked,wrapped,lift] using minus
      obtain rfl : UScalar.cast .Usize z = place := by simpa [lift] using wide
      have at_place : (UScalar.cast .Usize z).val = k := by
        have : (UScalar.cast .Usize z).val = z.val := by simp
        rw [this,is_z,num,state.first]; omega
      obtain ⟨at_e,puts⟩ := PartialLoop.got_mut _ change
      dsimp only at at_e puts ⊢
      rw [at_place] at at_e puts
      obtain rfl : e = e' := by rw [at_k] at at_e; exact Option.some.inj at_e
      obtain rfl : index = j := by simpa using h
      have lt := (List.getElem?_eq_some_iff.1 at_k).1
      have now : ∀ (m : Nat) x, (has.list.val.set k { e with record := { e.record with flags := 0#u16 } })[m]? = some x →
          ∃ y, has.list.val[m]? = some y ∧ x.version = y.version ∧ x.record.index = y.record.index ∧ x.record.hash = y.record.hash ∧ x.record.«name» = y.record.«name» := by
        intro m x h
        by_cases y : m = k
        · subst y
          rw [List.getElem?_set_self lt] at h
          obtain rfl := Option.some.inj h
          exact ⟨e,at_k,rfl,rfl,rfl,rfl⟩
        · rw [List.getElem?_set_ne (Ne.symm y)] at h
          exact ⟨x,h,rfl,rfl,rfl,rfl⟩
      have old : ∀ (m : Nat) y, has.list.val[m]? = some y → ∃ x : needs.Need N, (has.list.val.set k { e with record := { e.record with flags := 0#u16 } })[m]? = some x ∧
          x.version = y.version ∧ (y.record.flags = 0#u16 → x.record.flags = 0#u16) := by
        intro m x h
        by_cases y : m = k
        · subst y
          rw [at_k] at h
          obtain rfl := Option.some.inj h
          exact ⟨_,List.getElem?_set_self lt,rfl,fun _ => rfl⟩
        · exact ⟨x,by rw [List.getElem?_set_ne (Ne.symm y)]; exact h,rfl,id⟩
      refine ⟨⟨state.first,by simpa [puts] using state.few,fun b i h => ?_,fun m x h => ?_,state.grown⟩,?_,fun x h => ?_,k,{ e with record := { e.record with flags := 0#u16 } },?_,is,num,fun _ => rfl⟩
      · obtain ⟨m,y,at_m,v,n⟩ := state.known b i h
        obtain ⟨x,at_x,vx,_⟩ := old m y at_m
        exact ⟨m,x,by dsimp only; rw [puts]; exact at_x,vx.trans v,n⟩
      · dsimp only at h
        rw [puts] at h
        obtain ⟨y,at_y,v,i,ha,na⟩ := now m x h
        obtain ⟨a1,a2,a3⟩ := state.each m y at_y
        rw [v,i]
        exact ⟨a1,a2,by unfold Says; rw [ha,na]; exact a3⟩
      · intro m y h
        rw [puts]; exact old m y h
      · rw [puts] at h
        obtain ⟨m,at_m⟩ := List.getElem?_of_mem h
        obtain ⟨y,at_y,v,_⟩ := now m x at_m
        exact .inl ⟨y,List.mem_of_getElem? at_y,v.symm⟩
      · rw [puts]; exact List.getElem?_set_self lt
  | none =>
    obtain ⟨d,n⟩ := a
    refine Gives.step fun i wide => Gives.step fun index plus => Gives.step fun i2 plus' => Gives.step fun r check => ?_
    obtain rfl : UScalar.cast .Usize has.first = i := by simpa [lift] using wide
    have wide : (UScalar.cast .Usize has.first).val = has.first.val := by simp
    have few := state.few
    obtain ⟨z,checked,wrapped,is_z⟩ := Straight.plusSize (UScalar.cast .Usize has.first) (alloc.vec.Vec.len has.list) (by rw [wide,state.first]; simp; scalar_tac)
    obtain rfl : z = index := by simpa [checked,wrapped,lift] using plus
    have is_z : z.val = base + has.list.val.length := by rw [is_z,wide,state.first]; simp
    obtain ⟨z2,checked,wrapped,is_z2⟩ := Straight.plusSize z 1#usize (by scalar_tac)
    obtain rfl : z2 = i2 := by simpa [checked,wrapped,lift] using plus'
    refine passed (fun u good => ?_) fun e _ => ?_
    · have room := counted _ _ check u good
      have room : base + has.list.val.length + 1 ≤ 2^15 := by rw [is_z2,is_z] at room; exact room
      refine Gives.step fun index1 narrow => Gives.step fun text read => Gives.step fun ⟨r1,table'⟩ app => ?_
      obtain rfl : UScalar.cast .U16 z = index1 := by simpa [lift] using narrow
      have num : (UScalar.cast .U16 z).val = base + has.list.val.length := by
        rw [UScalar.cast_val_eq,is_z]
        exact Nat.mod_eq_of_lt (by change _ < 2^16; omega)
      obtain rfl : bytes n = text := by simpa [plain.read] using read
      refine passed (fun o good => ?_) fun e _ => ?_
      · obtain ⟨at_o,table_⟩ := appended _ _ _ app o good
        dsimp only at table_
        refine Gives.step fun flags weak_ => Gives.step fun ⟨old,numbers'⟩ new => Gives.step fun h hashed => Gives.step fun list' push => Gives.ret fun j eq => ?_
        obtain rfl : UScalar.cast .U16 z = j := by simpa using eq
        have looks := inserted _ _ (same_key plain (d,n)) _ _ _ _ _ new
        have list_ := PartialLoop.pushed _ push
        dsimp only at looks list_ ⊢
        have mine : list'.val[has.list.val.length]? = some ⟨(d,n),⟨h,UScalar.cast .U16 z,flags,o⟩⟩ := by rw [list_]; simp
        have before : ∀ (m : Nat) y, has.list.val[m]? = some y → list'.val[m]? = some y := fun m y h => by
          rw [list_,List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
        refine ⟨⟨state.first,by rw [list_]; simp only [List.length_append,List.length_singleton]; omega,fun b i h => ?_,fun m x at_x => ?_,?_⟩,
          fun m y h => ⟨y,before m y h,rfl,id⟩,fun x at_x => ?_,_,_,mine,rfl,num,fun firm => ?_⟩
        · dsimp only at h
          rw [looks] at h
          split at h
          · rename_i eq
            obtain rfl := Option.some.inj h
            exact ⟨_,_,mine,eq.symm,num⟩
          · obtain ⟨m,y,at_m,v,n⟩ := state.known b i h
            exact ⟨m,y,before m y at_m,v,n⟩
        · dsimp only at at_x ⊢
          by_cases y : m < has.list.val.length
          · rw [list_,List.getElem?_append_left y] at at_x
            obtain ⟨⟨i,known,is⟩,a2,a3⟩ := state.each m x at_x
            refine ⟨⟨i,?_,is⟩,a2,by rw [table_]; exact a3.more _⟩
            rw [looks,ite_eq_right ?_]
            · exact known
            · intro same; rw [same,there] at known; cases known
          · have : m = has.list.val.length := by
              have := (List.getElem?_eq_some_iff.1 at_x).1
              rw [list_] at this; simp at this; omega
            subst this
            rw [mine] at at_x
            obtain rfl := Option.some.inj at_x
            refine ⟨⟨_,by rw [looks,ite_eq_left rfl],num⟩,num,hashed,?_⟩
            dsimp only
            rw [table_,at_o,List.drop_left]
        · rw [table_]; exact state.grown.trans (List.prefix_append _ _)
        · rw [list_] at at_x
          rcases List.mem_append.1 at_x with h | h
          · exact .inl ⟨x,h,rfl⟩
          · rw [List.mem_singleton.1 h]; exact .inr rfl
        · cases weak with
          | true => cases firm
          | false => simpa using weak_.symm
      · refine Gives.step fun r2 err => Gives.ret fun j h => ?_
        exact absurd h (failed _ _ err j)
    · refine Gives.step fun r2 err => Gives.ret fun j h => ?_
      exact absurd h (failed _ _ err j)
end

#print axioms number
end NumberedVersions
