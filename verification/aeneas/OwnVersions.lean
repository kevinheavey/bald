import LoaderNames
import VersionText

/-! The versions that a file defines: each number belongs to one record of `.gnu.version_d`, which has the name of the version. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_layout_types (VerDef DynStringOffset)
open PartialLoop (Gives next_element bound pushed)
open LoaderNames (closed append_exact)
open MapLooks (look)
open VersionText (Plain inserted plus16)
open core.iter.traits.iterator (Iterator.Yields)
namespace OwnVersions
variable {N : Type} [DecidableEq N]

/-- The record has the name and its hash. -/
def Reads (table : List Std.U8) (d : VerDef) (text : Slice Std.U8) : Prop :=
  bald_elf_hash.elf_hash text = ok d.hash ∧ closed text <+: table.drop d.name_off.val

theorem Reads.more {table : List Std.U8} {d : VerDef} {text : Slice Std.U8} (here : Reads table d text) (more : List Std.U8) :
    Reads (table ++ more) d text := by
  refine ⟨here.1,here.2.trans ?_⟩
  rw [List.drop_append]
  exact List.prefix_append _ _

theorem last {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β} (h : List.Forall₂ R xs ys) (one : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons one .nil
  | cons a _ ih => exact .cons a ih

/-- The number `v` belongs to the record of the version `text`. -/
def Belongs (records : List VerDef) (table : List Std.U8) (v : Std.U16) (text : Slice Std.U8) : Prop :=
  ∃ i d, records[i]? = some d ∧ v.val = i + 1 ∧ d.ndx = v ∧ Reads table d text

theorem Belongs.more {records : List VerDef} {table : List Std.U8} {v : Std.U16} {text : Slice Std.U8} (here : Belongs records table v text)
    (records' : List VerDef) (more : List Std.U8) : Belongs (records ++ records') (table ++ more) v text := by
  obtain ⟨i,d,at_,is,num,reads⟩ := here
  exact ⟨i,d,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_).1]; exact at_,is,num,reads.more more⟩

/-- All records are numbered from 1 on, and each name leads to its record. -/
structure Known (bytes : N → Slice Std.U8) (has : own.Own N) (table : List Std.U8) : Prop where
  numbered : ∀ (i : Nat) d, has.records.val[i]? = some d → d.ndx.val = i + 1
  named : ∀ n v, look has.numbers n = some v → Belongs has.records.val table v (bytes n)

section
variable {inst : needs.Name N} {bytes : N → Slice Std.U8}

omit [DecidableEq N] in
theorem push (has : own.Own N) (table : alloc.vec.Vec Std.U8) (text : Slice Std.U8) (flags : Std.U16)
    (few : has.records.val.length < 2^15) (room : table.val.length + (closed text).length ≤ Std.U32.max) :
    Gives (own.Own.push inst has table text flags) fun r => ∃ d, r.2.1.records.val = has.records.val ++ [d] ∧ r.2.1.numbers = has.numbers ∧
      r.2.2.val = table.val ++ closed text ∧ d.ndx = r.1 ∧ r.1.val = has.records.val.length + 1 ∧ Reads r.2.2.val d text ∧ d.flags = flags := by
  unfold own.Own.push
  have cast_ : (UScalar.cast .U16 (alloc.vec.Vec.len has.records)).val = has.records.val.length := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp; omega)
  obtain ⟨z,checked,wrapped,is_z⟩ := plus16 (UScalar.cast .U16 (alloc.vec.Vec.len has.records)) 1#u16 (by rw [cast_]; scalar_tac)
  rw [cast_] at is_z
  refine Gives.step fun i1 cast_run => Gives.step fun ndx plus => Gives.step fun ⟨o,table'⟩ added => Gives.step fun h hashed => Gives.step fun v pushes => Gives.ret ?_
  obtain rfl : UScalar.cast .U16 (alloc.vec.Vec.len has.records) = i1 := by simpa [lift] using cast_run
  obtain rfl : z = ndx := by simpa [checked,wrapped,lift] using plus
  obtain ⟨o',t',run,is_o,is_t⟩ := append_exact table text room
  obtain ⟨rfl,rfl⟩ : o' = o ∧ t' = table' := by simpa using run.symm.trans added
  exact ⟨_,pushed _ pushes,rfl,is_t,rfl,is_z,⟨hashed,by rw [is_t]; dsimp only; rw [is_o,List.drop_left]⟩,rfl⟩

variable (plain : Plain inst bytes)
include plain

theorem define {has : own.Own N} {table : alloc.vec.Vec Std.U8} (known : Known bytes has table.val) (n : N)
    (few : has.records.val.length < 2^15) (room : table.val.length + (closed (bytes n)).length ≤ Std.U32.max) :
    Gives (own.Own.define inst has table n) fun r => Known bytes r.2.1 r.2.2.val ∧ Belongs r.2.1.records.val r.2.2.val r.1 (bytes n) ∧
      (∃ d, r.2.1.records.val = has.records.val ++ [d]) ∧ r.2.2.val = table.val ++ closed (bytes n) := by
  unfold own.Own.define
  refine Gives.step fun text read => ?_
  obtain rfl : bytes n = text := by simpa [plain.read] using read
  refine Gives.step fun ⟨ndx,has',table'⟩ ran => ?_
  obtain ⟨d,records_,numbers_,table_,num,is,reads,-⟩ := push has table (bytes n) _ few room _ ran
  refine Gives.step fun ⟨old,numbers'⟩ new => Gives.ret ?_
  have looks := inserted _ _ (plain.same n) _ _ _ _ _ new
  dsimp only at *
  have mine : Belongs has'.records.val table'.val ndx (bytes n) :=
    ⟨has.records.val.length,d,by rw [records_]; simp,is,num,reads⟩
  refine ⟨⟨fun i e at_ => ?_,fun m v at_ => ?_⟩,mine,⟨d,records_⟩,table_⟩
  · dsimp only at at_
    rw [records_] at at_
    by_cases y : i < has.records.val.length
    · rw [List.getElem?_append_left y] at at_; exact known.numbered i e at_
    · have : i = has.records.val.length := by have := (List.getElem?_eq_some_iff.1 at_).1; simp at this; omega
      subst this
      obtain rfl : d = e := by simpa using at_
      rw [num]; exact is
  · dsimp only at at_ ⊢
    rw [looks] at at_
    split at at_
    · rename_i x
      obtain rfl := Option.some.inj at_
      subst x; exact mine
    · rw [records_,table_]
      exact (known.named m v (by rw [← numbers_]; exact at_)).more _ _

/-- What a node of the version script gets: a named one its own record, an anonymous one the number of the default node, if there is one before it. -/
def Stands (records : List VerDef) (table : List Std.U8) (bytes : N → Slice Std.U8) (default : Option Std.Usize) (before : List Std.U16) (node : Option N) (v : Std.U16) : Prop :=
  match node with
  | some n => Belongs records table v (bytes n)
  | none => v = ((default.bind fun d => before[d.val]?).getD 1#u16)

omit plain in
/-- The number of a symbol that the script puts into a node. -/
theorem node_right (nodes : Slice Std.U16) (default : Option Std.Usize) :
    Gives (own.node_number nodes default) fun v => v = ((default.bind fun d => nodes.val[d.val]?).getD 1#u16) := by
  unfold own.node_number
  cases default with
  | none => exact Gives.ret (by simp [bald_elf_types.VER_NDX_GLOBAL])
  | some d =>
    refine Gives.step fun o got => ?_
    have is : o = nodes.val[d.val]? := by
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,ok.injEq] at got
      rw [← got]; simp
    subst is
    cases h : nodes.val[d.val]? with
    | none => exact Gives.ret (by simp [bald_elf_types.VER_NDX_GLOBAL,h])
    | some v => exact Gives.ret (by simp [h])

/-- The names of nodes that have one, in the table. -/
def strings (bytes : N → Slice Std.U8) (ns : List (Option N)) : List Std.U8 := ns.flatMap fun n => match n with | some n => closed (bytes n) | none => []

/-- Every node of a version script gets its number. -/
theorem nodes_numbered {T : Type} (it : core.iter.traits.iterator.Iterator T (Option N)) (iter : T) (ns : List (Option N)) (yields : it.Yields iter ns)
    {has : own.Own N} {table : alloc.vec.Vec Std.U8} (known : Known bytes has table.val) (default : Option Std.Usize)
    (few : has.records.val.length + ns.length ≤ 2^15) (room : table.val.length + (strings bytes ns).length ≤ Std.U32.max) :
    Gives (own.Own.define_nodes inst it has table iter default) fun r => Known bytes r.2.1 r.2.2.val ∧
      has.records.val <+: r.2.1.records.val ∧ r.1.val.length = ns.length ∧ (∃ more, r.2.2.val = table.val ++ more) ∧
      ∀ (i : Nat) n v, ns[i]? = some n → r.1.val[i]? = some v → Stands r.2.1.records.val r.2.2.val bytes default (r.1.val.take i) n v := by
  unfold own.Own.define_nodes own.Own.define_nodes_loop
  refine Gives.loops (fun x => ∃ done rest, ns = done ++ rest ∧ it.Yields x.1 rest ∧ Known bytes x.2.1 x.2.2.1.val ∧ x.2.2.2.val.length = done.length ∧
    (∃ new, x.2.1.records.val = has.records.val ++ new ∧ new.length ≤ done.length) ∧ x.2.2.1.val = table.val ++ strings bytes done ∧
    ∀ (i : Nat) n v, done[i]? = some n → x.2.2.2.val[i]? = some v →
      Stands x.2.1.records.val x.2.2.1.val bytes default (x.2.2.2.val.take i) n v) ?_
    ⟨[],ns,rfl,yields,known,by simp,⟨[],by simp,by simp⟩,by simp [strings],by simp⟩
  rintro ⟨iter,has',table',nodes⟩ ⟨done,rest,rfl,yields,known',long,⟨new,records_,short⟩,table_,all⟩
  dsimp only at yields known' long records_ table_ all ⊢
  unfold own.Own.define_nodes_loop.body
  cases yields with
  | nil stop =>
    rw [stop]
    refine Gives.step fun x eq => ?_
    obtain rfl := (show _ = x by simpa using eq)
    refine Gives.ret ⟨known',by rw [records_]; exact List.prefix_append _ _,by simpa using long,⟨_,table_⟩,fun i n v at_ => all i n v (by simpa using at_)⟩
  | @cons _ iter' name_ rest step more =>
    rw [step]
    refine Gives.step fun x eq => ?_
    obtain rfl := (show _ = x by simpa using eq)
    refine Gives.step fun ⟨has'',table'',v⟩ one => Gives.step fun nodes' pushes => Gives.ret ?_
    have nodes_ := pushed _ pushes
    simp only [List.length_append,List.length_cons,strings,List.flatMap_append,List.flatMap_cons] at few room
    have table_' : table'.val.length = table.val.length + (strings bytes done).length := by rw [table_,List.length_append]
    have result : Known bytes has'' table''.val ∧ (∃ new', has''.records.val = has'.records.val ++ new' ∧ new'.length ≤ 1) ∧
        table''.val = table'.val ++ strings bytes [name_] ∧ Stands has''.records.val table''.val bytes default nodes.val name_ v := by
      cases name_ with
      | none =>
        obtain ⟨v',ran,eq⟩ := bound one
        obtain ⟨rfl,rfl,rfl⟩ : has' = has'' ∧ table' = table'' ∧ v' = v := by simpa using eq
        refine ⟨known',⟨[],by simp,by simp⟩,by simp [strings],?_⟩
        have := node_right _ _ _ ran
        rwa [show (alloc.vec.Vec.deref nodes).val = nodes.val by unfold alloc.vec.Vec.deref; rw [Slice.from_val]] at this
      | some n =>
        obtain ⟨⟨v',h',t'⟩,ran,eq⟩ := bound one
        obtain ⟨rfl,rfl,rfl⟩ : h' = has'' ∧ t' = table'' ∧ v' = v := by simpa using eq
        obtain ⟨k,b,⟨d,r⟩,t⟩ := define plain known' n (by rw [records_,List.length_append]; omega) (by simp only [strings] at table_'; dsimp only at room; omega) _ ran
        exact ⟨k,⟨[d],r,by simp⟩,by rw [t]; simp [strings],b⟩
    obtain ⟨known'',⟨new',records_',short'⟩,table_'',stands⟩ := result
    refine ⟨done ++ [name_],rest,by simp,more,known'',by rw [nodes_]; simp [long],⟨new ++ new',by rw [records_',records_,List.append_assoc],by simp; omega⟩,
      by rw [table_'',table_]; simp [strings],fun i n w at_n at_w => ?_⟩
    dsimp only at at_w ⊢
    rw [nodes_] at at_w ⊢
    by_cases y : i < done.length
    · rw [List.getElem?_append_left y] at at_n
      rw [List.getElem?_append_left (by omega)] at at_w
      have old := all i n w at_n at_w
      rw [List.take_append_of_le_length (by omega)]
      cases n with
      | none => exact old
      | some n => rw [records_',table_'']; exact Belongs.more old _ _
    · have : i = done.length := by have := (List.getElem?_eq_some_iff.1 at_n).1; simp at this; omega
      subst this
      obtain rfl : name_ = n := by simpa using at_n
      obtain rfl : v = w := by rw [← long] at at_w; simpa using at_w
      rw [← long,List.take_left]
      exact stands

/-- Versions that only `.symver` names. -/
theorem all_defined {has : own.Own N} {table : alloc.vec.Vec Std.U8} (known : Known bytes has table.val) (names : Slice N)
    (few : has.records.val.length + names.val.length ≤ 2^15) (room : table.val.length + (strings bytes (names.val.map some)).length ≤ Std.U32.max) :
    Gives (own.Own.define_all inst has table names) fun r => Known bytes r.1 r.2.val ∧ has.records.val <+: r.1.records.val ∧ ∃ more, r.2.val = table.val ++ more := by
  unfold own.Own.define_all own.Own.define_all_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Gives.loops (fun x => x.1.slice = names ∧ Known bytes x.2.1 x.2.2.val ∧
    (∃ new, x.2.1.records.val = has.records.val ++ new ∧ new.length ≤ x.1.i) ∧ x.2.2.val = table.val ++ strings bytes ((names.val.take x.1.i).map some)) ?_
    ⟨rfl,known,⟨[],by simp,by simp⟩,by simp [strings]⟩
  rintro ⟨it,has',table'⟩ ⟨same,known',⟨new,records_,short⟩,table_⟩
  dsimp only at same known' records_ short table_ ⊢
  unfold own.Own.define_all_loop.body
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  obtain ⟨keeps,-,more⟩ := next_element _ got
  dsimp only at keeps more
  cases o with
  | none => exact Gives.ret ⟨known',by rw [records_]; exact List.prefix_append _ _,_,table_⟩
  | some n =>
    obtain ⟨at_,i_⟩ := more n rfl
    rw [same] at at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.1 at_
    have split : names.val = names.val.take it.i ++ n :: names.val.drop (it.i + 1) := by
      rw [← is,List.getElem_cons_drop,List.take_append_drop]
    have size : (strings bytes (names.val.map some)).length =
        (strings bytes ((names.val.take it.i).map some)).length + (closed (bytes n)).length + (strings bytes ((names.val.drop (it.i + 1)).map some)).length := by
      conv => lhs; rw [split]
      simp [strings]; omega
    refine Gives.step fun ⟨v,has'',table''⟩ ran => Gives.ret ?_
    obtain ⟨k,-,⟨d,r⟩,t⟩ := define plain known' n (by rw [records_,List.length_append]; omega) (by rw [table_,List.length_append]; omega) _ ran
    dsimp only at k r t ⊢
    refine ⟨keeps.trans same,k,⟨new ++ [d],by rw [r,records_,List.append_assoc],by simp; omega⟩,?_⟩
    rw [t,table_,i_,List.take_add_one,at_]
    simp [strings]

/-- The number for a symbol with a version: that of the record of this version, and hidden unless it is the default. -/
theorem bound_right {has : own.Own N} {table : List Std.U8} (known : Known bytes has table) (n : N) (default : Bool) :
    Gives (own.Own.bound inst has n default) fun o => ∀ r, o = some r → ∃ v, Belongs has.records.val table v (bytes n) ∧
      r = if default then v else v ||| 32768#u16 := by
  unfold own.Own.bound
  simp only [std.collections.hash.map.HashMap.get,MapLooks.found _ _ _ (plain.same n),bind_ok]
  cases at_ : look has.numbers n with
  | none =>
    simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]
    exact Gives.ret fun r h => by cases h
  | some v =>
    simp only [core.option.Try.branch,bind_ok]
    cases default with
    | true => exact Gives.ret fun r h => ⟨v,known.named n v at_,by simpa using h.symm⟩
    | false =>
      refine Gives.step fun x eq => Gives.ret fun r h => ⟨v,known.named n v at_,?_⟩
      obtain rfl : v ||| bald_elf_types.VERSYM_HIDDEN = x := by simpa [lift] using eq
      simpa [bald_elf_types.VERSYM_HIDDEN] using h.symm

/-- What `.symver` gives a symbol: `foo@` has the version of the file, hidden, and any other name that of its record. -/
theorem explicit_right {has : own.Own N} {table : List Std.U8} (known : Known bytes has table) (n : N) (default : Bool) :
    Gives (own.Own.explicit inst has n default) fun o => if (bytes n).val = [] then o = if default then none else some 32769#u16
      else ∀ r, o = some r → ∃ v, Belongs has.records.val table v (bytes n) ∧ r = if default then v else v ||| 32768#u16 := by
  unfold own.Own.explicit
  refine Gives.step fun text read => Gives.step fun b empty => ?_
  obtain rfl : bytes n = text := by simpa [plain.read] using read
  have empty : b = decide ((bytes n).val = []) := by
    simp only [core.slice.Slice.is_empty,ok.injEq] at empty
    rw [← empty]; simp
  cases b with
  | false =>
    have some_ : ¬(bytes n).val = [] := of_decide_eq_false empty.symm
    exact Gives.imp (bound_right plain known n default) fun o good => by rw [ite_eq_right some_]; exact good
  | true =>
    have none_ : (bytes n).val = [] := of_decide_eq_true empty.symm
    cases default with
    | true => exact Gives.ret (by rw [ite_eq_left none_]; rfl)
    | false =>
      refine Gives.step fun x eq => Gives.ret (by
        rw [ite_eq_left none_]
        obtain rfl : bald_elf_types.VER_NDX_GLOBAL ||| bald_elf_types.VERSYM_HIDDEN = x := by simpa [lift] using eq
        simp only [bald_elf_types.VER_NDX_GLOBAL,bald_elf_types.VERSYM_HIDDEN]
        decide)

/-- Flags and parents: the record keeps its number and name, and each parent that the file defines is read by its name. -/
theorem described {T : Type} (it : core.iter.traits.iterator.Iterator T N) (iter : T) (parents : List N) (yields : it.Yields iter parents)
    {has : own.Own N} {table : List Std.U8} (known : Known bytes has table) (number flags : Std.U16) (positive : 1 ≤ number.val) :
    Gives (own.Own.describe inst it has number flags iter) fun r => Known bytes r table ∧ ∃ d, has.records.val[number.val - 1]? = some d ∧
      ∃ offsets : alloc.vec.Vec DynStringOffset, r.records.val = has.records.val.set (number.val - 1) { d with flags := flags, parent_name_offsets := offsets } ∧
        List.Forall₂ (fun p o => closed (bytes p) <+: table.drop o.val) (parents.filter fun p => (look has.numbers p).isSome) offsets.val := by
  have back (v : Std.U16) (pos : 1 ≤ v.val) : ∃ i, (UScalar.cast .Usize v) - 1#usize = ok i ∧ Std.Usize.wrapping_sub (UScalar.cast .Usize v) 1#usize = i ∧ i.val = v.val - 1 := by
    have wide : (UScalar.cast .Usize v).val = v.val := by simp
    obtain ⟨z,a,b,c⟩ := Straight.minusSize (UScalar.cast .Usize v) 1#usize (by rw [wide]; exact pos)
    exact ⟨z,a,b,by rw [c,wide]; rfl⟩
  unfold own.Own.describe own.Own.describe_loop
  refine Gives.step fun ⟨has',offsets⟩ ran => ?_
  obtain ⟨rfl,read⟩ : has' = has ∧ List.Forall₂ (fun p (o : DynStringOffset) => closed (bytes p) <+: table.drop o.val) (parents.filter fun p => (look has.numbers p).isSome) offsets.val := by
    refine Gives.loops (fun x => ∃ done rest, parents = done ++ rest ∧ it.Yields x.1 rest ∧
      List.Forall₂ (fun p (o : DynStringOffset) => closed (bytes p) <+: table.drop o.val) (done.filter fun p => (look has.numbers p).isSome) x.2.val)
      (post := fun r => r.1 = has ∧ List.Forall₂ (fun p (o : DynStringOffset) => closed (bytes p) <+: table.drop o.val) (parents.filter fun p => (look has.numbers p).isSome) r.2.val)
      ?_ ⟨[],parents,rfl,yields,.nil⟩ _ ran
    rintro ⟨iter,offsets⟩ ⟨done,rest,rfl,yields,read⟩
    dsimp only at yields read ⊢
    unfold own.Own.describe_loop.body
    cases yields with
    | nil stop =>
      rw [stop]
      refine Gives.step fun x eq => ?_
      obtain rfl := (show _ = x by simpa using eq)
      exact Gives.ret ⟨rfl,by simpa using read⟩
    | @cons _ iter' p rest step more =>
      rw [step]
      refine Gives.step fun x eq => ?_
      obtain rfl := (show _ = x by simpa using eq)
      refine Gives.step fun found got_ => ?_
      have at_ : look has.numbers p = found := by simpa using (MapLooks.found _ has.numbers p (plain.same p)).symm.trans got_
      cases found with
      | none => exact Gives.ret ⟨done ++ [p],rest,by simp,more,by simpa [at_] using read⟩
      | some v =>
        obtain ⟨i,d,at_d,is,num,reads⟩ := known.named p v at_
        obtain ⟨z,checked,wrapped,is_z⟩ := back v (by omega)
        refine Gives.step fun w wide => Gives.step fun j minus => Gives.step fun e got => Gives.step fun offsets' pushes => Gives.ret ?_
        obtain rfl : UScalar.cast .Usize v = w := by simpa [lift] using wide
        obtain rfl : z = j := by simpa [checked,wrapped,lift] using minus
        have at_e := PartialLoop.got _ got
        rw [is_z,is,Nat.add_sub_cancel,at_d] at at_e
        obtain rfl := Option.some.inj at_e
        refine ⟨done ++ [p],rest,by simp,more,?_⟩
        rw [pushed _ pushes,List.filter_append,show [p].filter (fun p => (look has.numbers p).isSome) = [p] by simp [at_]]
        exact last read reads.2
  obtain ⟨z,checked,wrapped,is_z⟩ := back number positive
  refine Gives.step fun w wide => Gives.step fun j minus => Gives.step fun ⟨d,put⟩ got => Gives.ret ?_
  obtain rfl : UScalar.cast .Usize number = w := by simpa [lift] using wide
  obtain rfl : z = j := by simpa [checked,wrapped,lift] using minus
  obtain ⟨at_d,puts⟩ := PartialLoop.got_mut _ got
  dsimp only at at_d puts ⊢
  rw [is_z] at at_d puts
  have lt := (List.getElem?_eq_some_iff.1 at_d).1
  refine ⟨⟨fun i e at_ => ?_,fun n v at_ => ?_⟩,d,at_d,offsets,puts _,read⟩
  · dsimp only at at_
    rw [puts] at at_
    by_cases y : i = number.val - 1
    · subst y
      rw [List.getElem?_set_self lt] at at_
      obtain rfl := Option.some.inj at_
      exact known.numbered _ d at_d
    · rw [List.getElem?_set_ne (Ne.symm y)] at at_
      exact known.numbered i e at_
  · obtain ⟨i,e,at_e,is,num,reads⟩ := known.named n v at_
    dsimp only
    rw [puts]
    by_cases y : i = number.val - 1
    · subst y
      rw [at_d] at at_e
      obtain rfl := Option.some.inj at_e
      exact ⟨_,_,List.getElem?_set_self lt,is,num,reads⟩
    · exact ⟨i,e,by rw [List.getElem?_set_ne (Ne.symm y)]; exact at_e,is,num,reads⟩
end
#print axioms define
#print axioms nodes_numbered
#print axioms all_defined
#print axioms bound_right
#print axioms explicit_right
#print axioms node_right
#print axioms described
end OwnVersions
