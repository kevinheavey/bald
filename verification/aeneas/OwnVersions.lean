import NumberedVersions

/-! The versions that a file defines: each number belongs to one record of `.gnu.version_d`, which has the name of the version. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_layout_types (VerDef DynStringOffset)
open PartialLoop (Gives next_element bound pushed)
open LoaderNames (closed)
open NumberedVersions (appended counted passed failed)
open MapLooks (look)
open VersionText (Plain inserted)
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

/-- The number `v` belongs to the record of the version `text`. The first record is that of the file, and no version has it. -/
def Belongs (records : List VerDef) (table : List Std.U8) (v : Std.U16) (text : Slice Std.U8) : Prop :=
  ∃ i d, records[i]? = some d ∧ 0 < i ∧ v.val = i + 1 ∧ d.ndx = v ∧ Reads table d text

theorem Belongs.more {records : List VerDef} {table : List Std.U8} {v : Std.U16} {text : Slice Std.U8} (here : Belongs records table v text)
    (records' : List VerDef) (more : List Std.U8) : Belongs (records ++ records') (table ++ more) v text := by
  obtain ⟨i,d,at_,pos,is,num,reads⟩ := here
  exact ⟨i,d,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_).1]; exact at_,pos,is,num,reads.more more⟩

/-- All records are numbered from 1 on, and each name leads to its record. -/
structure Known (bytes : N → Slice Std.U8) (has : own.Own N) (table : List Std.U8) : Prop where
  numbered : ∀ (i : Nat) d, has.records.val[i]? = some d → d.ndx.val = i + 1
  named : ∀ n v, look has.numbers n = some v → Belongs has.records.val table v (bytes n)
  few : has.records.val.length < 2^15
  /-- All but the first record are of versions. -/
  each : ∀ (i : Nat) d, has.records.val[i+1]? = some d → d.flags = 0#u16 ∧ ∃ n, (look has.numbers n).isSome ∧ Reads table d (bytes n)

/-- No version loses its number, whatever comes later. -/
structure Keeps (has has' : own.Own N) (table table' : List Std.U8) : Prop where
  numbers : ∀ v text, Belongs has.records.val table v text → Belongs has'.records.val table' v text
  defined : ∀ n, (look has.numbers n).isSome → (look has'.numbers n).isSome
  grown : table <+: table'

theorem Reads.grown {table table' : List Std.U8} {d : VerDef} {text : Slice Std.U8} (here : Reads table d text) (more : table <+: table') : Reads table' d text := by
  obtain ⟨more,rfl⟩ := more
  exact here.more more

theorem Keeps.same (has : own.Own N) (table : List Std.U8) : Keeps has has table table := ⟨fun _ _ h => h,fun _ h => h,List.prefix_rfl⟩

theorem Keeps.trans {a b c : own.Own N} {t u w : List Std.U8} (one : Keeps a b t u) (two : Keeps b c u w) : Keeps a c t w :=
  ⟨fun v x h => two.numbers v x (one.numbers v x h),fun n h => two.defined n (one.defined n h),one.grown.trans two.grown⟩

section
variable {inst : needs.Name N} {bytes : N → Slice Std.U8}

omit [DecidableEq N] in
theorem push (has : own.Own N) (table : alloc.vec.Vec Std.U8) (text : Slice Std.U8) (flags : Std.U16) (few : has.records.val.length < 2^15) :
    Gives (own.Own.push inst has table text flags) fun r => ∀ ndx, r.1 = .Ok ndx → ∃ d, r.2.1.records.val = has.records.val ++ [d] ∧ r.2.1.numbers = has.numbers ∧
      r.2.2.val = table.val ++ closed text ∧ d.ndx = ndx ∧ ndx.val = has.records.val.length + 1 ∧ Reads r.2.2.val d text ∧ d.flags = flags ∧
      has.records.val.length + 1 < 2^15 := by
  unfold own.Own.push
  refine Gives.step fun ndx plus => Gives.step fun i1 plus' => Gives.step fun r check => ?_
  have len_ : (alloc.vec.Vec.len has.records).val = has.records.val.length := by simp
  obtain ⟨z,checked,wrapped,is_z⟩ := Straight.plusSize (alloc.vec.Vec.len has.records) 1#usize (by rw [len_]; scalar_tac)
  obtain rfl : z = ndx := by simpa [checked,wrapped,lift] using plus
  have is_z : z.val = has.records.val.length + 1 := by rw [is_z,len_]; rfl
  obtain ⟨z2,checked,wrapped,is_z2⟩ := Straight.plusSize z 1#usize (by rw [is_z]; scalar_tac)
  obtain rfl : z2 = i1 := by simpa [checked,wrapped,lift] using plus'
  refine passed (fun u good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
  have room := counted _ _ check u good
  have room : has.records.val.length + 2 ≤ 2^15 := by rw [is_z2,is_z] at room; exact room
  refine Gives.step fun ndx1 narrow => Gives.step fun ⟨r1,table'⟩ app => ?_
  obtain rfl : UScalar.cast .U16 z = ndx1 := by simpa [lift] using narrow
  have num : (UScalar.cast .U16 z).val = has.records.val.length + 1 := by
    rw [UScalar.cast_val_eq,is_z]
    exact Nat.mod_eq_of_lt (by change _ < 2^16; omega)
  refine passed (fun o good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
  obtain ⟨at_o,table_⟩ := appended _ _ _ app o good
  dsimp only at table_
  refine Gives.step fun h hashed => Gives.step fun v pushes => Gives.ret fun ndx eq => ?_
  obtain rfl : UScalar.cast .U16 z = ndx := by simpa using eq
  exact ⟨_,PartialLoop.pushed _ pushes,rfl,table_,rfl,num,⟨hashed,by rw [table_]; dsimp only; rw [at_o,List.drop_left]⟩,rfl,by omega⟩

/-- The record of the file. No name leads to it. -/
theorem file_right {has : own.Own N} {table : alloc.vec.Vec Std.U8} (known : Known bytes has table.val) (none_ : has.records.val = []) (text : Slice Std.U8) :
    Gives (own.Own.define_file inst has table text) fun r => ∀ u, r.1 = .Ok u → Known bytes r.2.1 r.2.2.val ∧ Keeps has r.2.1 table.val r.2.2.val ∧
      (∃ d, r.2.1.records.val = has.records.val ++ [d] ∧ Reads r.2.2.val d text ∧ d.flags = 1#u16) ∧ r.2.1.numbers = has.numbers := by
  unfold own.Own.define_file
  refine Gives.step fun ⟨r,has',table'⟩ ran => ?_
  refine passed (fun ndx good => Gives.ret fun _ _ => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
  obtain ⟨d,records_,numbers_,table_,num,is,reads,flags_,few⟩ := push has table text _ known.few _ ran ndx good
  dsimp only at records_ numbers_ table_ reads ⊢
  refine ⟨⟨fun i e at_ => ?_,fun n v at_ => ?_,by rw [records_]; simpa using few,fun i e at_ => (by rw [records_,none_] at at_; simp at at_)⟩,
    ⟨fun v x h => ?_,fun n h => (by rw [numbers_]; exact h),by rw [table_]; exact List.prefix_append _ _⟩,
    ⟨d,records_,reads,by simpa [bald_elf_types.VER_FLG_BASE] using flags_⟩,numbers_⟩
  · rw [records_] at at_
    by_cases y : i < has.records.val.length
    · rw [List.getElem?_append_left y] at at_; exact known.numbered i e at_
    · have : i = has.records.val.length := by have := (List.getElem?_eq_some_iff.1 at_).1; simp at this; omega
      subst this
      obtain rfl : d = e := by simpa using at_
      rw [num]; exact is
  · rw [records_,table_]
    exact (known.named n v (by rw [← numbers_]; exact at_)).more _ _
  · rw [records_,table_]; exact h.more _ _

variable (plain : Plain inst bytes)
include plain

theorem define {has : own.Own N} {table : alloc.vec.Vec Std.U8} (known : Known bytes has table.val) (some_ : has.records.val ≠ []) (n : N) :
    Gives (own.Own.define inst has table n) fun r => ∀ v, r.1 = .Ok v → Known bytes r.2.1 r.2.2.val ∧ Belongs r.2.1.records.val r.2.2.val v (bytes n) ∧
      Keeps has r.2.1 table.val r.2.2.val ∧ (look r.2.1.numbers n).isSome ∧ has.records.val.length < r.2.1.records.val.length ∧
      (∀ d, has.records.val.head? = some d → r.2.1.records.val.head? = some d) ∧ has.records.val.length < v.val ∧
      ∀ m, (look r.2.1.numbers m).isSome → m = n ∨ (look has.numbers m).isSome := by
  unfold own.Own.define
  refine Gives.step fun text read => ?_
  obtain rfl : bytes n = text := by simpa [plain.read] using read
  refine Gives.step fun ⟨r,has',table'⟩ ran => ?_
  refine passed (fun ndx good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
  obtain ⟨d,records_,numbers_,table_,num,is,reads,flags_,few⟩ := push has table (bytes n) _ known.few _ ran ndx good
  refine Gives.step fun ⟨old,numbers'⟩ new => Gives.ret fun v eq => ?_
  obtain rfl : ndx = v := by simpa using eq
  have looks := inserted _ _ (plain.same n) _ _ _ _ _ new
  dsimp only at *
  have mine : Belongs has'.records.val table'.val ndx (bytes n) :=
    ⟨has.records.val.length,d,by rw [records_]; simp,List.length_pos_iff.2 some_,is,num,reads⟩
  have more : ∀ m, (look has.numbers m).isSome → (look numbers' m).isSome := fun m h => by
    rw [looks]
    split
    · rfl
    · rw [numbers_]; exact h
  refine ⟨⟨fun i e at_ => ?_,fun m v at_ => ?_,by rw [records_]; simpa using few,fun i e at_ => ?_⟩,mine,⟨fun v x h => ?_,more,by rw [table_]; exact List.prefix_append _ _⟩,
    by rw [looks,ite_eq_left rfl]; rfl,by rw [records_]; simp,fun d h => (by rw [records_,List.head?_append,h]; rfl),by omega,fun m h => ?_⟩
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
  · dsimp only at at_ ⊢
    rw [records_] at at_
    by_cases y : i+1 < has.records.val.length
    · rw [List.getElem?_append_left y] at at_
      obtain ⟨flags',m,mem,reads'⟩ := known.each i e at_
      exact ⟨flags',m,more m mem,by rw [table_]; exact reads'.more _⟩
    · have : i+1 = has.records.val.length := by have := (List.getElem?_eq_some_iff.1 at_).1; simp at this; omega
      rw [this] at at_
      obtain rfl : d = e := by simpa using at_
      exact ⟨flags_,n,by rw [looks,ite_eq_left rfl]; rfl,reads⟩
  · dsimp only; rw [records_,table_]; exact h.more _ _
  · rw [looks] at h
    split at h
    · rename_i x; exact .inl x
    · rw [numbers_] at h; exact .inr h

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

omit plain in
theorem Stands.kept {has has' : own.Own N} {table table' : List Std.U8} (keeps : Keeps has has' table table') {default : Option Std.Usize} {before : List Std.U16}
    {node : Option N} {v : Std.U16} (here : Stands has.records.val table bytes default before node v) : Stands has'.records.val table' bytes default before node v := by
  cases node with
  | none => exact here
  | some n => exact keeps.numbers _ _ here

/-- Every node of a version script gets its number. -/
theorem nodes_numbered {T : Type} (it : core.iter.traits.iterator.Iterator T (Option N)) (iter : T) (ns : List (Option N)) (yields : it.Yields iter ns)
    {has : own.Own N} {table : alloc.vec.Vec Std.U8} (known : Known bytes has table.val) (some_ : has.records.val ≠ []) (default : Option Std.Usize) :
    Gives (own.Own.define_nodes inst it has table iter default) fun r => ∀ nodes, r.1 = .Ok nodes → Known bytes r.2.1 r.2.2.val ∧
      Keeps has r.2.1 table.val r.2.2.val ∧ nodes.val.length = ns.length ∧
      (∀ (i : Nat) n v, ns[i]? = some n → nodes.val[i]? = some v → Stands r.2.1.records.val r.2.2.val bytes default (nodes.val.take i) n v) ∧
      (∀ d, has.records.val.head? = some d → r.2.1.records.val.head? = some d) ∧
      (∀ (i : Nat) n v, ns[i]? = some (some n) → nodes.val[i]? = some v → has.records.val.length < v.val) ∧
      ∀ m, (look r.2.1.numbers m).isSome → some m ∈ ns ∨ (look has.numbers m).isSome := by
  unfold own.Own.define_nodes own.Own.define_nodes_loop
  refine Gives.loops (fun x => ∃ done rest, ns = done ++ rest ∧ it.Yields x.1 rest ∧ Known bytes x.2.1 x.2.2.1.val ∧ x.2.2.2.val.length = done.length ∧
    Keeps has x.2.1 table.val x.2.2.1.val ∧
    (∀ (i : Nat) n v, done[i]? = some n → x.2.2.2.val[i]? = some v →
      Stands x.2.1.records.val x.2.2.1.val bytes default (x.2.2.2.val.take i) n v) ∧
    has.records.val.length ≤ x.2.1.records.val.length ∧ (∀ d, has.records.val.head? = some d → x.2.1.records.val.head? = some d) ∧
    (∀ (i : Nat) n v, done[i]? = some (some n) → x.2.2.2.val[i]? = some v → has.records.val.length < v.val) ∧
    ∀ m, (look x.2.1.numbers m).isSome → some m ∈ done ∨ (look has.numbers m).isSome) ?_
    ⟨[],ns,rfl,yields,known,by simp,.same _ _,by simp,Nat.le_refl _,fun _ h => h,by simp,fun _ h => .inr h⟩
  rintro ⟨iter,has',table',nodes⟩ ⟨done,rest,rfl,yields,known',long,keeps,all,grows,first_,above,among⟩
  dsimp only at yields known' long keeps all grows first_ above among ⊢
  unfold own.Own.define_nodes_loop.body
  cases yields with
  | nil stop =>
    rw [stop]
    refine Gives.step fun x eq => ?_
    obtain rfl := (show _ = x by simpa using eq)
    refine Gives.ret fun nodes' eq => ?_
    obtain rfl : nodes = nodes' := by simpa using eq
    exact ⟨known',keeps,by simpa using long,fun i n v at_ => all i n v (by simpa using at_),first_,fun i n v at_ => above i n v (by simpa using at_),by simpa using among⟩
  | @cons _ iter' name_ rest step more =>
    rw [step]
    refine Gives.step fun x eq => ?_
    obtain rfl := (show _ = x by simpa using eq)
    have next : ∀ (has'' : own.Own N) (table'' : alloc.vec.Vec Std.U8) (v : Std.U16) (nodes' : alloc.vec.Vec Std.U16), Known bytes has'' table''.val → Keeps has' has'' table'.val table''.val →
        Stands has''.records.val table''.val bytes default nodes.val name_ v → nodes'.val = nodes.val ++ [v] →
        has'.records.val.length ≤ has''.records.val.length → (∀ d, has'.records.val.head? = some d → has''.records.val.head? = some d) →
        (∀ n, name_ = some n → has'.records.val.length < v.val) → (∀ m, (look has''.numbers m).isSome → some m = name_ ∨ (look has'.numbers m).isSome) → ∃ done' rest', done ++ name_ :: rest = done' ++ rest' ∧ it.Yields iter' rest' ∧ Known bytes has'' table''.val ∧ nodes'.val.length = done'.length ∧
          Keeps has has'' table.val table''.val ∧
          (∀ (i : Nat) n v, done'[i]? = some n → nodes'.val[i]? = some v → Stands has''.records.val table''.val bytes default (nodes'.val.take i) n v) ∧
          has.records.val.length ≤ has''.records.val.length ∧ (∀ d, has.records.val.head? = some d → has''.records.val.head? = some d) ∧
          (∀ (i : Nat) n v, done'[i]? = some (some n) → nodes'.val[i]? = some v → has.records.val.length < v.val) ∧
          ∀ m, (look has''.numbers m).isSome → some m ∈ done' ∨ (look has.numbers m).isSome := by
      intro has'' table'' v nodes' known'' keeps' stands nodes_ grows' first' above' among'
      refine ⟨done ++ [name_],rest,by simp,more,known'',by rw [nodes_]; simp [long],keeps.trans keeps',fun i n w at_n at_w => ?_,Nat.le_trans grows grows',
        fun d h => first' d (first_ d h),fun i n w at_n at_w => ?_,fun m h => ?_⟩
      rotate_left
      rotate_left
      · rcases among' m h with h | h
        · exact .inl (List.mem_append_right _ (List.mem_singleton.2 h))
        · exact (among m h).imp_left (List.mem_append_left _)
      rotate_left
      · rw [nodes_] at at_w
        by_cases y : i < done.length
        · rw [List.getElem?_append_left y] at at_n
          rw [List.getElem?_append_left (by omega)] at at_w
          exact above i n w at_n at_w
        · have : i = done.length := by have := (List.getElem?_eq_some_iff.1 at_n).1; simp at this; omega
          subst this
          obtain rfl : v = w := by rw [← long] at at_w; simpa using at_w
          exact Nat.lt_of_le_of_lt grows (above' n (by simpa using at_n))
      rw [nodes_] at at_w ⊢
      by_cases y : i < done.length
      · rw [List.getElem?_append_left y] at at_n
        rw [List.getElem?_append_left (by omega)] at at_w
        rw [List.take_append_of_le_length (by omega)]
        exact (all i n w at_n at_w).kept keeps'
      · have : i = done.length := by have := (List.getElem?_eq_some_iff.1 at_n).1; simp at this; omega
        subst this
        obtain rfl : name_ = n := by simpa using at_n
        obtain rfl : v = w := by rw [← long] at at_w; simpa using at_w
        rw [← long,List.take_left]
        exact stands
    cases name_ with
    | none =>
      refine Gives.step fun v ran => Gives.step fun nodes' pushes => Gives.ret ?_
      have stands := node_right _ _ _ ran
      rw [show (alloc.vec.Vec.deref nodes).val = nodes.val by unfold alloc.vec.Vec.deref; rw [Slice.from_val]] at stands
      exact next _ _ v nodes' known' (.same _ _) stands (pushed _ pushes) (Nat.le_refl _) (fun _ h => h) (fun _ h => by cases h) fun _ h => .inr h
    | some n =>
      refine Gives.step fun ⟨r,has'',table''⟩ ran => ?_
      refine passed (fun v good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
      obtain ⟨k,b,keeps',-,grows',first',above',among'⟩ := define plain known' (fun h => some_ (List.length_eq_zero_iff.1 (by rw [h] at grows; simpa using grows))) n _ ran v good
      exact Gives.step fun nodes' pushes => Gives.ret (next _ _ v nodes' k keeps' b (pushed _ pushes) (Nat.le_of_lt grows') first' (fun _ _ => above') fun m h => (among' m h).imp_left (congrArg some))

/-- The number for a symbol with a version: that of the record of this version, and hidden unless it is the default. -/
theorem bound_right {has : own.Own N} {table : List Std.U8} (known : Known bytes has table) (n : N) (default : Bool) :
    Gives (own.Own.bound inst has n default) fun o => o.isSome = (look has.numbers n).isSome ∧ ∀ r, o = some r → ∃ v, Belongs has.records.val table v (bytes n) ∧
      r = if default then v else v ||| 32768#u16 := by
  unfold own.Own.bound
  simp only [std.collections.hash.map.HashMap.get,MapLooks.found _ _ _ (plain.same n),bind_ok]
  cases at_ : look has.numbers n with
  | none =>
    simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]
    exact Gives.ret ⟨rfl,fun r h => by cases h⟩
  | some v =>
    simp only [core.option.Try.branch,bind_ok]
    cases default with
    | true => exact Gives.ret ⟨rfl,fun r h => ⟨v,known.named n v at_,by simpa using h.symm⟩⟩
    | false =>
      refine Gives.step fun x eq => Gives.ret ⟨rfl,fun r h => ⟨v,known.named n v at_,?_⟩⟩
      obtain rfl : v ||| bald_elf_types.VERSYM_HIDDEN = x := by simpa [lift] using eq
      simpa [bald_elf_types.VERSYM_HIDDEN] using h.symm

/-- What `.symver` gives a symbol: `foo@` has the version of the file, hidden, and any other name that of its record. -/
theorem explicit_right {has : own.Own N} {table : List Std.U8} (known : Known bytes has table) (n : N) (default : Bool) :
    Gives (own.Own.explicit inst has n default) fun o => if (bytes n).val = [] then o = if default then none else some 32769#u16
      else o.isSome = (look has.numbers n).isSome ∧ ∀ r, o = some r → ∃ v, Belongs has.records.val table v (bytes n) ∧ r = if default then v else v ||| 32768#u16 := by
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

omit [DecidableEq N] plain in
theorem just {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem defined_right (has : own.Own N) (n : N) : Gives (own.Own.is_defined inst has n) fun b => b = (look has.numbers n).isSome := by
  unfold own.Own.is_defined std.collections.hash.map.HashMap.contains_key
  simp only [MapLooks.found _ _ _ (plain.same n)]
  exact Gives.step fun found got => Gives.ret (by rw [just got])

/-- Parents: the record keeps its number and name, and each parent that the file defines is read by its name. -/
theorem described {T : Type} (it : core.iter.traits.iterator.Iterator T N) (iter : T) (parents : List N) (yields : it.Yields iter parents)
    {has : own.Own N} {table : List Std.U8} (known : Known bytes has table) (number : Std.U16) (positive : 1 ≤ number.val) :
    Gives (own.Own.describe inst it has number iter) fun r => Known bytes r table ∧ Keeps has r table table ∧ r.numbers = has.numbers ∧ ∃ d, has.records.val[number.val - 1]? = some d ∧
      ∃ offsets : alloc.vec.Vec DynStringOffset, r.records.val = has.records.val.set (number.val - 1) { d with parent_name_offsets := offsets } ∧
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
        obtain ⟨i,d,at_d,-,is,num,reads⟩ := known.named p v at_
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
  have moved : ∀ v text, Belongs has'.records.val table v text → Belongs (has'.records.val.set (number.val - 1) { d with parent_name_offsets := offsets }) table v text := by
    rintro v text ⟨i,e,at_e,pos,is,num,reads⟩
    by_cases y : i = number.val - 1
    · subst y
      rw [at_d] at at_e
      obtain rfl := Option.some.inj at_e
      exact ⟨_,_,List.getElem?_set_self lt,pos,is,num,reads⟩
    · exact ⟨i,e,by rw [List.getElem?_set_ne (Ne.symm y)]; exact at_e,pos,is,num,reads⟩
  refine ⟨⟨fun i e at_ => ?_,fun n v at_ => ?_,by rw [puts]; simpa using known.few,fun i e at_ => ?_⟩,⟨fun v x h => ?_,fun _ h => h,List.prefix_rfl⟩,rfl,d,at_d,offsets,puts _,read⟩
  · dsimp only at at_
    rw [puts] at at_
    by_cases y : i = number.val - 1
    · subst y
      rw [List.getElem?_set_self lt] at at_
      obtain rfl := Option.some.inj at_
      exact known.numbered _ d at_d
    · rw [List.getElem?_set_ne (Ne.symm y)] at at_
      exact known.numbered i e at_
  · dsimp only
    rw [puts]
    exact moved _ _ (known.named n v at_)
  · dsimp only at at_
    rw [puts] at at_
    by_cases y : i+1 = number.val - 1
    · rw [← y,List.getElem?_set_self (by rw [y]; exact lt)] at at_
      obtain rfl := Option.some.inj at_
      exact known.each i d (by rw [y]; exact at_d)
    · rw [List.getElem?_set_ne (Ne.symm y)] at at_
      exact known.each i e at_
  · dsimp only
    rw [puts]
    exact moved _ _ h
end
#print axioms define
#print axioms nodes_numbered
#print axioms bound_right
#print axioms explicit_right
#print axioms node_right
#print axioms described
end OwnVersions
