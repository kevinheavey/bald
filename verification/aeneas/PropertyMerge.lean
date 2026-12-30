import GnuProperties
import PropertyFold

/-! Bald sorts the properties of all inputs by their class. For the processor features, such as IBT, this keeps exactly the fold that `PropertyFold` is about, whatever other
properties the inputs have. -/
-- Some steps are only needed with overflow checks, or only without.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result std.collections.hash.map
open bald_gnu_properties
namespace PropertyMerge

abbrev Fold := bald_gnu_properties.bald_gnu_property_fold.Shared

def feature : Std.U32 := 0xc0000002#u32

/-- What a map has for a key. -/
def look {V : Type} (m : HashMap Std.U32 V) (k : Std.U32) : Option V := (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

theorem eq_kind (k x : Std.U32) : core.cmp.EqU32.partialEqInst.eq k x = ok (decide (k = x)) := by
  simp [core.cmp.EqU32,core.cmp.PartialEqU32]

theorem look_set {V : Type} (k q : Std.U32) (w : V) : ∀ (es : List (Std.U32 × V)) (n : Nat), es.findIdx? (fun e => decide (q = e.1)) = some n →
    ((es.set n (q,w)).find? fun e => decide (k = e.1)).map Prod.snd = if k = q then some w else (es.find? fun e => decide (k = e.1)).map Prod.snd := by
  intro es
  induction es with
  | nil => intro n h; simp at h
  | cons e es ih =>
    intro n found
    rw [List.findIdx?_cons] at found
    by_cases h : q = e.1
    · simp only [h,decide_true,ite_true,Option.some.injEq] at found
      subst found
      by_cases c : k = q
      · simp [c]
      · have c' : ¬k = e.1 := h ▸ c
        simp [c,c']
    · simp only [h,decide_false,Bool.false_eq_true,ite_false,Option.map_eq_some_iff] at found
      obtain ⟨m,hm,rfl⟩ := found
      simp only [List.set_cons_succ,List.find?_cons]
      by_cases c : k = e.1
      · have : ¬k = q := fun x => h (x ▸ c)
        simp [c,show ¬e.1 = q from fun x => h x.symm]
      · simp only [c,decide_false]
        exact ih m hm

/-- Bald changes the value that is there, or puts a new one. Every value of the map is then an old one, the new one or a changed one. -/
theorem changed {V F : Type} (inst : core.ops.function.FnOnce F V (Unit × V)) (f : F) (g : V → V) (m : HashMap Std.U32 V) (k : Std.U32) (p : V)
    (total : ∀ e ∈ m.entries, inst.call_once f e.2 = ok ((),g e.2)) : ∃ e back e1 back1 i back2,
    m.entry core.cmp.EqU32 k = ok (e,back) ∧ bald_gnu_properties.std.collections.hash.map.Entry.and_modify inst e f = ok (e1,back1) ∧ Entry.or_insert e1 p = ok (i,back2) ∧
      (∀ q, look (back (back1 (back2 i))) q = if q = k then some (((look m k).map g).getD p) else look m q) ∧
      ∀ e ∈ (back (back1 (back2 i))).entries, e ∈ m.entries ∨ e.2 = p ∨ ∃ o ∈ m.entries, e.2 = g o.2 := by
  obtain ⟨es⟩ := m
  dsimp only at total ⊢
  cases found : es.findIdx? (fun e => decide (k = e.1)) with
  | none =>
    have none_ : es.find? (fun e => decide (k = e.1)) = none := by simpa using found
    refine ⟨.Vacant ⟨es,k⟩,fun e => ⟨e.entries⟩,.Vacant ⟨es,k⟩,id,p,fun v => .Occupied ⟨(k,v) :: es,0⟩,?_,rfl,rfl,fun q => ?_,fun e mem => ?_⟩
    · simp [HashMap.entry,place.spec core.cmp.EqU32 k es (eq_kind k),found]
    · by_cases h : q = k <;> simp [look,Entry.entries,h,none_]
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inl rfl)
      · exact .inl mem
  | some n =>
    obtain ⟨lt,at_,before⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have at_ : k = es[n].1 := by simpa using at_
    have first : es.find? (fun e => decide (k = e.1)) = some es[n] :=
      List.find?_eq_some_iff_getElem.2 ⟨by simpa using at_,n,lt,rfl,fun j hj => by simpa using before j hj⟩
    have mem : es[n] ∈ es := List.getElem_mem lt
    refine ⟨.Occupied ⟨es,n⟩,fun e => ⟨e.entries⟩,.Occupied ⟨es.set n (es[n].1,g es[n].2),n⟩,id,g es[n].2,
      fun v => .Occupied ⟨(es.set n (es[n].1,g es[n].2)).set n (es[n].1,v),n⟩,?_,?_,?_,fun q => ?_,fun e he => ?_⟩
    · simp [HashMap.entry,place.spec core.cmp.EqU32 k es (eq_kind k),found]
    · unfold bald_gnu_properties.std.collections.hash.map.Entry.and_modify
      simp only [List.getElem?_eq_getElem lt,total _ mem,bind_ok,uncurry_apply_pair]
    · unfold Entry.or_insert
      simp only [List.getElem?_set_self lt]
    · simp only [look,id,Entry.entries,List.set_set,← at_]
      rw [look_set q k _ es n found,first]
      simp
    · simp only [id,Entry.entries,List.set_set] at he
      rcases List.mem_or_eq_of_mem_set he with h | rfl
      · exact .inl h
      · exact .inr (.inr ⟨_,mem,rfl⟩)

/-! ## One property -/

/-- The fold of the feature words so far, with another one. -/
def next (n : Fold) (file bits : Std.U32) : Fold :=
  if n.file = file then {n with bits := n.bits ||| bits} else ⟨n.earlier &&& n.bits,Std.Usize.wrapping_add n.files 1#usize,file,bits⟩

def fresh (file bits : Std.U32) : Fold := ⟨core.num.U32.MAX,1#usize,file,bits⟩

/-- No count of files is larger than that of the properties. -/
structure Small (m : Merged) (n : Nat) : Prop where
  shared : ∀ e ∈ m.and_props.entries, e.2.files.val ≤ n
  used : ∀ e ∈ m.or_and_props.entries, e.2.files.val ≤ n

theorem next_run (n : Fold) (file bits : Std.U32) (room : n.files.val+1 ≤ Std.Usize.max) :
    bald_gnu_properties.bald_gnu_property_fold.Shared.add n file bits = ok (next n file bits) ∧ (next n file bits).files.val ≤ n.files.val+1 := by
  obtain ⟨z,plus,wrap,is⟩ := Straight.plusSize n.files 1#usize (by simpa using room)
  unfold bald_gnu_properties.bald_gnu_property_fold.Shared.add next
  by_cases same : n.file = file
  · simp [same,lift]
  · simp [same,lift,plus,wrap,is]

/-- The three ways to keep a property. -/
theorem kept_shared (m : Merged) (n : Nat) (small : Small m n) (room : n+1 ≤ Std.Usize.max) (file kind value : Std.U32) : ∃ e back e1 back1 i back2,
    m.and_props.entry core.cmp.EqU32 kind = ok (e,back) ∧
    bald_gnu_properties.std.collections.hash.map.Entry.and_modify Merged.add.closure.Insts.CoreOpsFunctionFnOnceTupleMut3SharedTuple e (file,value) = ok (e1,back1) ∧
    Entry.or_insert e1 (fresh file value) = ok (i,back2) ∧ Small {m with and_props := back (back1 (back2 i))} (n+1) ∧
    ∀ q, look (back (back1 (back2 i))) q = if q = kind then some (((look m.and_props kind).map fun s => next s file value).getD (fresh file value)) else look m.and_props q := by
  obtain ⟨e,back,e1,back1,i,back2,r1,r2,r3,all,mem⟩ := changed Merged.add.closure.Insts.CoreOpsFunctionFnOnceTupleMut3SharedTuple (file,value) (fun s => next s file value)
    m.and_props kind (fresh file value) (fun e he => by
      have := (next_run e.2 file value (by have := small.shared e he; omega)).1
      simp only [Merged.add.closure.Insts.CoreOpsFunctionFnOnceTupleMut3SharedTuple,core.ops.function.FnOnce.restoreUnit,
        Merged.add.closure.Insts.CoreOpsFunctionFnOnceTupleMut3SharedTuple.call_once,uncurry_apply_pair,this,bind_ok])
  refine ⟨e,back,e1,back1,i,back2,r1,r2,r3,⟨fun x hx => ?_,fun x hx => Nat.le_succ_of_le (small.used x hx)⟩,all⟩
  rcases mem x hx with old | is | ⟨o,ho,is⟩
  · exact Nat.le_succ_of_le (small.shared x old)
  · rw [is]; exact Nat.le_add_left 1 n
  · rw [is]
    have := small.shared o ho
    have := (next_run o.2 file value (by omega)).2
    omega

def more (o : OrAndFold) (file bits : Std.U32) : OrAndFold :=
  if o.last = file then {o with value := o.value ||| bits} else ⟨o.value ||| bits,Std.Usize.wrapping_add o.files 1#usize,file⟩

theorem kept_used (m : Merged) (n : Nat) (small : Small m n) (room : n+1 ≤ Std.Usize.max) (file kind value : Std.U32) : ∃ e back e1 back1 i back2,
    m.or_and_props.entry core.cmp.EqU32 kind = ok (e,back) ∧
    bald_gnu_properties.std.collections.hash.map.Entry.and_modify Merged.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut3OrAndFoldTuple e (value,file) = ok (e1,back1) ∧
    Entry.or_insert e1 (⟨value,1#usize,file⟩ : OrAndFold) = ok (i,back2) ∧ Small {m with or_and_props := back (back1 (back2 i))} (n+1) := by
  have step : ∀ e ∈ m.or_and_props.entries, core.ops.function.FnOnce.call_once Merged.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut3OrAndFoldTuple (value,file) e.2 = ok ((),more e.2 file value) ∧
      (more e.2 file value).files.val ≤ n+1 := fun e he => by
    have bound := small.used e he
    obtain ⟨z,plus,wrap,is⟩ := Straight.plusSize e.2.files 1#usize (by change e.2.files.val+1 ≤ _; omega)
    have is : z.val = e.2.files.val+1 := is
    simp only [Merged.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut3OrAndFoldTuple,core.ops.function.FnOnce.restoreUnit,
      Merged.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut3OrAndFoldTuple.call_once,uncurry_apply_pair,more]
    by_cases same : e.2.last = file
    · simp [same,lift]; omega
    · simp [same,lift,plus,wrap,is]; omega
  obtain ⟨e,back,e1,back1,i,back2,r1,r2,r3,_,mem⟩ := changed Merged.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut3OrAndFoldTuple (value,file) (fun s => more s file value)
    m.or_and_props kind ⟨value,1#usize,file⟩ (fun e he => (step e he).1)
  refine ⟨e,back,e1,back1,i,back2,r1,r2,r3,⟨fun x hx => Nat.le_succ_of_le (small.shared x hx),fun x hx => ?_⟩⟩
  rcases mem x hx with old | is | ⟨o,ho,is⟩
  · exact Nat.le_succ_of_le (small.used x old)
  · rw [is]; exact Nat.le_add_left 1 n
  · rw [is]; exact (step o ho).2

theorem kept_any (m : Merged) (kind : Std.U32) : ∃ e back i back2,
    m.or_props.entry core.cmp.EqU32 kind = ok (e,back) ∧ Entry.or_insert e 0#u32 = ok (i,back2) := by
  obtain ⟨e,put,r1,r2,_⟩ := HashMap.entry_or_insert.spec core.cmp.EqU32 m.or_props kind 0#u32 (eq_kind kind)
  exact ⟨e,_,_,put,r1,r2⟩

theorem within (lo hi k : Std.U32) : ∃ r, core.ops.range.RangeInclusive.new lo hi = ok r ∧
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 r k = ok (decide (lo ≤ k) && decide (k ≤ hi)) := by
  refine ⟨_,rfl,?_⟩
  by_cases h : lo ≤ k <;> simp [core.ops.range.RangeInclusive.contains,core.cmp.PartialOrdU32,core.cmp.impls.PartialOrdU32.le,h] <;> scalar_tac

/-- A processor feature is a property that all inputs must have. -/
theorem class_and (k : Std.U32) : ∃ b, bald_layout_bin_attrs.is_and_property k = ok b ∧ (k = feature → b = true) := by
  obtain ⟨r,r1,c1⟩ := within bald_elf_types.GNU_PROPERTY_UINT32_AND_LO bald_elf_types.GNU_PROPERTY_UINT32_AND_HI k
  obtain ⟨s,r2,c2⟩ := within bald_elf_types.GNU_PROPERTY_X86_FEATURE_1_AND bald_elf_types.GNU_PROPERTY_X86_AND_HI k
  unfold bald_layout_bin_attrs.is_and_property
  simp only [r1,c1,r2,c2,bind_ok]
  refine ⟨_,(apply_ite ok _ _ _).symm,?_⟩
  rintro rfl
  simp only [bald_elf_types.GNU_PROPERTY_X86_FEATURE_1_AND,bald_elf_types.GNU_PROPERTY_X86_AND_HI,feature]
  split <;> decide

theorem class_used (k : Std.U32) : ∃ b, bald_layout_bin_attrs.is_or_and_property k = ok b := by
  obtain ⟨r,r1,c1⟩ := within bald_elf_types.GNU_PROPERTY_X86_OR_AND_LO bald_elf_types.GNU_PROPERTY_X86_OR_AND_HI k
  unfold bald_layout_bin_attrs.is_or_and_property
  simp only [r1,c1,bind_ok]
  exact ⟨_,(apply_ite ok _ _ _).symm⟩

theorem class_any (k : Std.U32) : ∃ b, bald_layout_bin_attrs.is_or_property k = ok b := by
  obtain ⟨r,r1,c1⟩ := within bald_elf_types.GNU_PROPERTY_UINT32_OR_LO bald_elf_types.GNU_PROPERTY_UINT32_OR_HI k
  obtain ⟨s,r2,c2⟩ := within bald_elf_types.GNU_PROPERTY_X86_OR_LO bald_elf_types.GNU_PROPERTY_X86_OR_HI k
  obtain ⟨z,plus,wrap,_⟩ := Straight.plus32 bald_elf_types.GNU_PROPERTY_X86_AND_LO 1#u32 (by simp [bald_elf_types.GNU_PROPERTY_X86_AND_LO]; scalar_tac)
  have last : ∃ b, core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      {start := z, «end» := bald_elf_types.GNU_PROPERTY_X86_FEATURE_1_AND} k = ok b := by
    by_cases h : z ≤ k
    · exact ⟨decide (k < bald_elf_types.GNU_PROPERTY_X86_FEATURE_1_AND),by
        simp [core.ops.range.Range.contains,core.cmp.PartialOrdU32,core.cmp.impls.PartialOrdU32.le,core.cmp.impls.PartialOrdU32.lt,h]; scalar_tac⟩
    · exact ⟨false,by
        simp [core.ops.range.Range.contains,core.cmp.PartialOrdU32,core.cmp.impls.PartialOrdU32.le,h]
        exact fun le => absurd le h⟩
  obtain ⟨b,c3⟩ := last
  unfold bald_layout_bin_attrs.is_or_property
  simp only [r1,c1,r2,c2,bind_ok,plus,wrap,lift,c3]
  split
  · exact ⟨_,rfl⟩
  split <;> exact ⟨_,rfl⟩

/-- **One more property.** Only a feature word changes the fold for the features. -/
theorem added (m : Merged) (n : Nat) (small : Small m n) (room : n+1 ≤ Std.Usize.max) (file kind value : Std.U32) : ∃ c m',
    Merged.add m file kind value (true,false,false) = ok (c,m') ∧ Small m' (n+1) ∧
      look m'.and_props feature = if kind = feature then some (((look m.and_props feature).map fun s => next s file value).getD (fresh file value)) else look m.and_props feature := by
  obtain ⟨b,c1,is⟩ := class_and kind
  obtain ⟨u,c2⟩ := class_used kind
  obtain ⟨a,c3⟩ := class_any kind
  have new : bald_gnu_properties.bald_gnu_property_fold.Shared.new file value = ok (fresh file value) := rfl
  have grow : Small m (n+1) := ⟨fun e he => Nat.le_succ_of_le (small.shared e he),fun e he => Nat.le_succ_of_le (small.used e he)⟩
  cases b with
  | true =>
    obtain ⟨e,back,e1,back1,i,back2,r1,r2,r3,s,all⟩ := kept_shared m n small room file kind value
    refine ⟨.And kind value,_,?_,s,?_⟩
    · unfold Merged.add
      simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true,c1,bind_ok,r1,r2,new,r3,ite_self]
    · rw [all]
      by_cases k : kind = feature
      · subst k; simp
      · rw [ite_eq_right (Ne.symm k),ite_eq_right k]
  | false =>
    have other : kind ≠ feature := fun e => by have := is e; cases this
    cases u with
    | true =>
      obtain ⟨e,back,e1,back1,i,back2,r1,r2,r3,s⟩ := kept_used m n small room file kind value
      refine ⟨.Other,_,?_,s,by rw [ite_eq_right other]⟩
      unfold Merged.add
      simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true,c1,c2,bind_ok,r1,r2,r3,ite_self]
    | false =>
      cases a with
      | true =>
        obtain ⟨e,back,i,back2,r1,r2⟩ := kept_any m kind
        refine ⟨.Other,{m with or_props := back (back2 (i ||| value))},?_,⟨grow.shared,grow.used⟩,by rw [ite_eq_right other]⟩
        unfold Merged.add
        simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true,c1,c2,c3,bind_ok,r1,r2,lift,ite_self]
      | false =>
        refine ⟨.Other,m,?_,grow,by rw [ite_eq_right other]⟩
        unfold Merged.add
        simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true,c1,c2,c3,bind_ok,ite_self]

/-! ## All properties -/

/-- A property with a word: the number of its input, its type and its value. -/
abbrev Row := Std.U32 × Std.U32 × Std.U32

/-- Bald takes them in the order of the inputs. -/
def adds : List Row → Merged → Result Merged
  | [], m => ok m
  | x :: xs, m => do
    let (_,m) ← Merged.add m x.1 x.2.1 x.2.2 (true,false,false)
    adds xs m

/-- The feature words among them, as `PropertyFold` has them. -/
def features (rows : List Row) : List PropertyFold.Note := rows.filterMap fun r => if r.2.1 = feature then some (r.1,r.2.2) else none

/-- The same fold in the translation of `bald-gnu-property-fold` alone. -/
def alone (s : Fold) : _root_.bald_gnu_property_fold.Shared := ⟨s.earlier,s.files,s.file,s.bits⟩

theorem alone_next (s : Fold) (file bits : Std.U32) (room : s.files.val+1 ≤ Std.Usize.max) :
    _root_.bald_gnu_property_fold.Shared.add (alone s) file bits = ok (alone (next s file bits)) := by
  obtain ⟨z,plus,wrap,_⟩ := Straight.plusSize s.files 1#usize (by simpa using room)
  unfold _root_.bald_gnu_property_fold.Shared.add next alone
  by_cases same : s.file = file
  · simp [same,lift]
  · simp [same,lift,plus,wrap]

theorem look_small {m : Merged} {n : Nat} (small : Small m n) {k : Std.U32} {s : Fold} (h : look m.and_props k = some s) : s.files.val ≤ n := by
  unfold look at h
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp h
  exact small.shared e (List.mem_of_find?_eq_some found)

/-- What the fold has after these rows. -/
def After (before : Option Fold) (ys : List PropertyFold.Note) (after : Option Fold) : Prop := match before, ys with
  | some s, ys => ∃ t, PropertyFold.add ys (alone s) = ok (alone t) ∧ after = some t
  | none, [] => after = none
  | none, y::ys => ∃ t, PropertyFold.add ys (alone (fresh y.1 y.2)) = ok (alone t) ∧ after = some t

theorem adds_run : ∀ (rows : List Row) (m : Merged) (n : Nat), Small m n → n+rows.length ≤ Std.Usize.max →
    ∃ m', adds rows m = ok m' ∧ After (look m.and_props feature) (features rows) (look m'.and_props feature) := by
  intro rows
  induction rows with
  | nil =>
    intro m n _ _
    refine ⟨m,rfl,?_⟩
    cases h : look m.and_props feature with
    | none => rfl
    | some s => exact ⟨s,rfl,rfl⟩
  | cons r rows ih =>
    intro m n small room
    rw [List.length_cons] at room
    obtain ⟨c,m1,run,small1,is⟩ := added m n small (by omega) r.1 r.2.1 r.2.2
    obtain ⟨m2,rest,after⟩ := ih m1 (n+1) small1 (by omega)
    refine ⟨m2,by simp only [adds,run,bind_ok,uncurry_apply_pair,rest],?_⟩
    by_cases kind : r.2.1 = feature
    · have cut : features (r :: rows) = (r.1,r.2.2) :: features rows := by simp [features,kind]
      rw [ite_eq_left kind] at is
      rw [is] at after
      obtain ⟨t,go,last⟩ := after
      rw [cut]
      cases h : look m.and_props feature with
      | none => rw [h] at go; exact ⟨t,go,last⟩
      | some s =>
        rw [h] at go
        have bound := look_small small h
        exact ⟨t,by simp only [PropertyFold.add,alone_next s r.1 r.2.2 (by omega),bind_ok]; exact go,last⟩
    · have cut : features (r :: rows) = features rows := by simp [features,kind]
      rw [ite_eq_right kind] at is
      rw [cut,← is]
      exact after

/-- **The program promises a feature exactly if every input with code does**, whatever other properties the inputs have. `rows` are the words that Bald reads from the
inputs (`PropertyRead`), in the order of these, and `files` those with code. The bits that the command forces come on top. -/
theorem merges (rows : List Row) (few : rows.length ≤ Std.Usize.max) (order : (features rows).Pairwise fun a b => a.1.val ≤ b.1.val)
    (files : List Std.U32) (once : files.Nodup) (known : ∀ y ∈ features rows, y.1 ∈ files) (n : Std.Usize) (count : n.val = files.length) :
    ∃ m, adds rows ⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩ = ok m ∧ match look m.and_props feature with
      | none => features rows = []
      | some s => ∃ v, bald_gnu_properties.bald_gnu_property_fold.Shared.finish s n = ok v ∧
          ∀ bit, v.val.testBit bit = true ↔ ∀ f ∈ files, PropertyFold.Has (features rows) f bit := by
  obtain ⟨m,run,after⟩ := adds_run rows ⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩ 0 ⟨by simp,by simp⟩ (by omega)
  refine ⟨m,run,?_⟩
  have empty : look (V := Fold) ⟨[]⟩ feature = none := rfl
  dsimp only at after
  rw [empty] at after
  cases notes : features rows with
  | nil => rw [notes] at after; rw [show look m.and_props feature = none from after]
  | cons y ys =>
    rw [notes] at after order known
    obtain ⟨t,go,is⟩ := after
    rw [is]
    obtain ⟨v,all,bits⟩ := PropertyFold.shared y ys order files once known n count
    refine ⟨v,?_,bits⟩
    have start : _root_.bald_gnu_property_fold.Shared.new y.1 y.2 = ok (alone (fresh y.1 y.2)) := rfl
    simp only [PropertyFold.merged,start,bind_ok,go] at all
    exact all

#print axioms merges
end PropertyMerge
