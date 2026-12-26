import ShardWalk
import FirstWrites

/-! The table of a real link keeps the laws that `ShardWalk` assumes. The numbers of the symbols come from the lists of the
first pass, and each global is written at the first symbol of its name. `Region` hands each call to the functions
below. It borrows its globals mutably, so its trait does not translate, and `table` says here what it does. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open PartialLoop (bound)
open bald_resolve_types (Global)
open bald_resolve_occ (Occ)
open bald_resolve_shard_state (InitializedGlobals ShardGlobalId)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

private theorem table_same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem at_index {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    rw [table_same (h.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · simp [Slice.index_usize,inside] at h

private theorem at_slot {α : Type} {n : Std.Usize} {s : Std.Array α n} {i : Std.Usize} {x : α} (h : Std.Array.index_usize s i = ok x) :
    i.val < s.val.length ∧ s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · refine ⟨inside,?_⟩
    obtain ⟨y,run,is⟩ := Straight.result (Std.Array.index_usize_spec s i inside)
    rw [table_same (h.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · have : s.val[i.val]? = none := List.getElem?_eq_none (by omega)
    simp [Std.Array.index_usize,this] at h

private theorem summed {t} {x y z : UScalar t} : (x + y = ok z → z.bv = x.bv + y.bv) ∧ (lift (UScalar.wrapping_add x y) = ok z → z.bv = x.bv + y.bv) := by
  constructor
  · intro run
    have := UScalar.add_equiv x y
    rw [run] at this; exact this.2.2
  · intro run; rw [← table_same run]; simp

private theorem taken {t} {x y z : UScalar t} : (x - y = ok z → z.bv = x.bv - y.bv) ∧ (lift (UScalar.wrapping_sub x y) = ok z → z.bv = x.bv - y.bv) := by
  constructor
  · intro run
    have := UScalar.sub_equiv x y
    rw [run] at this; exact this.2.2
  · intro run; rw [← table_same run]; simp

/-! ### The number of a symbol -/

/-- --wrap gave the name another spelling. -/
def renamed : bald_resolve_occ.OccName → Bool
  | .Wrapped _ => true
  | .Original _ _ => false

/-- What `number` says of the symbol at a place, and the global number that it stores in the symbol's slot. A name of the
archive table has the number that its key has among the marked keys. All other names were numbered before. -/
structure Numbered (names : region.Names (σ := σ)) (here : region.Here) (base : Std.U32) (at_ : Nat) (o : Occurrence)
    (occ : Occ) (slot : Std.U32 × (Std.U32 → Std.U32)) (said : bald_resolve_occ.OccName) : Prop where
  row : here.occurrences.val[at_]? = some occ
  symbol : o.symbol = UScalar.cast .Usize occ.sym
  place : here.slots.val[(o.symbol.bv - here.first.bv).toNat]? = some slot
  stored : (slot.2 slot.1).bv = base.bv + (show Std.U32 from o.id).bv
  number : (∃ i key, bald_resolve_occ.KEYED = ok i ∧ key = UScalar.cast .Usize (slot.1 &&& ~~~i) ∧ Occ.keyed occ = ok true ∧
      bald_resolve_names.global_of_known_key names.word_bases names.word_bits key = ok (slot.2 slot.1)) ∨
    Occ.keyed occ = ok false ∧ Occ.local occ = ok o.id
  called : Occ.name occ = ok said ∧ o.wrapped = renamed said

theorem number_exact {names : region.Names (σ := σ)} {here : region.Here} {base : Std.U32} {at_ : Std.Usize} {o : Occurrence}
    (run : names.number here base at_ = ok o) : ∃ occ slot said, Numbered names here base at_.val o occ slot said := by
  unfold region.Names.number at run
  obtain ⟨occ,row,run⟩ := bound run
  obtain ⟨symbol,wide,run⟩ := bound run
  obtain rfl := table_same wide
  obtain ⟨i,sub,run⟩ := bound run
  have sub : i.bv = UScalar.bv (ty := .Usize) (UScalar.cast .Usize occ.sym) - UScalar.bv (ty := .Usize) here.first := by first | exact taken.1 sub | exact taken.2 sub
  obtain ⟨slot,here_,run⟩ := bound run
  obtain ⟨b,keyed,run⟩ := bound run
  obtain ⟨id,number,run⟩ := bound run
  obtain ⟨id',same_,run⟩ := bound run
  obtain rfl : id = id' := table_same same_
  obtain ⟨global,rebase,run⟩ := bound run
  obtain ⟨raw,get,run⟩ := bound run
  obtain ⟨u,store,run⟩ := bound run
  obtain ⟨said,named,run⟩ := bound run
  have total : UScalar.bv (ty := .U32) raw = UScalar.bv (ty := .U32) base + UScalar.bv (ty := .U32) id := by
    obtain rfl : global = raw := table_same get
    obtain ⟨z,add,made⟩ := bound rebase
    obtain rfl : z = global := table_same made
    first | exact summed.1 add | exact summed.2 add
  have stored : slot.2 slot.1 = raw := by
    by_contra no
    simp [core.sync.atomic.AtomicU32Align4U32.store,no] at store
  have out : o = ⟨UScalar.cast .Usize occ.sym,id,renamed said⟩ := by
    cases said <;> exact (table_same run).symm
  subst out
  refine ⟨occ,slot,said,at_index row,rfl,?_,by rw [stored]; exact total,?_,named,rfl⟩
  · have := at_index here_
    change here.slots.val[(UScalar.bv (ty := .Usize) (UScalar.cast .Usize occ.sym) - UScalar.bv (ty := .Usize) here.first).toNat]? = _
    rw [← sub]; exact this
  · cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at number
      exact .inr ⟨keyed,number⟩
    | true =>
      simp only [ite_true] at number
      have read : region.keyed_local slot.1 base names.word_bases names.word_bits = ok id := by
        rw [← number]; simp only [core.sync.atomic.AtomicU32Align4U32.load,bind_ok,bind_tc_ok]
      unfold region.keyed_local at read
      obtain ⟨top,mask,read⟩ := bound read
      obtain ⟨flip,no,read⟩ := bound read
      obtain rfl := table_same no
      obtain ⟨low,masked,read⟩ := bound read
      obtain rfl := table_same masked
      obtain ⟨key,wide_,read⟩ := bound read
      obtain rfl := table_same wide_
      obtain ⟨g,known,read⟩ := bound read
      have less : UScalar.bv (ty := .U32) id = UScalar.bv (ty := .U32) g - UScalar.bv (ty := .U32) base := by first | exact taken.1 read | exact taken.2 read
      have : raw = g := by
        apply (UScalar.eq_equiv_bv_eq (ty := .U32) _ _).mpr
        rw [total,less]; rw [BitVec.add_comm]; exact BitVec.sub_add_cancel _ _
      exact .inl ⟨top,_,mask,rfl,keyed,by rw [stored,this]; exact known⟩

/-! ### Its name -/

/-- What `name` gives: an empty name, the bytes of the string table from `st_name` on, or the spelling that --wrap gave it. -/
def Spells (names : region.Names (σ := σ)) (file : Nat) (occ : Occ) (text : List Std.U8) : bald_resolve_occ.OccName → Prop
  | .Original len _ => len.val = 0 ∧ text = [] ∨ ∃ obj sym, names.files.val[file]? = some obj ∧ obj.symbols.val[occ.sym.val]? = some sym ∧
      text = (obj.strtab.val.drop sym.st_name.val).take len.val ∧ text.length = len.val
  | .Wrapped index => ∃ row other, names.wrapped.val[file]? = some row ∧ row.val[index.val]? = some other ∧ text = other.name.val

theorem name_exact {names : region.Names (σ := σ)} {here : region.Here} {file at_ : Std.Usize} {text : Slice Std.U8}
    (run : names.name file here at_ = ok text) :
    ∃ occ said, here.occurrences.val[at_.val]? = some occ ∧ Occ.name occ = ok said ∧ Spells names file.val occ text.val said := by
  unfold region.Names.name at run
  obtain ⟨occ,row,run⟩ := bound run
  obtain ⟨said,named,run⟩ := bound run
  refine ⟨occ,said,at_index row,named,?_⟩
  cases said with
  | Original len c =>
    simp only at run
    split at run
    · next zero => exact .inl ⟨zero,by rw [← table_same run]; simp [Std.Array.empty]⟩
    · right
      obtain ⟨obj,file_,run⟩ := bound run
      obtain ⟨i,wide,run⟩ := bound run
      obtain rfl := table_same wide
      obtain ⟨sym,sym_,run⟩ := bound run
      obtain ⟨start_,wide,run⟩ := bound run
      obtain rfl := table_same wide
      obtain ⟨stop,add,run⟩ := bound run
      have sum : UScalar.bv (ty := .Usize) stop = UScalar.bv (ty := .Usize) (UScalar.cast .Usize sym.st_name) + UScalar.bv (ty := .Usize) len := by
        first | exact summed.1 add | exact summed.2 add
      have wide : (UScalar.cast .Usize sym.st_name).val = sym.st_name.val := by simp
      change core.slice.index.SliceIndexRangeUsizeSlice.index ⟨UScalar.cast .Usize sym.st_name,stop⟩ obj.strtab = _ at run
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index at run
      split at run
      · next inside =>
        have sum : stop.val = ((UScalar.cast .Usize sym.st_name).val + len.val) % 2 ^ System.Platform.numBits := by
          have := congrArg BitVec.toNat sum
          rw [BitVec.toNat_add] at this; exact this
        obtain ⟨low,high⟩ := inside
        have low : sym.st_name.val ≤ stop.val := by have : (UScalar.cast .Usize sym.st_name).val ≤ stop.val := low; omega
        have high : stop.val ≤ obj.strtab.val.length := high
        have small : len.val < 2 ^ System.Platform.numBits := by have := len.hBounds; simpa using this
        have small' : sym.st_name.val < 2 ^ System.Platform.numBits := by
          have := (UScalar.cast .Usize sym.st_name).hBounds; rw [wide] at this; simpa using this
        have exact_ : stop.val = sym.st_name.val + len.val := by
          rw [wide] at sum
          by_cases over : sym.st_name.val + len.val < 2 ^ System.Platform.numBits
          · rw [sum,Nat.mod_eq_of_lt over]
          · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at sum; omega
        have text_ : text.val = (obj.strtab.val.drop sym.st_name.val).take len.val := by
          rw [← table_same run]
          simp [List.slice,exact_]
        have sym_ := at_index sym_
        rw [show (UScalar.cast .Usize occ.sym).val = occ.sym.val by simp] at sym_
        refine ⟨obj,sym,at_index file_,sym_,text_,?_⟩
        rw [text_,List.length_take,List.length_drop]; omega
      · simp at run
  | Wrapped index =>
    simp only at run
    obtain ⟨row_,file_,run⟩ := bound run
    obtain ⟨other,at_other,run⟩ := bound run
    have named : other.name = text := by cases h : decide (other.sym = occ.sym) <;> simp_all [massert]
    refine ⟨row_,other,at_index file_,?_,by rw [named]⟩
    rw [alloc.vec.Vec.index_slice_index] at at_other
    by_cases inside : index.val < row_.val.length
    · obtain ⟨y,ran,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec row_ index inside)
      rw [table_same (at_other.symm.trans ran),is]; exact List.getElem?_eq_getElem inside
    · have : row_.val[index.val]? = none := List.getElem?_eq_none (by omega)
      simp [alloc.vec.Vec.index_usize,this] at at_other

/-- **Which files have sections that the linker leaves out.** The walk asks only if the link leaves any out, and then the features of
the file with this number, for the linker in use. -/
theorem excludes_exact {names : region.Names (σ := σ)} {exclude lld b : Bool} {file : Std.Usize} (run : names.excludes exclude file lld = ok b) :
    exclude = false ∧ b = false ∨ exclude = true ∧ ∃ f, names.files.val[file.val]? = some f ∧
      bald_section_class.features.SectionFeatures.has_excluded f.section_features lld = ok b := by
  unfold region.Names.excludes at run
  cases exclude with
  | false => exact .inl ⟨rfl,(table_same (by simpa using run)).symm⟩
  | true =>
    simp only [ite_true] at run
    obtain ⟨f,at_,run⟩ := bound run
    exact .inr ⟨rfl,f,at_index at_,run⟩

/-! ### The laws -/

open Classical in
/-- The value with a property that one value has at most. -/
noncomputable def pick {α : Type} (has : α → Prop) (other : α) : α := if h : ∃ x, has x then h.choose else other

private theorem pick_exact {α : Type} {has : α → Prop} {other x : α} (h : has x) (one : ∀ y, has y → y = x) : pick has other = x := by
  have any : ∃ x, has x := ⟨x,h⟩
  rw [pick,dite_eq_left any]; exact one _ any.choose_spec

/-- The state of a walk: the file that it is in, the globals and which of them were written. -/
structure Walk (σ : Type) [Foreign σ] where
  here : region.Here
  cells : FirstWrites.Cells (Global (σ := σ))
  ready : InitializedGlobals

/-- `Region::global` makes a new global with this closure. -/
def makes (names : region.Names (σ := σ)) : core.ops.function.FnOnce (Std.Usize × region.Here × Std.Usize) Unit (Global (σ := σ)) :=
  ⟨fun (file,here,at_) _ => do
    let text ← names.name file here at_
    Global.undefined text⟩

/-- The table of shard `shard`, whose first name has the number `base`. -/
def table (names : region.Names (σ := σ)) (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool) : Table (σ := σ) (Walk σ) where
  enter t file := do
    let (span,here) ← names.enter file shard t.here
    ok (span,⟨here,t.cells,t.ready⟩)
  excludes _ file := names.excludes exclude file lld
  number t _ at_ := do
    let o ← names.number t.here base at_
    ok (o,t)
  global t file at_ id := do
    let (g,back,ready) ← bald_resolve_shard_state.first_uses.get (makes names) t.cells t.ready id (file,t.here,at_)
    ok (g,fun g => { t with cells := back g, ready })

/-- The symbols of a file. -/
def hereOf (names : region.Names (σ := σ)) (f : Nat) : Option region.Here := do
  let row ← names.per_file.val[f]?
  let slots ← names.slots.val[f]?
  some ⟨row.1,slots.1,slots.2⟩

/-- What the walk reads: the part of each file's list that belongs to the shard, and its symbols with their numbers. -/
noncomputable def contents (names : region.Names (σ := σ)) (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool) : Contents where
  span f := match names.per_file.val[f]? with
    | some (_,offsets) => ((offsets.val.getD shard.val 0#u32).val,(offsets.val.getD (shard.val + 1) 0#u32).val)
    | none => (0,0)
  at_ f a := pick (fun o => ∃ here i, hereOf names f = some here ∧ i.val = a ∧ names.number here base i = ok o) ⟨0#usize,(0#u32 : Std.U32),false⟩
  leaves f := pick (fun b => ∃ i, i.val = f ∧ names.excludes exclude i lld = ok b) false

theorem table_lawful (names : region.Names (σ := σ)) (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool) :
    Lawful (table names shard base lld exclude) (contents names shard base lld exclude)
      (fun t n => (t.cells.val[n]?).join)
      (fun t cur _ => FirstWrites.Fits t.cells t.ready ∧ ∀ f, cur = some f → hereOf names f = some t.here) where
  enter t cur done f r t' inv run := by
    obtain ⟨⟨span,here⟩,entered,run⟩ := bound run
    have run := table_same run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    unfold region.Names.enter at entered
    obtain ⟨⟨row,offsets⟩,listed,entered⟩ := bound entered
    obtain ⟨⟨slots,first⟩,shared,entered⟩ := bound entered
    obtain ⟨lo,low,entered⟩ := bound entered
    obtain ⟨lo',cast,entered⟩ := bound entered
    obtain rfl := table_same cast
    obtain ⟨next,add,entered⟩ := bound entered
    obtain ⟨hi,high,entered⟩ := bound entered
    obtain ⟨hi',cast,entered⟩ := bound entered
    obtain rfl := table_same cast
    have entered := table_same entered
    simp only [Prod.mk.injEq] at entered
    obtain ⟨rfl,rfl⟩ := entered
    refine ⟨?_,rfl,inv.1,fun f' h => ?_⟩
    · have ⟨inside,first_⟩ := at_slot low
      obtain ⟨z,plain,wrapped,zv⟩ := Straight.plusSize shard 1#usize (by
        have : offsets.val.length = 17 := by simp
        rw [this] at inside; scalar_tac)
      simp only [plain,wrapped,lift] at add
      obtain rfl := table_same add
      have ⟨_,last_⟩ := at_slot high
      rw [zv] at last_
      have last_ : offsets.val[shard.val + 1]? = some hi := last_
      simp only [contents,at_index listed,List.getD_eq_getElem?_getD,first_,last_,Option.getD_some]
      simp
    · obtain rfl : f.val = f' := by simpa using h
      simp only [hereOf,at_index listed,at_index shared]; rfl
  excludes t done f b inv run := by
    refine (pick_exact ⟨f,rfl,run⟩ ?_).symm
    rintro y ⟨i,same_,ran⟩
    obtain rfl : i = f := UScalar.eq_of_val_eq same_
    exact table_same (ran.symm.trans run)
  number t done f a o t' inv new run := by
    obtain ⟨o',ran,run⟩ := bound run
    have run := table_same run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨?_,?_,rfl,inv⟩
    · refine (pick_exact ⟨_,a,inv.2 _ rfl,rfl,ran⟩ ?_).symm
      rintro y ⟨here,i,at_,same_,ran'⟩
      obtain rfl : i = a := UScalar.eq_of_val_eq same_
      obtain rfl : here = t.here := by have := at_.symm.trans (inv.2 _ rfl); simpa using this
      exact table_same (ran'.symm.trans ran)
    · obtain ⟨occ,_,_,is⟩ := number_exact ran
      rw [is.symbol]; simp
      have := occ.sym.hBounds; simpa using this
  global t done f a g back inv _ run := by
    obtain ⟨⟨g',put,ready⟩,ran,run⟩ := bound run
    have run := table_same run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨was,put_is⟩ := FirstWrites.get_exact (makes names) inv.1 ran
    refine ⟨?_,fun g' _ _ => ⟨⟨(put_is g').1,inv.2⟩,?_⟩⟩
    · rcases was with there | ⟨fresh,made⟩
      · exact .inl (by change (t.cells.val[FirstWrites.place (contents names shard base lld exclude |>.at_ f.val a.val).id]?).join = _; rw [there]; rfl)
      · refine .inr ⟨by change (t.cells.val[FirstWrites.place (contents names shard base lld exclude |>.at_ f.val a.val).id]?).join = _; rw [fresh]; rfl,?_⟩
        obtain ⟨text,_,made⟩ := bound made
        unfold bald_resolve_types.Global.undefined at made
        obtain ⟨short,_,made⟩ := bound made
        rw [← table_same made]
        exact ⟨rfl,.inl ⟨by simp [bald_resolve_types.RANK_UNDEF,start],by simp [bald_resolve_types.UniqueState.NONE]⟩⟩
    · funext n
      change ((put g').val[n]?).join = _
      rw [(put_is g').2,List.getElem?_set]
      by_cases e : FirstWrites.place (contents names shard base lld exclude |>.at_ f.val a.val).id = n
      · subst e
        have inside : FirstWrites.place (contents names shard base lld exclude |>.at_ f.val a.val).id < t.cells.val.length := by
          rcases was with there | ⟨fresh,_⟩
          · exact (List.getElem?_eq_some_iff.mp there).1
          · exact (List.getElem?_eq_some_iff.mp fresh).1
        rw [ite_eq_left rfl,ite_eq_left inside]
        rw [Function.update_apply]; exact (ite_eq_left rfl).symm
      · rw [ite_eq_right e]
        rw [Function.update_apply]; exact (ite_eq_right (Ne.symm e)).symm

/-- **The globals of a shard.** The walk of `Region` over memory that nothing wrote leaves for each name what the steps
of the symbols with its name make of it, in the order of the files. -/
theorem region_exact {R : Type} {hears : Report (σ := σ) R} (names : region.Names (σ := σ)) (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool)
    {inputs : Inputs (σ := σ)} (plain : Plain inputs (contents names shard base lld exclude)) (few : inputs.files.val.length ≤ 2^32) {cells : FirstWrites.Cells (Global (σ := σ))}
    {ready : InitializedGlobals} (fresh : ∀ c ∈ cells.val, c = none) (fits : FirstWrites.Fits cells ready) {here : region.Here}
    {s : Slice Std.U32} {notes : ShardNotes} {r : R} {out : Walk σ × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard (table names shard base lld exclude) hears inputs ⟨here,cells,ready⟩ s notes r = ok out) :
    ∃ ids, (∀ n, Settles inputs (contents names shard base lld exclude) (fun n => (out.1.cells.val[n]?).join)
      (places (contents names shard base lld exclude) inputs.files.val.length) ids n) ∧ Heard hears r ids out.2.2.2 := by
  suffices empty : ∀ n, (cells.val[n]?).join = none by
    obtain ⟨ids,settled,heard,_⟩ := walk_exact (table_lawful names shard base lld exclude) (fun _ _ _ _ _ _ _ _ _ _ => trivial) plain few ⟨fits,fun f h => by simp at h⟩ empty ran
    exact ⟨ids,settled,heard⟩
  intro n
  cases e : cells.val[n]? with
  | none => rfl
  | some c => rw [fresh c (List.mem_of_getElem? e)]; rfl

#print axioms number_exact
#print axioms name_exact
#print axioms excludes_exact
#print axioms region_exact
#print axioms table_lawful
end bald_resolve_walk
