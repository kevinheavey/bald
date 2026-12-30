import WasmMade
import WasmPermute

/-! All names that Bald defines itself (`bald_wasm_gc_roots::made`), and the object that has them. An input's definition of such a name goes first. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots ParseRun
namespace WasmMadeNames
open WasmWinner (Object Row row)
open WasmPermute (next_enum)
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_gc_roots.Foreign σ] [bald_wasm_gc_roots.Calls σ]

abbrev Definitions := bald_wasm_definitions.definitions.Definitions
abbrev Names := alloc.collections.btree.set.BTreeSet String alloc.alloc.Global

/-- The text of a string. -/
abbrev Text (x : String) (z : Str) : Prop := alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x = ok z

theorem Text.one {x : String} {y z : Str} (h : Text x y) (k : Text x z) : y = z := same (h.symm.trans k)

/-- A copy has the same text. -/
theorem owned {z : Str} {x : String} (h : Str.Insts.AllocBorrowToOwnedString.to_owned z = ok x) : Text x z := by
  by_cases valid : (Str.utf8 z).IsValidUTF8
  · obtain ⟨t,a,b⟩ := Str.owned_borrow z valid
    cases same (h.symm.trans a)
    exact b
  · simp only [Str.Insts.AllocBorrowToOwnedString.to_owned,alloc.string.String.Insts.CoreConvertFromShared0Str.from,String.fromUTF8?] at h
    unfold Str.utf8 at valid
    rw [dite_eq_right valid] at h
    cases failed h

/-- What Bald's ordered sets, its map of definitions and its strings have to do. `mem` says what is in a set, and `left` what a loop over it still has. -/
structure Holds (mem : Names → String → Prop) (left : alloc.collections.btree.set.Iter String → List String) (look : Definitions → Str → Option Row) : Prop where
  empty : ∀ {s x}, alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default String = ok s → ¬mem s x
  insert : ∀ {s x b s'}, alloc.collections.btree.set.BTreeSet.insert core.alloc.AllocatorCloneGlobal alloc.string.String.Insts.CoreCmpOrd s x = ok (b,s') →
    ∀ y, mem s' y ↔ mem s y ∨ y = x
  bare : ∀ {s}, alloc.collections.btree.set.BTreeSet.is_empty core.alloc.AllocatorCloneGlobal s = ok true → ∀ x, ¬mem s x
  each : ∀ {s it}, SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.alloc.AllocatorCloneGlobal s = ok it → ∀ x, x ∈ left it ↔ mem s x
  next : ∀ {it o it'}, alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it = ok (o,it') → left it = o.toList ++ left it' ∧ (o = none → left it = [])
  defined : ∀ {d z b}, bald_wasm_definitions.definitions.Definitions.contains_key d z = ok b → (b = true ↔ (look d z).isSome = true)
  define : ∀ {d z r o d'}, bald_wasm_definitions.definitions.Definitions.insert d z r = ok (o,d') → look d' = fun y => if y = z then some (row r) else look d y
  join : ∀ {a b : Str} {x z}, alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatStrString (Shared0T.Insts.CoreBorrowBorrow Str))
    (Array.to_slice (Array.make 2#usize [a,b])) = ok x → Text x z → z.val = a.val ++ b.val

variable {mem : Names → String → Prop} {left : alloc.collections.btree.set.Iter String → List String} {look : Definitions → Str → Option Row}

/-- The set has this name. -/
def In (mem : Names → String → Prop) (s : Names) (z : Str) : Prop := ∃ x, mem s x ∧ Text x z

theorem add_exact (holds : Holds mem left look) {m m' : made.Made} {z : Str} {d} (run : made.Made.add m z d = ok m') (y : Str) :
    In mem m'.names y ↔ In mem m.names y ∨ y = z ∧ look d z = none := by
  unfold made.Made.add at run
  obtain ⟨b,has,run⟩ := bind_ok.mp run
  have has := holds.defined has
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · cases same run
    have := has.mp yes
    refine ⟨.inl,fun h => h.elim id fun ⟨_,e⟩ => ?_⟩
    rw [e] at this; cases this
  · obtain ⟨x,copy,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,s'⟩,put,run⟩ := bind_ok.mp run
    cases same run
    have none_ : look d z = none := by
      cases e : look d z with
      | none => rfl
      | some _ => exact absurd (has.mpr (by rw [e]; rfl)) no
    simp only [In,holds.insert put]
    constructor
    · rintro ⟨w,h | rfl,t⟩
      · exact .inl ⟨w,h,t⟩
      · exact .inr ⟨t.one (owned copy),none_⟩
    · rintro (⟨w,h,t⟩ | ⟨rfl,_⟩)
      · exact ⟨w,.inl h,t⟩
      · exact ⟨x,.inr rfl,owned copy⟩

theorem next_owned {α : Type} {it it' : alloc.vec.Vec α} {o} (run : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    it.val = o.toList ++ it'.val ∧ (o = none → it.val = []) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run
  · rename_i e
    cases same run
    exact ⟨by rw [e]; rfl,fun _ => e⟩
  · rename_i a l e
    cases same run
    exact ⟨e.trans (congrArg (a :: ·) (alloc.vec.Vec.from_val ..).symm),nofun⟩

/-- The two bounds of a section. -/
def BoundOf (z s : Str) : Prop := z.val = (toStr "__start_").val ++ s.val ∨ z.val = (toStr "__stop_").val ++ s.val

/-- One of the fixed names, in this kind of output. -/
def Fixed (pic shared : Bool) (z : Str) : Prop := ∃ s, made.defines s pic shared = ok true ∧ bald_wasm_options.LinkerSymbol.name s = ok z

/-- **Bald defines these names and no others,** if no input does. -/
theorem made_exact (holds : Holds mem left look) {os : Slice Object} {active : Slice Bool} {pic shared : Bool} {d m} (run : made.names os active (pic,shared) d = ok m) (z : Str) :
    In mem m.names z ↔ look d z = none ∧ (Fixed pic shared z ∨ ∃ s, BoundOf z s ∧ ∃ (p : Nat) (o : Object), os.val[p]? = some o ∧ active.val[p]? = some true ∧ WasmMade.Bounds o s) := by
  unfold made.names at run
  obtain ⟨m0,new_,run⟩ := bind_ok.mp run
  have new_ : ¬In mem m0.names z := by
    unfold made.Made.Insts.CoreDefaultDefault.default at new_
    obtain ⟨s,e,new_⟩ := bind_ok.mp new_
    obtain ⟨_,_,new_⟩ := bind_ok.mp new_
    cases same new_
    rintro ⟨x,h,_⟩; exact holds.empty e h
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  have start : it.remaining = made.FIXED.val := by rw [← same start]
  obtain ⟨⟨bs,hm⟩,first,run⟩ := bind_ok.mp run
  -- The fixed names.
  have first : In mem bs z ↔ look d z = none ∧ Fixed pic shared z := by
    unfold made.names_loop0 at first
    have all_ : (In mem bs z ↔ look d z = none ∧ ∃ s ∈ made.FIXED.val, made.defines s pic shared = ok true ∧ bald_wasm_options.LinkerSymbol.name s = ok z) := by
      refine PartialLoop.returns (inv := fun x => ∃ done_, made.FIXED.val = done_ ++ x.1.remaining ∧
          (In mem x.2.1 z ↔ look d z = none ∧ ∃ s ∈ done_, made.defines s pic shared = ok true ∧ bald_wasm_options.LinkerSymbol.name s = ok z))
        (post := fun r => In mem r.1 z ↔ look d z = none ∧ ∃ s ∈ made.FIXED.val, made.defines s pic shared = ok true ∧ bald_wasm_options.LinkerSymbol.name s = ok z)
        ?_ ⟨[],by simp [start],by simpa using new_⟩ first
      rintro ⟨it,w,h⟩ r ⟨done_,parts,sofar⟩ one
      simp only at parts sofar one
      unfold made.names_loop0.body at one
      obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
      unfold core.array.iter.IntoIter.next at next
      obtain ⟨l⟩ := it
      cases l with
      | nil =>
        cases same next
        cases same one
        simp only [List.append_nil] at parts
        rw [parts]; exact sofar
      | cons s l =>
        cases same next
        obtain ⟨b,def_,one⟩ := bind_ok.mp one
        have next_ : made.FIXED.val = (done_ ++ [s]) ++ l := by simpa using parts
        rcases tested one with ⟨rfl,one⟩ | ⟨no,one⟩
        · obtain ⟨n,name_,one⟩ := bind_ok.mp one
          obtain ⟨m1,add_,one⟩ := bind_ok.mp one
          cases same one
          refine ⟨_,next_,?_⟩
          rw [add_exact holds add_ z,sofar]
          constructor
          · rintro (⟨a,t,mt,b⟩ | ⟨rfl,a⟩)
            · exact ⟨a,t,List.mem_append_left _ mt,b⟩
            · exact ⟨a,s,by simp,def_,name_⟩
          · rintro ⟨a,t,mt,b,c⟩
            rcases List.mem_append.mp mt with mt | mt
            · exact .inl ⟨a,t,mt,b,c⟩
            · rw [List.mem_singleton.mp mt,name_] at c
              cases same c
              exact .inr ⟨rfl,a⟩
        · cases same one
          refine ⟨_,next_,?_⟩
          rw [sofar]
          refine and_congr Iff.rfl ⟨fun ⟨t,mt,h⟩ => ⟨t,List.mem_append_left _ mt,h⟩,fun ⟨t,mt,b,c⟩ => ⟨t,(List.mem_append.mp mt).resolve_right fun mt => ?_,b,c⟩⟩
          rw [List.mem_singleton.mp mt,def_] at b
          exact no (same b)
    rw [all_]
    refine and_congr Iff.rfl ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,?_,h⟩⟩
    unfold made.FIXED
    cases s <;> simp [Array.make]
  obtain ⟨v,bounded_,run⟩ := bind_ok.mp run
  obtain ⟨it1,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨⟨bs1,hm1⟩,second,run⟩ := bind_ok.mp run
  cases same run
  show In mem bs1 z ↔ _
  have second : In mem bs1 z ↔ In mem bs z ∨ look d z = none ∧ ∃ s ∈ v.val, BoundOf z s := by
    unfold made.names_loop1 at second
    refine PartialLoop.returns (inv := fun x => ∃ done_, v.val = done_ ++ x.1.val ∧ (In mem x.2.1 z ↔ In mem bs z ∨ look d z = none ∧ ∃ s ∈ done_, BoundOf z s))
      (post := fun r => In mem r.1 z ↔ In mem bs z ∨ look d z = none ∧ ∃ s ∈ v.val, BoundOf z s) ?_ ⟨[],by simp,by simp⟩ second
    rintro ⟨it,w,h⟩ r ⟨done_,parts,sofar⟩ one
    simp only at parts sofar one
    unfold made.names_loop1.body at one
    obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
    have next := next_owned next
    cases o with
    | none =>
      cases same one
      rw [next.2 rfl,List.append_nil] at parts
      rw [parts]; exact sofar
    | some s =>
      obtain ⟨it2,pair_,one⟩ := bind_ok.mp one
      cases same pair_
      obtain ⟨⟨w1,h1⟩,inner,one⟩ := bind_ok.mp one
      cases same one
      refine ⟨done_ ++ [s],by rw [parts,next.1]; simp,?_⟩
      have inner : In mem w1 z ↔ In mem w z ∨ look d z = none ∧ BoundOf z s := by
        unfold made.names_loop1_loop0 at inner
        refine PartialLoop.returns (inv := fun x => ∃ done_, [toStr "__start_",toStr "__stop_"] = done_ ++ x.1.remaining ∧
            (In mem x.2.1 z ↔ In mem w z ∨ look d z = none ∧ ∃ p ∈ done_, z.val = p.val ++ s.val))
          (post := fun r => In mem r.1 z ↔ In mem w z ∨ look d z = none ∧ BoundOf z s) ?_ ⟨[],by simp [Array.make],by simp⟩ inner
        rintro ⟨it,w2,h2⟩ r ⟨done_,parts,sofar⟩ one
        simp only at parts sofar one
        unfold made.names_loop1_loop0.body at one
        obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
        unfold core.array.iter.IntoIter.next at next
        obtain ⟨l⟩ := it
        cases l with
        | nil =>
          cases same next
          cases same one
          simp only [List.append_nil] at parts
          rw [← parts] at sofar
          refine sofar.trans ?_
          simp [BoundOf]
        | cons p l =>
          cases same next
          obtain ⟨both,lift_,one⟩ := bind_ok.mp one
          cases same lift_
          obtain ⟨x,join_,one⟩ := bind_ok.mp one
          obtain ⟨y,text_,one⟩ := bind_ok.mp one
          obtain ⟨m1,add_,one⟩ := bind_ok.mp one
          obtain ⟨⟨_,h3⟩,_,one⟩ := bind_ok.mp one
          cases same one
          have spelled := holds.join join_ text_
          refine ⟨done_ ++ [p],by rw [parts]; simp,?_⟩
          rw [add_exact holds add_ z,sofar,or_assoc]
          refine or_congr Iff.rfl ?_
          constructor
          · rintro (⟨a,q,mq,b⟩ | ⟨rfl,a⟩)
            · exact ⟨a,q,List.mem_append_left _ mq,b⟩
            · exact ⟨a,p,by simp,spelled⟩
          · rintro ⟨a,q,mq,b⟩
            rcases List.mem_append.mp mq with mq | mq
            · exact .inl ⟨a,q,mq,b⟩
            · rw [List.mem_singleton.mp mq] at b
              have : z = y := (Slice.eq_iff ..).mpr (b.trans spelled.symm)
              exact .inr ⟨this,this ▸ a⟩
      simp only
      rw [inner,sofar,or_assoc]
      refine or_congr Iff.rfl ?_
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      rw [← and_or_left]
  rw [second,first]
  simp only [WasmMade.bounded_exact bounded_]
  constructor
  · rintro (⟨a,b⟩ | ⟨a,s,c,b⟩)
    · exact ⟨a,.inl b⟩
    · exact ⟨a,.inr ⟨s,b,c⟩⟩
  · rintro ⟨a,b | ⟨s,b,c⟩⟩
    · exact .inl ⟨a,b⟩
    · exact .inr ⟨a,s,c,b⟩

/-- Nothing but the text of a name is kept. -/
def Retains (retain : Dyn (fun d => core.ops.function.Fn d Str Str)) : Prop := ∀ z y, (core.ops.function.Fn.dyn Str Str).call retain z = ok y → y = z

/-- The object has a definition of each name, and nothing else. -/
theorem object_exact (holds : Holds mem left look) {s : Names} {retain o} (run : made.object s retain = ok o) (keeps : Retains retain) :
    (∀ z, (∃ y ∈ o.symbols.val, y.«name» = z) ↔ In mem s z) ∧ ∀ y ∈ o.symbols.val, y.kind = 1#u8 ∧ y.flags = 516#u32 := by
  unfold made.object at run
  obtain ⟨n,_,run⟩ := bind_ok.mp run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  obtain ⟨v,all_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  cases same run
  show (∀ z, (∃ y ∈ v.val, y.«name» = z) ↔ _) ∧ ∀ y ∈ v.val, _
  unfold made.object_loop at all_
  have : (∀ z, (∃ y ∈ v.val, y.«name» = z) ↔ ∃ x ∈ left it, Text x z) ∧ ∀ y ∈ v.val, y.kind = 1#u8 ∧ y.flags = 516#u32 := by
    refine PartialLoop.returns (inv := fun x => ∃ done_, left it = done_ ++ left x.1 ∧ (∀ z, (∃ y ∈ x.2.val, y.«name» = z) ↔ ∃ x ∈ done_, Text x z) ∧
        ∀ y ∈ x.2.val, y.kind = 1#u8 ∧ y.flags = 516#u32)
      (post := fun v => (∀ z, (∃ y ∈ v.val, y.«name» = z) ↔ ∃ x ∈ left it, Text x z) ∧ ∀ y ∈ v.val, y.kind = 1#u8 ∧ y.flags = 516#u32)
      ?_ ⟨[],by simp,by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity]⟩ all_
    rintro ⟨it1,w⟩ r ⟨done_,parts,sofar,kinds⟩ one
    simp only at parts sofar kinds one
    unfold made.object_loop.body at one
    obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
    obtain ⟨a,b⟩ := holds.next next
    cases o with
    | none =>
      cases same one
      rw [b rfl,List.append_nil] at parts
      rw [parts]; exact ⟨sofar,kinds⟩
    | some x =>
      obtain ⟨z,text_,one⟩ := bind_ok.mp one
      obtain ⟨y,kept_,one⟩ := bind_ok.mp one
      cases keeps _ _ kept_
      obtain ⟨w',push,one⟩ := bind_ok.mp one
      cases same one
      refine ⟨done_ ++ [x],by rw [parts,a]; simp,fun z' => ?_,?_⟩
      · simp only [WasmMade.push_mem push,List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,sofar]
        exact or_congr Iff.rfl ⟨fun e => e ▸ text_,fun t => text_.symm.trans t |> same⟩
      · intro y m
        rw [WasmMade.push_mem push] at m
        rcases List.mem_append.mp m with m | m
        · exact kinds y m
        · rw [List.mem_singleton.mp m]; exact ⟨rfl,rfl⟩
  refine ⟨fun z => (this.1 z).trans ?_,this.2⟩
  simp only [holds.each start,In]

/-- **Then the table leads each of the object's names to it,** and all others where they went before. -/
theorem define_exact (holds : Holds mem left look) {d d'} {o : Object} {i : Std.Usize} (run : made.define d o i = ok d') (z : Str) :
    (∃ k y, o.symbols.val[k]? = some y ∧ y.«name» = z ∧ look d' z = some (i.val,k)) ∨ (∀ y ∈ o.symbols.val, y.«name» ≠ z) ∧ look d' z = look d z := by
  unfold made.define at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  unfold made.define_loop at run
  have list : (alloc.vec.Vec.deref o.symbols).val = o.symbols.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  refine PartialLoop.returns (inv := fun x => ∃ n, x.1.iter = ⟨alloc.vec.Vec.deref o.symbols,n⟩ ∧ x.1.count.val = n ∧
      ((∃ k y, o.symbols.val[k]? = some y ∧ y.«name» = z ∧ look x.2 z = some (i.val,k)) ∨ (∀ y ∈ o.symbols.val.take n, y.«name» ≠ z) ∧ look x.2 z = look d z))
    (post := fun r => (∃ k y, o.symbols.val[k]? = some y ∧ y.«name» = z ∧ look r z = some (i.val,k)) ∨ (∀ y ∈ o.symbols.val, y.«name» ≠ z) ∧ look r z = look d z)
    ?_ ⟨0,rfl,rfl,.inr ⟨by simp,rfl⟩⟩ run
  rintro ⟨⟨it,c⟩,w⟩ r ⟨n,rfl,c_,sofar⟩ one
  simp only at c_ sofar one
  unfold made.define_loop.body at one
  obtain ⟨⟨x,e'⟩,next,one⟩ := bind_ok.mp one
  rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨s,c',at_,rfl,rfl,c2⟩
  · cases same one
    rw [list] at full
    rw [List.take_of_length_le full] at sofar
    exact sofar
  · rw [list] at at_
    obtain ⟨⟨_,w'⟩,put,one⟩ := bind_ok.mp one
    cases same one
    refine ⟨n+1,rfl,c2,?_⟩
    simp only [holds.define put]
    by_cases e : z = s.«name»
    · subst e
      exact .inl ⟨n,s,at_,rfl,by simp [row,c_]⟩
    · rw [ite_eq_right e]
      refine sofar.imp (fun x => x) fun ⟨a,b⟩ => ⟨fun y m => ?_,b⟩
      rw [List.take_add_one,at_] at m
      rcases List.mem_append.mp m with m | m
      · exact a y m
      · simp only [Option.toList_some,List.mem_singleton] at m
        rw [m]; exact Ne.symm e

/-- **Bald adds one object with these names,** or nothing if there are none, and changes nothing else. `ys` are the symbols of that object. -/
theorem added_exact (holds : Holds mem left look) {s : Names} {retain} {os os' : alloc.vec.Vec Object} {act act' : alloc.vec.Vec Bool} {d d'}
    (run : made.add s (os,act,d) retain = ok (os',d',act')) (keeps : Retains retain) :
    ∃ ys : List WasmWinner.Symbol, (∀ k < os.val.length, os'.val[k]? = os.val[k]?) ∧ (∀ (k : Nat) y, ys[k]? = some y → WasmWinner.symbol? os'.val (os.val.length,k) = some y) ∧
      (∀ z, (∃ y ∈ ys, y.«name» = z) ↔ In mem s z) ∧ (∀ y ∈ ys, y.kind = 1#u8 ∧ y.flags = 516#u32) ∧
      ∀ z, (∃ (k : Nat) (y : WasmWinner.Symbol), ys[k]? = some y ∧ y.«name» = z ∧ look d' z = some (os.val.length,k)) ∨ (∀ y ∈ ys, y.«name» ≠ z) ∧ look d' z = look d z := by
  unfold made.add at run
  simp only at run
  obtain ⟨b,bare,run⟩ := bind_ok.mp run
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · cases same run
    rw [yes] at bare
    exact ⟨[],fun _ _ => rfl,by simp,fun z => ⟨by simp,fun ⟨x,h,_⟩ => (holds.bare bare x h).elim⟩,by simp,fun z => .inr ⟨by simp,rfl⟩⟩
  · obtain ⟨o,make,run⟩ := bind_ok.mp run
    obtain ⟨d1,enter,run⟩ := bind_ok.mp run
    obtain ⟨os1,push,run⟩ := bind_ok.mp run
    obtain ⟨act1,_,run⟩ := bind_ok.mp run
    cases same run
    have push := WasmMade.push_mem push
    obtain ⟨a,b⟩ := object_exact holds make keeps
    refine ⟨o.symbols.val,fun k lt => by rw [push,List.getElem?_append_left lt],fun k y h => ?_,a,b,fun z => by simpa using define_exact holds enter z⟩
    simp [WasmWinner.symbol?,push,h]

#print axioms made_exact
#print axioms object_exact
#print axioms define_exact
#print axioms added_exact
end WasmMadeNames
