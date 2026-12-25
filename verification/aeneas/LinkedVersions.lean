import NumberedVersions

/-! The numbers in `.gnu.version`, for all symbols and for the versions of glibc that mark a feature. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open PartialLoop (Gives next_element pushed bound)
open NumberedVersions (State Grows Has number passed failed)
open VersionText (Plain)
namespace LinkedVersions
variable {N : Type} [DecidableEq N]

/-- What stands for a symbol: the number of its version in a library, which can be firm, or a number that it had already. -/
def Rightly (base : Nat) (l : List (needs.Need N)) (want : ((DsoId × N) × Bool) ⊕ Std.U16) (n : Std.U16) : Prop :=
  match want with
  | .inl (a,firm) => Has base l a firm n
  | .inr given => n = given

omit [DecidableEq N] in
theorem Rightly.more {base : Nat} {l l' : List (needs.Need N)} {want : ((DsoId × N) × Bool) ⊕ Std.U16} {n : Std.U16} (here : Rightly base l want n)
    (grows : Grows l l') : Rightly base l' want n := by
  cases want with
  | inl a => exact Has.more here grows
  | inr given => exact here

/-- A reference of an LLD link is weak if no file has a strong one. All others are firm. -/
def firm {σ : Type} [Foreign σ] (lld : Bool) (globals : List (bald_resolve_types.Global (σ := σ))) (g : bald_input_types.GlobalId) : Bool :=
  !lld || (globals[g.val]?).any fun x => x.strong != 0#u32

def ofProvided (firm : Bool) (want : core.result.Result (DsoId × N) Std.U16) : ((DsoId × N) × Bool) ⊕ Std.U16 :=
  match want with
  | .Ok a => .inl (a,firm)
  | .Err n => .inr n

/-- What the symbols ask for, in their order. -/
def asked {σ : Type} [Foreign σ] (uses : needs.Uses (σ := σ) N) : List (((DsoId × N) × Bool) ⊕ Std.U16) :=
  List.zipWith (fun r g => ofProvided (firm uses.lld uses.globals.val g) r) uses.provided.val uses.dynsyms.val

theorem strong_right {σ : Type} [Foreign σ] (x : bald_resolve_types.Global (σ := σ)) :
    Gives (bald_resolve_types.Global.strong_ref x) fun o => o.isNone → x.strong = 0#u32 := by
  unfold bald_resolve_types.Global.strong_ref
  split
  · exact Gives.ret fun _ => by assumption
  · exact Gives.ret fun h => by cases h
  · exact Gives.ret fun h => by cases h
  · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun h => by cases h

def ofAlias : Option (DsoId × N) → ((DsoId × N) × Bool) ⊕ Std.U16
  | some a => .inl (a,true)
  | none => .inr 1#u16

theorem last {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β} (h : List.Forall₂ R xs ys) (one : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons one .nil
  | cons a _ ih => exact .cons a ih

/-- The state with versions of `all` only, grown from the list `l0`. -/
structure Goes (bytes : N → Slice Std.U8) (base : Nat) (start : List Std.U8) (all : DsoId × N → Prop) (l0 : List (needs.Need N)) (has : needs.Needs N)
    (table : List Std.U8) : Prop where
  state : State bytes base start has table
  grown : Grows l0 has.list.val
  among : ∀ e ∈ has.list.val, all e.version

/-- The numbers for the wanted ones are behind those `before`. -/
def Done (bytes : N → Slice Std.U8) (base : Nat) (start : List Std.U8) (all : DsoId × N → Prop) (before : List Std.U16) (l0 : List (needs.Need N))
    (wants : List (((DsoId × N) × Bool) ⊕ Std.U16)) (table : alloc.vec.Vec Std.U8) (has : needs.Needs N) (symbols : alloc.vec.Vec Std.U16) : Prop :=
  Goes bytes base start all l0 has table.val ∧ ∃ new, symbols.val = before ++ new ∧ List.Forall₂ (Rightly base has.list.val) wants new

section
variable {inst : needs.Name N} {bytes : N → Slice Std.U8} (plain : Plain inst bytes) {base : Nat} {start : List Std.U8} {all : DsoId × N → Prop}
include plain

theorem numbered {l0 : List (needs.Need N)} {has : needs.Needs N} {table : alloc.vec.Vec Std.U8} (goes : Goes bytes base start all l0 has table.val)
    {a : DsoId × N} (mem : all a) (weak : Bool) :
    Gives (needs.Needs.number inst has table a weak) fun r => ∀ i, r.1 = .Ok i → Goes bytes base start all l0 r.2.1 r.2.2.val ∧
      Grows has.list.val r.2.1.list.val ∧ Has base r.2.1.list.val a (!weak) i := by
  refine Gives.imp (number plain goes.state a weak) fun r good i eq => ?_
  obtain ⟨state,grows,only_,here⟩ := good i eq
  refine ⟨⟨state,goes.grown.trans grows,fun e h => ?_⟩,grows,here⟩
  rcases only_ e h with ⟨e',h',v⟩ | v
  · rw [← v]; exact goes.among e' h'
  · rw [v]; exact mem

omit plain in
theorem Done.next {before : List Std.U16} {l0 : List (needs.Need N)} {wants : List (((DsoId × N) × Bool) ⊕ Std.U16)} {table table' : alloc.vec.Vec Std.U8}
    {has has' : needs.Needs N} {symbols symbols' : alloc.vec.Vec Std.U16} (done : Done bytes base start all before l0 wants table has symbols)
    {want : ((DsoId × N) × Bool) ⊕ Std.U16} {n : Std.U16} (push : symbols'.val = symbols.val ++ [n])
    (goes : Goes bytes base start all l0 has' table'.val) (grows : Grows has.list.val has'.list.val) (here : Rightly base has'.list.val want n) :
    Done bytes base start all before l0 (wants ++ [want]) table' has' symbols' := by
  obtain ⟨_,new,is,right⟩ := done
  exact ⟨goes,new ++ [n],by rw [push,is,List.append_assoc],last (right.imp fun _ _ h => h.more grows) here⟩

theorem aliases_numbered {l0 : List (needs.Need N)} {has : needs.Needs N} {table : alloc.vec.Vec Std.U8} (goes : Goes bytes base start all l0 has table.val)
    (versions : Slice (Option (DsoId × N))) (mem : ∀ a, some a ∈ versions.val → all a) (symbols : alloc.vec.Vec Std.U16) :
    Gives (needs.number_aliases inst table has versions symbols) fun r => r.1 = .Ok () →
      Done bytes base start all symbols.val l0 (versions.val.map ofAlias) r.2.1 r.2.2.1 r.2.2.2 := by
  unfold needs.number_aliases needs.number_aliases_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Gives.loops (fun x => x.1.slice = versions ∧
    Done bytes base start all symbols.val l0 ((versions.val.take x.1.i).map ofAlias) x.2.1 x.2.2.1 x.2.2.2) ?_ ⟨rfl,goes,[],by simp,by simp⟩
  rintro ⟨it,table,has,symbols'⟩ ⟨same,done⟩
  dsimp only at same done ⊢
  unfold needs.number_aliases_loop.body
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  obtain ⟨keeps,ends,more⟩ := next_element _ got
  dsimp only at keeps ends more
  cases o with
  | none =>
    refine Gives.ret fun _ => ?_
    rw [List.take_of_length_le (same ▸ (ends rfl).1)] at done
    exact done
  | some version =>
    obtain ⟨at_,i_⟩ := more version rfl
    rw [same] at at_
    have wants : (versions.val.take it'.i).map ofAlias = (versions.val.take it.i).map ofAlias ++ [ofAlias version] := by
      rw [i_,List.take_add_one,at_]; simp
    cases version with
    | none =>
      refine Gives.step fun symbols'' push => Gives.ret ⟨keeps.trans same,?_⟩
      dsimp only
      rw [wants]
      exact done.next (pushed _ push) done.1 (.same _) (by simp [Rightly,ofAlias,bald_elf_types.VER_NDX_GLOBAL])
    | some a =>
      refine Gives.step fun ⟨r,has',table'⟩ one => passed (fun n good => ?_) fun e _ => ?_
      · obtain ⟨goes',grows,here⟩ := numbered plain done.1 (mem a (List.mem_of_getElem? at_)) false _ one n good
        refine Gives.step fun symbols'' push => Gives.ret ⟨keeps.trans same,?_⟩
        dsimp only
        rw [wants]
        exact done.next (pushed _ push) goes' grows here
      · exact Gives.step fun r1 err => Gives.ret fun h => absurd h (failed _ _ err ())

theorem symbols_numbered {σ : Type} [Foreign σ] {l0 : List (needs.Need N)} {has : needs.Needs N} {table : alloc.vec.Vec Std.U8}
    (goes : Goes bytes base start all l0 has table.val) (uses : needs.Uses (σ := σ) N) (paired : uses.dynsyms.val.length = uses.provided.val.length)
    (mem : ∀ a, core.result.Result.Ok a ∈ uses.provided.val → all a) (symbols : alloc.vec.Vec Std.U16) :
    Gives (needs.number_symbols inst table has uses symbols) fun r => r.1 = .Ok () →
      Done bytes base start all symbols.val l0 (asked uses) r.2.1 r.2.2.1 r.2.2.2 := by
  unfold needs.number_symbols needs.number_symbols_loop
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Gives.loops (fun x => x.1.fst.slice = uses.provided ∧ x.1.snd.slice = uses.dynsyms ∧ x.1.snd.i = x.1.fst.i ∧
    Done bytes base start all symbols.val l0 ((asked uses).take x.1.fst.i) x.2.1 x.2.2.1 x.2.2.2) ?_
    ⟨rfl,rfl,rfl,goes,[],by simp,by simp⟩
  rintro ⟨⟨it,other⟩,table,has,symbols'⟩ ⟨same,same',along,done⟩
  dsimp only at same same' along done ⊢
  unfold needs.number_symbols_loop.body
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  obtain ⟨⟨o1,it1⟩,got1,got⟩ := bound got
  obtain ⟨keeps,ends,more⟩ := next_element _ got1
  dsimp only at keeps ends more got
  cases o1 with
  | none =>
    obtain ⟨rfl,rfl⟩ : none = o ∧ _ = it' := by simpa using got
    refine Gives.ret fun _ => ?_
    rw [List.take_of_length_le (by
      have := (ends rfl).1
      rw [same] at this
      simp [asked]; omega)] at done
    exact done
  | some version =>
    obtain ⟨at_,i_⟩ := more version rfl
    rw [same] at at_
    obtain ⟨⟨o2,it2⟩,got2,got⟩ := bound got
    obtain ⟨keeps2,ends2,more2⟩ := next_element _ got2
    dsimp only at keeps2 ends2 more2 got
    cases o2 with
    | none =>
      have := (ends2 rfl).1
      have := (List.getElem?_eq_some_iff.1 at_).1
      rw [same'] at *
      omega
    | some global =>
      obtain ⟨rfl,rfl⟩ : some (version,global) = o ∧ _ = it' := by simpa using got
      have at_g : uses.dynsyms.val[it.i]? = some global := by
        have := (more2 global rfl).1
        rwa [same',along] at this
      have wants : (asked uses).take it1.i = (asked uses).take it.i ++ [ofProvided (firm uses.lld uses.globals.val global) version] := by
        rw [i_,List.take_add_one]; simp [asked,List.getElem?_zipWith,at_,at_g]
      have along' : it2.i = it1.i := by rw [i_,(more2 global rfl).2,along]
      cases version with
      | Err given =>
        refine Gives.step fun symbols'' push => Gives.ret ⟨keeps.trans same,keeps2.trans same',along',?_⟩
        dsimp only
        rw [wants]
        exact done.next (pushed _ push) done.1 (.same _) rfl
      | Ok a =>
        refine Gives.step fun weak chosen => Gives.step fun ⟨r,has',table'⟩ one => passed (fun n good => ?_) fun e _ => ?_
        · obtain ⟨goes',grows,here⟩ := numbered plain done.1 (mem a (List.mem_of_getElem? at_)) weak _ one n good
          refine Gives.step fun symbols'' push => Gives.ret ⟨keeps.trans same,keeps2.trans same',along',?_⟩
          dsimp only
          rw [wants]
          refine done.next (pushed _ push) goes' grows ?_
          obtain ⟨k,x,at_k,v,num,flags⟩ := here
          refine ⟨k,x,at_k,v,num,fun firm_ => flags ?_⟩
          cases weak with
          | false => rfl
          | true =>
            exfalso
            unfold firm at firm_
            cases lld : uses.lld with
            | false => simp [lld] at chosen
            | true =>
              simp only [lld,ite_true] at chosen
              obtain ⟨i,index,rest⟩ := bound chosen
              obtain ⟨g,read,rest⟩ := bound rest
              obtain ⟨o,ran,is⟩ := bound rest
              obtain rfl : UScalar.cast .Usize global = i := by simpa [bald_input_types.GlobalId.index] using index
              have at_g := NumberedVersions.read_at _ read
              rw [show (UScalar.cast .Usize global).val = global.val by simp] at at_g
              have none_ : o.isNone := by simpa [core.option.Option.is_none] using is
              simp [lld,at_g,strong_right g _ ran none_] at firm_
        · exact Gives.step fun r1 err => Gives.ret fun h => absurd h (failed _ _ err ())
end

#print axioms aliases_numbered
#print axioms symbols_numbered
end LinkedVersions
