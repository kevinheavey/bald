import DsoLibrary
import DsoDynamic

/-! The symbol table and the dynamic section of a library, wherever they are in the file. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open bald_elf_abi (Sym Shdr)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the entries say, without the names that the library asks others for. -/
def Says.bare (s : Says) : Says := { s with refs := [] }

theorem Says.with_bare (s : Says) (lld strings tag value) : (s.with lld strings tag value).bare = (s.bare.with lld strings tag value).bare := by
  unfold Says.with Says.bare
  dsimp only
  split_ifs <;> rfl

theorem Says.all_bare (lld strings) (xs : List bald_elf_abi.Dyn) (s : Says) : (s.all lld strings xs).bare = (s.bare.all lld strings xs).bare := by
  unfold Says.all
  generalize xs.takeWhile _ = ys
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,Says.with_bare,← ih]

/-- An entry never says that a symbol asks for a name. -/
theorem Says.all_refs (lld strings) (xs : List bald_elf_abi.Dyn) (s : Says) : (s.all lld strings xs).refs.filter bySymbol = s.refs.filter bySymbol := by
  unfold Says.all
  generalize xs.takeWhile _ = ys
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,ih]
    unfold Says.with
    dsimp only
    split_ifs <;> simp [bySymbol]

/-- The names that symbols ask for, of all that the parser has read. -/
def DynamicEntries.asked (d : DynamicEntries) : List (List Std.U8 × DsoRefKind) := (named_refs d.refs).filter bySymbol

/-- The symbol table with this header gives these definitions, and these names that it asks others for. -/
def Scanned (content : cell.MapCell (σ := σ) → Option Map) (l : Library (σ := σ)) (h : Shdr) (defs : Definitions (σ := σ))
    (old new : List (List Std.U8 × DsoRefKind)) (t : Tables) (s : Source (σ := σ)) : Prop :=
  Read content l h t defs s ∧ (l.lld = false → ∃ asks, new = old ++ asks ∧
    Asked s.lookup (needsOf l).val (List.range' 1 (t.syms.val.length - 1)) asks)

/-- What this dynamic section adds. -/
def Adds6 (l : Library (σ := σ)) (h : Shdr) (s s' : Says) : Prop :=
  ∃ (xs : List bald_elf_abi.Dyn) (strings : List Std.U8) (t : Shdr),
    h.sh_entsize.val = 16 ∧ xs.length * 16 = h.sh_size.val ∧ Table 16 DynOf l.data.val h.sh_offset.val xs ∧
    l.sections.val[h.sh_link.val]? = some t ∧ t.sh_offset.val + t.sh_size.val ≤ l.data.val.length ∧
    (strings = Stub.field l.data.val t.sh_offset.val t.sh_size.val ∨ t.sh_size.val = 0) ∧ strings.getLast? = some 0#u8 ∧
    s' = (s.all l.lld strings xs).bare

/-- If one item passes a test, all before it fail. -/
theorem single {α : Type} {p : α → Bool} {xs : List α} {x y : α} (one : xs.filter p = [x]) {i : Nat} (h : i < xs.length) (is : xs[i] = y) :
    (p y = true → (xs.take i).filter p = [] ∧ y = x ∧ (xs.take (i+1)).filter p = [x]) ∧
      (p y = false → (xs.take (i+1)).filter p = (xs.take i).filter p) := by
  have next : (xs.take (i+1)).filter p = (xs.take i).filter p ++ [y].filter p := by
    rw [List.take_succ_eq_append_getElem h,is,List.filter_append]
  constructor
  · intro yes
    have front : (xs.take (i+1)).filter p <+: [x] := by
      rw [← one]; exact (List.take_prefix _ _).filter _
    rw [next,List.filter_cons,ite_eq_left yes,List.filter_nil] at front ⊢
    obtain ⟨rest,eq⟩ := front
    cases before : (xs.take i).filter p with
    | nil => rw [before] at eq; simp at eq; exact ⟨rfl,eq.1,by simp [eq.1]⟩
    | cons a tl => rw [before] at eq; simp at eq
  · intro no
    rw [next,List.filter_cons,ite_eq_right (by simp [no]),List.filter_nil,List.append_nil]

/-- A library with one symbol table and one dynamic section is read from these two, whatever their order. -/
theorem tables_ok (host : Host σ) (joins : Joins σ) (concats : Concats σ) (syms : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf)
    (dyns : Casts σ bald_elf_abi.Dyn.Insts.BytemuckPodPod 16 DynOf) {content} (allocates : Allocates σ content)
    {r : FileTables (σ := σ)} (small : r.library.data.val.length < 24 * 2^32) {hs : Slice Shdr} {g h : Shdr}
    (one : hs.val.filter (fun s => s.sh_type.val = 11) = [h]) (two : hs.val.filter (fun s => s.sh_type.val = 6) = [g])
    {symbols symbols' dynamic dynamic'}
    (run : read_tables (σ := σ) FileTables.Insts.Bald_dynamicReadTables hs r symbols dynamic = ok (.Ok (),symbols',dynamic')) :
    (∃ t s, Scanned content r.library h symbols'.defs dynamic.asked dynamic'.asked t s) ∧ Adds6 r.library g dynamic.says.bare dynamic'.says.bare := by
  unfold read_tables at run
  peel run with it start
  cases same start
  unfold read_tables_loop at run
  let p11 := fun s : Shdr => decide (s.sh_type.val = 11)
  let p6 := fun s : Shdr => decide (s.sh_type.val = 6)
  let Inv := fun (i : Nat) (y : Symbols (σ := σ)) (d : DynamicEntries) =>
    ((hs.val.take i).filter p11 = [] ∧ d.asked = dynamic.asked ∨
      (hs.val.take i).filter p11 = [h] ∧ ∃ t s, Scanned content r.library h y.defs dynamic.asked d.asked t s) ∧
    ((hs.val.take i).filter p6 = [] ∧ d.says.bare = dynamic.says.bare ∨
      (hs.val.take i).filter p6 = [g] ∧ Adds6 r.library g dynamic.says.bare d.says.bare)
  have all := loop_ok (fun x : core.slice.iter.Iter Shdr × Symbols (σ := σ) × DynamicEntries => x.1.slice = hs ∧ Inv x.1.i x.2.1 x.2.2)
    (fun x => hs.val.length - x.1.i)
    (fun u => u.1 = .Ok () → Inv hs.val.length u.2.1 u.2.2) ?_ ?_ _ _ ⟨rfl,.inl ⟨by simp,rfl⟩,.inl ⟨by simp,rfl⟩⟩ run rfl
  · obtain ⟨a,b⟩ := all
    rw [List.take_length] at a b
    refine ⟨?_,?_⟩
    · rcases a with ⟨a,_⟩ | ⟨_,a⟩
      · rw [show hs.val.filter p11 = [h] from one] at a; cases a
      · exact a
    · rcases b with ⟨b,_⟩ | ⟨_,b⟩
      · rw [show hs.val.filter p6 = [g] from two] at b; cases b
      · exact b
  · rintro ⟨⟨s,i⟩,y,d⟩ z ⟨same_,a,b⟩ step
    dsimp only at same_ a b
    subst same_
    unfold read_tables_loop.body at step
    cases rest : s.val.drop i with
    | nil =>
      peel step with q next
      cases same ((LoopRounds.noItem s i rest).symm.trans next)
      cases same step
    | cons x xs =>
      obtain ⟨go,after,_⟩ := LoopRounds.item s i x xs rest
      have inside : i < s.val.length := by
        by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
      have at_ : s.val[i] = x := by
        rw [List.drop_eq_getElem_cons inside] at rest; exact (List.cons.inj rest).1
      peel step with q next
      cases same (go.symm.trans next)
      peel step with q read
      obtain ⟨res,y',d'⟩ := q
      peel step with cf branch
      obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp branch
      · cases same step
        refine ⟨⟨rfl,?_⟩,by dsimp only; omega⟩
        dsimp only
        obtain ⟨yes11,no11⟩ := single one inside at_
        obtain ⟨yes6,no6⟩ := single two inside at_
        unfold read_table at read
        split at read
        · rename_i kind
          have k : x.sh_type.val = 11 := by rw [kind]; rfl
          peel read with q reads
          obtain ⟨res,y1,v⟩ := q
          cases same read
          obtain ⟨before,rfl,now⟩ := yes11 (decide_eq_true k)
          have same6 := no6 (decide_eq_false (by omega))
          obtain ⟨t,s_,found,asks_⟩ := read_symbols_ok host joins concats syms allocates small reads
          refine ⟨.inr ⟨now,t,s_,found,fun gnu => ?_⟩,?_⟩
          · obtain ⟨asks,more,all⟩ := asks_ gnu
            rcases a with ⟨_,a⟩ | ⟨a,_⟩
            · refine ⟨asks,?_,all⟩
              rw [← a]
              show (named_refs v).filter _ = _
              rw [more,List.filter_append,all.symbols]; rfl
            · rw [show List.filter p11 (List.take i s.val) = _ from before] at a; cases a
          rw [show List.filter p6 (List.take (i+1) s.val) = _ from same6]
          exact b
        · rename_i kind
          have k : x.sh_type.val = 6 := by rw [kind]; rfl
          peel read with q reads
          obtain ⟨res,d1⟩ := q
          cases same read
          obtain ⟨before,rfl,now⟩ := yes6 (decide_eq_true k)
          have same11 := no11 (decide_eq_false (by omega))
          show (_ ∧ _)
          rw [show List.filter p11 (List.take (i+1) s.val) = _ from same11]
          obtain ⟨xs,strings,t,h1,h2,h3,h4,h5,h6,h7,h8⟩ := read_dynamic_ok host dyns reads
          have asked_ : d'.asked = d.asked := (congrArg (fun s : Says => s.refs.filter bySymbol) h8).trans (Says.all_refs _ _ _ _)
          refine ⟨by rw [asked_]; exact a,.inr ⟨now,?_⟩⟩
          rcases b with ⟨_,b⟩ | ⟨b,_⟩
          · exact ⟨xs,strings,t,h1,h2,h3,h4,h5,h6,h7,by rw [h8,Says.all_bare,b]⟩
          · rw [show List.filter p6 (List.take i s.val) = _ from before] at b; cases b
        · rename_i ne11 ne6
          cases same read
          have same11 := no11 (decide_eq_false fun h => ne11 (UScalar.eq_of_val_eq h))
          have same6 := no6 (decide_eq_false fun h => ne6 (UScalar.eq_of_val_eq h))
          rw [show Inv (i+1) y d = Inv i y d by
            show (_ ∧ _) = (_ ∧ _)
            rw [show List.filter p11 (List.take (i+1) s.val) = _ from same11,show List.filter p6 (List.take (i+1) s.val) = _ from same6]]
          exact ⟨a,b⟩
      · dsimp only at step
        peel step with r1 back
        cases same step
  · rintro ⟨⟨s,i⟩,y,d⟩ z ⟨same_,a,b⟩ step good
    dsimp only at same_ a b
    subst same_
    unfold read_tables_loop.body at step
    cases rest : s.val.drop i with
    | nil =>
      peel step with q next
      cases same ((LoopRounds.noItem s i rest).symm.trans next)
      cases same step
      have full := List.drop_eq_nil_iff.mp rest
      have whole : s.val.take i = s.val.take s.val.length := by rw [List.take_of_length_le full,List.take_length]
      dsimp only
      show (_ ∧ _)
      rw [← whole]; exact ⟨a,b⟩
    | cons x xs =>
      obtain ⟨go,after,_⟩ := LoopRounds.item s i x xs rest
      peel step with q next
      cases same (go.symm.trans next)
      peel step with q read
      obtain ⟨res,y',d'⟩ := q
      peel step with cf branch
      obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp branch
      · cases same step
      · dsimp only at step
        peel step with r1 back
        cases same step
        subst good
        exact (residual back).elim

#print axioms tables_ok

end bald_dynamic
