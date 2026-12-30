import WasmArchiveRounds
import PartialLoop
import ParseRun

/-! Which of several definitions a name goes to (`bald_wasm_resolution::winner`), in plain terms. This is about links without LTO:
`Native` says that no name has a definition from bitcode. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
namespace WasmWinner
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Object := bald_wasm_object.object.Object
abbrev Symbol := bald_wasm_object.object.Symbol
abbrev Row := Nat × Nat
def row (r : Std.Usize × Std.Usize) : Row := (r.1.val,r.2.val)

theorem index_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index,Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i at_; cases same h; exact at_

theorem index_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  simp only [Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i seen; cases same h; exact seen

theorem index_mut_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,Slice.index_mut_usize] at h
  obtain ⟨⟨y,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨z,at_,got⟩ := bind_ok.mp got
  cases same got
  cases same h
  exact ⟨index_slice at_,fun w => Slice.set_val_eq ..⟩

def symbol? (os : List Object) (r : Row) : Option Symbol := os[r.1]?.bind (·.symbols.val[r.2]?)

/-- Weak definitions give way to common ones, and those to strong ones. -/
def strength (s : Symbol) : Nat := if s.flags.val &&& 3 = 1 then 0 else if s.flags.val &&& 3 = 3 then 1 else 2

theorem low_bits {x : Std.U32} {n : Std.U32} : (x &&& 3#u32 = n) ↔ x.val &&& 3 = n.val := by
  have low : (x &&& 3#u32).val = x.val &&& 3 := by simp
  rw [← low]
  exact ⟨fun e => by rw [e],fun e => UScalar.eq_of_val_eq e⟩

theorem weak_exact {s : Symbol} {b : Bool} (run : bald_wasm_object.object.Symbol.weak s = ok b) : b = true ↔ s.flags.val &&& 3 = 1 := by
  obtain ⟨i,e,run⟩ := bind_ok.mp run
  cases same e; cases same run
  rw [decide_eq_true_eq]; exact low_bits

theorem common_exact {s : Symbol} {b : Bool} (run : bald_wasm_object.object.Symbol.common s = ok b) : b = true ↔ s.flags.val &&& 3 = 3 := by
  obtain ⟨i,e,run⟩ := bind_ok.mp run
  cases same e; cases same run
  rw [decide_eq_true_eq]; exact low_bits

theorem rank_exact {s : Symbol} {r : Std.U8} (run : winner.rank s = ok r) : r.val = strength s := by
  unfold winner.rank at run
  obtain ⟨w,weak,run⟩ := bind_ok.mp run
  have weak := weak_exact weak
  unfold strength
  rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
  · rw [ite_eq_left (weak.mp y),← same run]; rfl
  · rw [ite_eq_right fun c => n (weak.mpr c)]
    obtain ⟨c,common,run⟩ := bind_ok.mp run
    have common := common_exact common
    rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
    · rw [ite_eq_left (common.mp y),← same run]; rfl
    · rw [ite_eq_right fun c => n (common.mpr c),← same run]; rfl

/-- No name has a definition from bitcode. -/
def Native (rules : winner.Rules) : Prop := ∀ z b,
  hashbrown_1.set.HashSet.contains alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
    foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    Str.Insts.CoreHashHash (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq alloc.string.String.Insts.CoreBorrowBorrowStr)
    rules.bitcode z = ok b → b = false

/-- Two definitions with the same kind and type, not both strong unless an option allows that: the stronger one stays, or else the old one. -/
theorem ordinary_exact {os : Slice Object} {rules : winner.Rules} {old new r} (run : winner.ordinary_winner os rules old new = ok (some r))
    (native : Native rules) : ∃ a b, symbol? os.val (row old) = some a ∧ symbol? os.val (row new) = some b ∧ a.kind = b.kind ∧
      (strength a = 2 → strength b = 2 → rules.multiple = true) ∧ r = if strength a < strength b then new else old := by
  obtain ⟨o1,o2⟩ := old
  obtain ⟨n1,n2⟩ := new
  unfold winner.ordinary_winner at run
  obtain ⟨o,oat,run⟩ := bind_ok.mp run
  obtain ⟨a,aat,run⟩ := bind_ok.mp run
  obtain ⟨n,nat_,run⟩ := bind_ok.mp run
  obtain ⟨b,bat,run⟩ := bind_ok.mp run
  have ha : symbol? os.val (row (o1,o2)) = some a := by simp [symbol?,row,index_slice oat,index_vec aat]
  have hb : symbol? os.val (row (n1,n2)) = some b := by simp [symbol?,row,index_slice nat_,index_vec bat]
  rcases tested run with ⟨_,run⟩ | ⟨kinds,run⟩
  · cases same run
  have kinds : a.kind = b.kind := Classical.not_not.mp fun c => kinds (by simpa using fun e => c (UScalar.eq_of_val_eq e))
  refine ⟨a,b,ha,hb,kinds,?_⟩
  -- What is left once both have the same type and neither is from bitcode.
  have rest : ∀ {k : Result (Option (Std.Usize × Std.Usize))}, k = (do
      let before ← winner.rank a
      let after ← winner.rank b
      if before = 2#u8 then
        if after = 2#u8 then if rules.multiple then if after > before then ok (some (n1,n2)) else ok (some (o1,o2)) else ok none
        else if after > before then ok (some (n1,n2)) else ok (some (o1,o2))
      else if after > before then ok (some (n1,n2)) else ok (some (o1,o2))) → k = ok (some r) →
      (strength a = 2 → strength b = 2 → rules.multiple = true) ∧ r = if strength a < strength b then (n1,n2) else (o1,o2) := by
    rintro k rfl run
    obtain ⟨x,hx,run⟩ := bind_ok.mp run
    obtain ⟨y,hy,run⟩ := bind_ok.mp run
    have cond : (y > x) ↔ strength a < strength b := by
      rw [← rank_exact hx,← rank_exact hy]; exact UScalar.lt_equiv ..
    have final : (if y > x then ok (some (n1,n2)) else ok (some (o1,o2))) = (ok (some r) : Result _) →
        r = if strength a < strength b then (n1,n2) else (o1,o2) := by
      intro run
      by_cases c : y > x
      · rw [ite_eq_left c] at run; rw [ite_eq_left (cond.mp c)]; exact (Option.some.inj (same run)).symm
      · rw [ite_eq_right c] at run; rw [ite_eq_right (fun d => c (cond.mpr d))]; exact (Option.some.inj (same run)).symm
    have two : ∀ {u : Std.U8} {e : Symbol}, u.val = strength e → u ≠ 2#u8 → strength e ≠ 2 := fun h no e => no (UScalar.eq_of_val_eq (h.trans e))
    rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
    · rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
      · rcases tested run with ⟨m,run⟩ | ⟨_,run⟩
        · exact ⟨fun _ _ => m,final run⟩
        · cases same run
      · exact ⟨fun _ e => absurd e (two (rank_exact hy) no),final run⟩
    · exact ⟨fun e => absurd e (two (rank_exact hx) no),final run⟩
  have bits : ∀ {k k' : Result (Option (Std.Usize × Std.Usize))},
      (do
        let b1 ← hashbrown_1.set.HashSet.contains alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
          foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
          Str.Insts.CoreHashHash (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq alloc.string.String.Insts.CoreBorrowBorrowStr)
          rules.bitcode b.«name»
        if b1 then k else k') = ok (some r) → k' = ok (some r) := by
    intro k k' run
    obtain ⟨b1,has,run⟩ := bind_ok.mp run
    cases native _ _ has
    simpa using run
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · exact rest rfl (bits run)
    · cases same run
  · exact rest rfl (bits run)

/-- The table of definitions, by the number of the name. -/
abbrev Table := alloc.vec.Vec (Option (Str × (Std.Usize × Std.Usize)))
def winnerOf (t : Table) (id : Nat) : Option Row := (t.val[id]?).join.map fun e => row e.2

/-- One more, unless it wraps to zero, which has no room for anything. -/
theorem next_size {x m : Std.Usize} (h : x + 1#usize = ok m ∨ lift (Std.Usize.wrapping_add x 1#usize) = ok m) : m.val = x.val+1 ∨ m.val = 0 := by
  rcases h with h | h
  · exact .inl (by simpa using ParseRun.plus h)
  · have := same h
    subst this
    have top := x.hBounds
    rw [Std.Usize.wrapping_add_val_eq]
    by_cases c : x.val+1 < UScalar.size .Usize
    · exact .inl (by simpa using Nat.mod_eq_of_lt c)
    · right
      have : x.val+1 = UScalar.size .Usize := by simp only [UScalar.size] at c ⊢; omega
      simp [this]

/-- The table learns about one more definition of `id`. -/
def learn (os : List Object) (t : Nat → Option Row) (id : Nat) (new : Row) (i : Nat) : Option Row :=
  if i = id then
    match t id with
    | none => some new
    | some old => some (if ((symbol? os old).map strength).getD 0 < ((symbol? os new).map strength).getD 0 then new else old)
  else t i

/-- **A definition that no COMDAT group takes away is compared with the one in the table.** -/
theorem record_exact {t t' : Table} {id : Std.Usize} {os : Slice Object} {rules : winner.Rules} {new}
    (run : winner.record_definition t id os rules new = ok (some (),t')) (native : Native rules) :
    ∃ o s gone, os.val[new.1.val]? = some o ∧ o.symbols.val[new.2.val]? = some s ∧ bald_wasm_object.object.Object.discarded o s = ok gone ∧
      if gone then t' = t else winnerOf t' = learn os.val (winnerOf t) id.val (row new) := by
  obtain ⟨n1,n2⟩ := new
  unfold winner.record_definition at run
  obtain ⟨o,oat,run⟩ := bind_ok.mp run
  obtain ⟨s,sat,run⟩ := bind_ok.mp run
  obtain ⟨gone,dis,run⟩ := bind_ok.mp run
  refine ⟨o,s,gone,index_slice oat,index_vec sat,dis,?_⟩
  rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
  · rw [ite_eq_left y]; have := same run; simp only [Prod.mk.injEq] at this; exact this.2.symm
  rw [ite_eq_right n]
  obtain ⟨u,grown,run⟩ := bind_ok.mp run
  obtain ⟨⟨e,put⟩,got,run⟩ := bind_ok.mp run
  obtain ⟨at_,put_⟩ := index_mut_vec got
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have grown : winnerOf u = winnerOf t := by
    rcases tested grown with ⟨short,grown⟩ | ⟨_,grown⟩
    · obtain ⟨m,sum,grown⟩ := bind_ok.mp grown
      have sum := next_size (by first | exact .inl sum | exact .inr sum)
      have short : t.val.length ≤ id.val := by simpa using short
      have : u.val = t.val.resize m none := by
        have := alloc.vec.Vec.resize_spec (core.clone.CloneOption (core.clone.CloneTuple2 (Shared0T.Insts.CoreCloneClone Str)
          (core.clone.CloneTuple2 core.clone.CloneUsize core.clone.CloneUsize))) t m none rfl
        rw [grown] at this
        simpa using this
      rw [this,List.resize_length] at lt
      have sum := sum.resolve_right (by omega)
      funext i
      unfold winnerOf
      rw [this,List.resize,List.take_of_length_le (by omega),ite_eq_left (Nat.zero_le _)]
      by_cases c : i < t.val.length
      · rw [List.getElem?_append_left c]
      · rw [List.getElem?_append_right (by omega),List.getElem?_replicate,List.getElem?_eq_none (by omega : t.val.length ≤ i)]
        split <;> rfl
    · rw [same grown]
  have here : winnerOf t id.val = e.map fun e => row e.2 := by rw [← grown]; simp [winnerOf,at_]
  have after : ∀ y : Str × (Std.Usize × Std.Usize), winnerOf (put (some y)) = fun i => if i = id.val then some (row y.2) else winnerOf t i := by
    intro y; funext i
    rw [← grown]
    unfold winnerOf
    rw [put_,List.getElem?_set]
    by_cases c : id.val = i
    · subst c; simp [lt]
    · simp [c,Ne.symm c]
  funext i
  unfold learn
  rw [here]
  cases e with
  | none =>
    obtain ⟨s1,_,run⟩ := bind_ok.mp run
    have := same run; simp only [Prod.mk.injEq] at this
    rw [← this.2,after]; rfl
  | some p =>
    obtain ⟨z,old⟩ := p
    obtain ⟨w,won,run⟩ := bind_ok.mp run
    obtain ⟨cf,branch,run⟩ := bind_ok.mp run
    rcases tried.mp branch with ⟨r,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨a,b,ha,hb,_,_,rfl⟩ := ordinary_exact won native
      rw [← this.2,after]
      simp only [Option.map_some,ha,hb,Option.getD_some]
      by_cases c : strength a < strength b <;> simp [c]
    · obtain ⟨o3,res,run⟩ := bind_ok.mp run
      have := same run; simp only [Prod.mk.injEq] at this
      rw [this.1] at res
      simp [core.option.FromResidual.from_residual] at res

/-- What Bald's map from names to definitions has to do. It is a hash map, in one of three forms. -/
structure Lookup (look : bald_wasm_definitions.definitions.Definitions → Str → Option Row) : Prop where
  get : ∀ {d z o}, bald_wasm_definitions.definitions.Definitions.get d z = ok o → look d z = o.map row
  insert : ∀ {d z r o d'}, bald_wasm_definitions.definitions.Definitions.insert d z r = ok (o,d') → look d' = fun y => if y = z then some (row r) else look d y

/-- They have one type, or are no functions. -/
def Typed (os : Slice Object) (s : Symbol) (r c : Std.Usize × Std.Usize) : Prop :=
  s.kind = 0#u8 → link.same_function_type os r c = ok (.Ok true)

/-- The definition `r`, which the replay noted, takes its name back from `c`. -/
structure Takes (os : Slice Object) (o : Object) (s a : Symbol) (r c : Std.Usize × Std.Usize) : Prop where
  other : c ≠ r
  kind : a.kind = s.kind
  strong : strength a ≤ strength s
  counts : bald_wasm_object.object.Object.discarded o s = ok false
  typed : Typed os s r c

/-- One step of `keep_first_definitions`. -/
def KeepsFirst (os : Slice Object) (t : Str → Option Row) (r : Std.Usize × Std.Usize) (t' : Str → Option Row) : Prop :=
  ∃ o s, os.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧
    (t s.«name» = none ∧ t' = t ∨ ∃ c a, t s.«name» = some (row c) ∧ symbol? os.val (row c) = some a ∧
      (Takes os o s a r c ∧ (t' = fun y => if y = s.«name» then some (row r) else t y) ∨ ¬Takes os o s a r c ∧ t' = t))

inductive Each {α β : Type} (R : β → α → β → Prop) : β → List α → β → Prop
  | nil {b} : Each R b [] b
  | cons {b c d x l} : R b x c → Each R c l d → Each R b (x::l) d

theorem Each.snoc {α β : Type} {R : β → α → β → Prop} {b c d x l} (h : Each R b l c) (one : R c x d) : Each R b (l ++ [x]) d := by
  induction h with
  | nil => exact .cons one .nil
  | cons a _ ih => exact .cons a (ih one)

/-- **What the loop over the replay's notes does.** -/
theorem keep_exact {os : Slice Object} {rules : winner.Rules} {d d'} {first : Slice (Std.Usize × Std.Usize)} {look}
    (run : winner.keep_first_definitions os rules d first = ok d') (native : Native rules) (map : Lookup look) :
    Each (KeepsFirst os) (look d) first.val (look d') := by
  unfold winner.keep_first_definitions at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  have it_ : it = ⟨first,0⟩ := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using start
  subst it_
  unfold winner.keep_first_definitions_loop at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = first ∧ Each (KeepsFirst os) (look d) (first.val.take x.1.i) (look x.2))
    (post := fun y => Each (KeepsFirst os) (look d) first.val (look y)) ?_ ⟨rfl,by simpa using Each.nil⟩ run
  rintro ⟨it,e⟩ r ⟨rfl,sofar⟩ one
  simp only at sofar one
  unfold winner.keep_first_definitions_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    simpa [List.take_of_length_le (none_ rfl).1] using sofar
  | some n =>
    obtain ⟨at_,step_⟩ := some_ n rfl
    suffices kept : ∃ e', r = ControlFlow.cont (it',e') ∧ KeepsFirst os (look e) n (look e') by
      obtain ⟨e',rfl,kept⟩ := kept
      refine ⟨slice_,?_⟩
      simp only [step_,List.take_add_one,at_,Option.toList_some]
      exact sofar.snoc kept
    obtain ⟨n1,n2⟩ := n
    obtain ⟨o1,oat,one⟩ := bind_ok.mp one
    obtain ⟨s,sat,one⟩ := bind_ok.mp one
    obtain ⟨o2,get,one⟩ := bind_ok.mp one
    have get := map.get get
    have ho := index_slice oat
    have hs := index_vec sat
    cases o2 with
    | none => exact ⟨e,(same one).symm,o1,s,ho,hs,.inl ⟨by rw [get]; rfl,rfl⟩⟩
    | some c =>
      obtain ⟨c1,c2⟩ := c
      obtain ⟨o3,cat,one⟩ := bind_ok.mp one
      obtain ⟨a,aat,one⟩ := bind_ok.mp one
      have ha : symbol? os.val (row (c1,c2)) = some a := by simp [symbol?,row,index_slice cat,index_vec aat]
      have stays : ¬Takes os o1 s a (n1,n2) (c1,c2) → ok (ControlFlow.cont (it',e)) = ok r →
          ∃ e', r = ControlFlow.cont (it',e') ∧ KeepsFirst os (look e) (n1,n2) (look e') := fun no yes =>
        ⟨e,(same yes).symm,o1,s,ho,hs,.inr ⟨(c1,c2),a,by rw [get]; rfl,ha,.inr ⟨no,rfl⟩⟩⟩
      obtain ⟨ne,differs,one⟩ := bind_ok.mp one
      have differs : ne = true ↔ (c1,c2) ≠ (n1,n2) := by
        unfold core.tuple.PartialEqPair.ne at differs
        obtain ⟨d,first_,differs⟩ := bind_ok.mp differs
        have one_ : d = true ↔ c1 ≠ n1 := by rw [← same first_]; simp [core.cmp.impls.PartialEqUsize.ne]
        rcases tested differs with ⟨y,differs⟩ | ⟨n,differs⟩
        · rw [← same differs]; simp [one_.mp y]
        · have : c1 = n1 := Classical.not_not.mp fun c => n (one_.mpr c)
          rw [← same differs]; simp [core.cmp.impls.PartialEqUsize.ne,this]
      rcases tested one with ⟨y1,one⟩ | ⟨n1_,one⟩
      swap; · exact stays (fun t => n1_ (differs.mpr t.other)) one
      rcases tested one with ⟨y2,one⟩ | ⟨n2_,one⟩
      swap; · exact stays (fun t => n2_ t.kind) one
      obtain ⟨x,hx,one⟩ := bind_ok.mp one
      obtain ⟨y,hy,one⟩ := bind_ok.mp one
      have cond : x ≥ y ↔ strength a ≤ strength s := by rw [← rank_exact hx,← rank_exact hy]; exact UScalar.le_equiv ..
      rcases tested one with ⟨y3,one⟩ | ⟨n3_,one⟩
      swap; · exact stays (fun t => n3_ (cond.mpr t.strong)) one
      obtain ⟨gone,dis,one⟩ := bind_ok.mp one
      rcases tested one with ⟨y4,one⟩ | ⟨n4_,one⟩
      · exact stays (fun t => by rw [t.counts] at dis; cases same dis; cases y4) one
      have dis : bald_wasm_object.object.Object.discarded o1 s = ok false := by simpa [n4_] using dis
      obtain ⟨b2,has,one⟩ := bind_ok.mp one
      cases native _ _ has
      rcases tested one with ⟨y5,one⟩ | ⟨_,one⟩
      · cases y5
      have takes : Typed os s (n1,n2) (c1,c2) → ∀ {o' e'}, bald_wasm_definitions.definitions.Definitions.insert e s.«name» (n1,n2) = ok (o',e') →
          ok (ControlFlow.cont (it',e')) = ok r → ∃ e', r = ControlFlow.cont (it',e') ∧ KeepsFirst os (look e) (n1,n2) (look e') := fun typed _ e' put yes =>
        ⟨e',(same yes).symm,o1,s,ho,hs,.inr ⟨(c1,c2),a,by rw [get]; rfl,ha,.inl ⟨⟨differs.mp y1,y2,cond.mp y3,dis,typed⟩,map.insert put⟩⟩⟩
      rcases tested one with ⟨y6,one⟩ | ⟨n6_,one⟩
      · obtain ⟨⟨_,e'⟩,put,one⟩ := bind_ok.mp one
        exact takes (fun z => absurd z (by simpa using y6)) put one
      · obtain ⟨t,types,one⟩ := bind_ok.mp one
        obtain ⟨b3,un,one⟩ := bind_ok.mp one
        rcases tested one with ⟨y7,one⟩ | ⟨n7_,one⟩
        · obtain ⟨⟨_,e'⟩,put,one⟩ := bind_ok.mp one
          refine takes (fun _ => ?_) put one
          rw [types]
          have := same un
          cases t with
          | Ok v => simp only [core.result.Result.unwrap_or] at this; rw [this,y7]
          | Err _ => simp only [core.result.Result.unwrap_or] at this; rw [y7] at this; cases this
        · refine stays (fun t' => n7_ ?_) one
          have zero : s.kind = 0#u8 := UScalar.eq_of_val_eq (by simpa using n6_)
          have := t'.typed zero
          rw [types] at this
          cases same this
          exact (same un).symm

/-! ## The definition that wins -/

/-- A definition that no COMDAT group takes away. -/
def Counts (os : Slice Object) (r : Std.Usize × Std.Usize) : Prop :=
  ∃ o s, os.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ bald_wasm_object.object.Object.discarded o s = ok false

def force (os : Slice Object) (r : Std.Usize × Std.Usize) : Nat := ((symbol? os.val (row r)).map strength).getD 0

/-- One call of `record_definition`. -/
def Records (os : Slice Object) (t : Nat → Option Row) (call : Nat × (Std.Usize × Std.Usize)) (t' : Nat → Option Row) : Prop :=
  Counts os call.2 ∧ t' = learn os.val t call.1 (row call.2) ∨ ¬Counts os call.2 ∧ t' = t

theorem records {t t' : Table} {id : Std.Usize} {os : Slice Object} {rules : winner.Rules} {new}
    (run : winner.record_definition t id os rules new = ok (some (),t')) (native : Native rules) :
    Records os (winnerOf t) (id.val,new) (winnerOf t') := by
  obtain ⟨o,s,gone,ho,hs,dis,which⟩ := record_exact run native
  cases gone with
  | false => exact .inl ⟨⟨o,s,ho,hs,dis⟩,by simpa using which⟩
  | true =>
    refine .inr ⟨?_,by rw [show t' = t by simpa using which]⟩
    rintro ⟨o',s',ho',hs',dis'⟩
    rw [ho] at ho'; cases ho'
    rw [hs] at hs'; cases hs'
    rw [dis] at dis'; cases same dis'

/-- The strongest of some definitions, and the first of those. -/
def best (os : Slice Object) (old : Option (Std.Usize × Std.Usize)) (new : Std.Usize × Std.Usize) : Option (Std.Usize × Std.Usize) :=
  match old with
  | none => some new
  | some old => some (if force os old < force os new then new else old)

open Classical in
/-- The definitions of a name that count, in the order in which Bald meets them. -/
noncomputable def definers (os : Slice Object) (calls : List (Nat × (Std.Usize × Std.Usize))) (id : Nat) : List (Std.Usize × Std.Usize) :=
  (calls.filter fun c => decide (c.1 = id ∧ Counts os c.2)).map (·.2)

theorem filled {os : Slice Object} {calls} : ∀ {t t' : Nat → Option Row} {id : Nat} {start : Option (Std.Usize × Std.Usize)},
    Each (Records os) t calls t' → t id = start.map row → t' id = ((definers os calls id).foldl (best os) start).map row := by
  induction calls with
  | nil => intro t t' id start each h; cases each; simpa [definers] using h
  | cons c calls ih =>
    intro t t' id start each h
    cases each with
    | cons one rest =>
      rcases one with ⟨counts,rfl⟩ | ⟨no,rfl⟩
      · by_cases mine : c.1 = id
        · have : definers os (c::calls) id = c.2 :: definers os calls id := by simp [definers,mine,counts]
          rw [this,List.foldl_cons]
          refine ih rest ?_
          unfold learn
          rw [mine,ite_eq_left rfl,h]
          cases start with
          | none => rfl
          | some old => simp only [Option.map_some,best,force]; split <;> simp [*]
        · have : definers os (c::calls) id = definers os calls id := by simp [definers,mine]
          rw [this]
          exact ih rest (by unfold learn; rw [ite_eq_right (Ne.symm mine)]; exact h)
      · have : definers os (c::calls) id = definers os calls id := by simp [definers,no]
        rw [this]
        exact ih rest h

theorem best_mem {os : Slice Object} {l : List (Std.Usize × Std.Usize)} : ∀ {a}, ∃ w, l.foldl (best os) (some a) = some w ∧ (w = a ∨ w ∈ l) := by
  induction l with
  | nil => intro a; exact ⟨a,rfl,.inl rfl⟩
  | cons b l ih =>
    intro a
    rw [List.foldl_cons]
    simp only [best]
    split
    · obtain ⟨w,e,m⟩ := ih (a := b)
      exact ⟨w,e,.inr (m.elim (fun e => e ▸ List.mem_cons_self ..) (List.mem_cons_of_mem _))⟩
    · obtain ⟨w,e,m⟩ := ih (a := a)
      exact ⟨w,e,m.imp (fun x => x) (List.mem_cons_of_mem _)⟩

/-- Nothing stronger comes later. -/
theorem best_stays {os : Slice Object} {l : List (Std.Usize × Std.Usize)} {a} (no : ∀ d ∈ l, force os d ≤ force os a) :
    l.foldl (best os) (some a) = some a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons]
    simp only [best]
    rw [ite_eq_right (Nat.not_lt.mpr (no b (List.mem_cons_self ..)))]
    exact ih fun d m => no d (List.mem_cons_of_mem _ m)

def Named (os : Slice Object) (z : Str) (r : Std.Usize × Std.Usize) : Prop := ∃ s, symbol? os.val (row r) = some s ∧ s.«name» = z

/-- What the replay and the order of the files say of the definition `c` of a name (`WasmWins.Sim.wins`). -/
structure Wins (os : Slice Object) (z : Str) (definers notes : List (Std.Usize × Std.Usize)) (c : Std.Usize × Std.Usize) : Prop where
  here : c ∈ definers
  others : ∀ d ∈ definers, d ≠ c → force os d = 0
  before : force os c = 0 → c ∈ notes ∨ ∃ rest, definers = c :: rest
  noted : ∀ n ∈ notes, Named os z n → Counts os n → n ∈ definers ∧ (force os c = 0 → n = c)
  /-- Only a definition that the replay noted is compared with others again. -/
  fits : c ∈ notes → ∀ d ∈ definers, ∃ a s, symbol? os.val (row d) = some a ∧ symbol? os.val (row c) = some s ∧ a.kind = s.kind ∧ Typed os s c d

theorem Counts.mine {os : Slice Object} {calls id c} (h : c ∈ definers os calls id) : Counts os c := by
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  have := (List.mem_filter.mp m).2
  simp only [decide_eq_true_eq] at this
  exact this.2

theorem force_of {os : Slice Object} {r s} (h : symbol? os.val (row r) = some s) : force os r = strength s := by simp [force,h]

/-- The notes leave a strong definition alone, and give a weak one its name back. -/
theorem notes_end {os : Slice Object} {ds : List (Std.Usize × Std.Usize)} {c : Std.Usize × Std.Usize} {z : Str} (counts : Counts os c)
    (others : ∀ d ∈ ds, d ≠ c → force os d = 0) (named : Named os z c) {notes : List (Std.Usize × Std.Usize)} :
    ∀ {look look' : Str → Option Row} {w}, Each (KeepsFirst os) look notes look' → look z = some (row w) → w ∈ ds →
      (force os c ≠ 0 → w = c) → (force os c = 0 → c ∈ notes ∨ w = c) →
      (∀ n ∈ notes, Named os z n → Counts os n → n ∈ ds ∧ (force os c = 0 → n = c)) →
      (c ∈ notes → ∀ d ∈ ds, ∃ a s, symbol? os.val (row d) = some a ∧ symbol? os.val (row c) = some s ∧ a.kind = s.kind ∧ Typed os s c d) → look' z = some (row c) := by
  induction notes with
  | nil =>
    intro look look' w keep start _ strong weak _ _
    cases keep
    rw [start]
    by_cases s : force os c = 0
    · rw [(weak s).resolve_left (by simp)]
    · rw [strong s]
  | cons n notes ih =>
    intro look look' w keep start mw strong weak noted fits
    cases keep with
    | @cons _ next _ _ _ one rest =>
    have noted' := fun m h => noted m (List.mem_cons_of_mem _ h)
    have fits' := fun h => fits (List.mem_cons_of_mem n h)
    obtain ⟨o,s,ho,hs,one⟩ := one
    have hn : symbol? os.val (row n) = some s := by simp [symbol?,row,ho,hs]
    by_cases mine : s.«name» = z
    · subst mine
      rcases one with ⟨none_,_⟩ | ⟨w',a,at_,ha,one⟩
      · rw [start] at none_; cases none_
      have : w' = w := by
        rw [start] at at_
        have e := (Option.some.inj at_).symm
        obtain ⟨w1,w2⟩ := w; obtain ⟨v1,v2⟩ := w'
        simp only [row,Prod.mk.injEq] at e
        rw [UScalar.eq_of_val_eq e.1,UScalar.eq_of_val_eq e.2]
      subst this
      rcases one with ⟨takes,rfl⟩ | ⟨no,rfl⟩
      · obtain ⟨mn,wn⟩ := noted n (List.mem_cons_self ..) ⟨s,hn,rfl⟩ ⟨o,s,ho,hs,takes.counts⟩
        refine ih rest (w := n) (by simp) mn (fun f => ?_) (fun f => .inr (wn f)) noted' fits'
        exfalso
        have e := strong f
        subst e
        have := others n mn takes.other.symm
        have := takes.strong
        rw [← force_of ha,← force_of hn] at this
        omega
      · refine ih rest start mw strong (fun f => ?_) noted' fits'
        rcases weak f with m | e
        · rcases List.mem_cons.mp m with e | m
          · right
            by_contra ne
            obtain ⟨a',s',ha',hs',kinds,typed⟩ := fits (e ▸ List.mem_cons_self ..) w' mw
            rw [ha] at ha'; cases ha'
            subst e
            rw [hn] at hs'; cases hs'
            obtain ⟨o',s'',ho',hs'',dis⟩ := counts
            rw [ho] at ho'; cases ho'
            rw [hs] at hs''; cases hs''
            refine no ⟨ne,kinds,?_,dis,typed⟩
            rw [← force_of ha,others w' mw ne]; exact Nat.zero_le _
          · exact .inl m
        · exact .inr e
    · have same_ : next z = look z := by
        rcases one with ⟨_,rfl⟩ | ⟨_,_,_,_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
        · rfl
        · exact ite_eq_right (Ne.symm mine)
        · rfl
      refine ih rest (same_.trans start) mw strong (fun f => (weak f).imp (fun m => ?_) (fun x => x)) noted' fits'
      rcases List.mem_cons.mp m with e | m
      · subst e
        obtain ⟨s',hs',nz⟩ := named
        rw [hn] at hs'; cases hs'; exact absurd nz mine
      · exact m

/-- **Bald picks that definition.** `calls` are those of `record_definition`, in the order of the finished files, and `notes` those of the
replay. -/
theorem winner_right {os : Slice Object} {calls} {t : Nat → Option Row} {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)}
    {id : Nat} {z : Str} {c} (table : Each (Records os) (fun _ => none) calls t) (start : look z = t id) (keep : Each (KeepsFirst os) look notes look')
    (named : Named os z c) (wins : Wins os z (definers os calls id) notes c) : look' z = some (row c) := by
  have t_ := filled (id := id) (start := none) table rfl
  obtain ⟨w,w_,wm⟩ : ∃ w, (definers os calls id).foldl (best os) none = some w ∧ w ∈ definers os calls id := by
    cases d : definers os calls id with
    | nil => have := wins.here; rw [d] at this; cases this
    | cons a l =>
      obtain ⟨w,e,m⟩ := best_mem (os := os) (l := l) (a := a)
      exact ⟨w,e,List.mem_cons.mpr m⟩
  -- A strong one is in the table already.
  have strong : force os c ≠ 0 → w = c := by
    intro s
    obtain ⟨l1,l2,e⟩ := List.append_of_mem wins.here
    rw [e,List.foldl_append,List.foldl_cons] at w_
    have weaker : ∀ d ∈ definers os calls id, force os d ≤ force os c := by
      intro d m
      by_cases h : d = c
      · rw [h]
      · rw [wins.others d m h]; exact Nat.zero_le _
    have mid : best os (l1.foldl (best os) none) c = some c := by
      cases l1 with
      | nil => rfl
      | cons a l =>
        obtain ⟨u,e',m⟩ := best_mem (os := os) (l := l) (a := a)
        change best os (l.foldl (best os) (some a)) c = _
        rw [e']
        simp only [best]
        by_cases h : u = c
        · rw [h]; simp
        · have : u ∈ definers os calls id := by rw [e]; exact List.mem_append_left _ (List.mem_cons.mpr m)
          rw [wins.others u this h,ite_eq_left (by omega)]
    rw [mid,best_stays (fun d m => weaker d (by rw [e]; simp [m]))] at w_
    exact (Option.some.inj w_).symm
  have weak : force os c = 0 → c ∈ notes ∨ w = c := by
    intro s
    refine (wins.before s).imp (fun m => m) fun ⟨rest,e⟩ => ?_
    rw [e,List.foldl_cons] at w_
    change rest.foldl (best os) (some c) = _ at w_
    rw [best_stays (fun d m => ?_)] at w_
    · exact (Option.some.inj w_).symm
    · by_cases h : d = c
      · rw [h]
      · rw [wins.others d (by rw [e]; exact List.mem_cons_of_mem _ m) h]; exact Nat.zero_le _
  exact notes_end (Counts.mine wins.here) wins.others named keep (by rw [start,t_,w_]; rfl) wm strong weak wins.noted wins.fits

#print axioms ordinary_exact
#print axioms record_exact
#print axioms keep_exact
#print axioms winner_right
end WasmWinner
