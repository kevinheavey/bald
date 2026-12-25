import TraceTable
import IteratorStream

/-! Bald keeps the same rows of a table for stack traces as the claim: those of live functions. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable IteratorStream
open SystemLink (Machine)
namespace TraceKeep
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

abbrev Relas := bald_reloc_records.iter.Iter
abbrev Rela := bald_elf_abi.Rela

/-- The iterator still has these relocations. -/
def Left (it : Relas) (rs : List Rela) : Prop := Reads bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next it rs

/-- A search leaves what follows its find. -/
theorem find_left {it : Relas} {rs : List Rela} (left : Left it rs) (site : Std.U64) :
    ∃ j, core.iter.traits.iterator.Iterator.find.default bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela
        keep.closure.Insts.CoreOpsFunctionFnMutTupleShared7RelaBool it site = ok (rs.find? (fun q => decide (site.val ≤ q.r_offset.val)),j) ∧
      ∀ q, rs.find? (fun q => decide (site.val ≤ q.r_offset.val)) = some q → ∃ before after, rs = before++q::after ∧ (∀ p ∈ before, p.r_offset.val < site.val) ∧ Left j after := by
  induction left with
  | @nil i j stop =>
    refine ⟨j,?_,by simp⟩
    unfold core.iter.traits.iterator.Iterator.find.default
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step rest ih =>
    have first : keep.closure.Insts.CoreOpsFunctionFnMutTupleShared7RelaBool.call_mut site x = ok (decide (site.val ≤ x.r_offset.val),site) := by
      unfold keep.closure.Insts.CoreOpsFunctionFnMutTupleShared7RelaBool.call_mut
      congr 2
    by_cases yes : site.val ≤ x.r_offset.val
    · refine ⟨j,?_,?_⟩
      · unfold core.iter.traits.iterator.Iterator.find.default
        rw [loop.eq_def]
        simp [step,first,yes]
      · intro q is
        simp only [List.find?_cons,yes,decide_true,Option.some.injEq] at is
        subst is
        exact ⟨[],xs,rfl,by simp,rest⟩
    · obtain ⟨k,found,after⟩ := ih
      refine ⟨k,?_,?_⟩
      · unfold core.iter.traits.iterator.Iterator.find.default
        rw [loop.eq_def]
        simp [step,first,yes]
        exact found
      · intro q is
        simp only [List.find?_cons,yes,decide_false] at is
        obtain ⟨before,behind,split_,low,l⟩ := after q is
        exact ⟨x::before,behind,by rw [split_]; rfl,by simpa using ⟨by omega,low⟩,l⟩

/-- What the claim does with a row. -/
def one (m : Machine) (file index version : Nat) (f : SystemLink.ObjectFile) (live : Nat → Bool) (r : SystemLink.Traces.Row) : CoreLink.Result (Option SystemLink.Traces.Kept) := do
  let some q := f.sections[index]!.relocs.find? (·.offset == r.site) | throw s!"{f.path}: a row for stack traces has no function"
  if q.code == 0 then return none
  CoreLink.require (some q.code == SystemLink.Traces.code m version && q.less.isNone) s!"{f.path}: unsupported relocation in .sframe"
  let stays := match f.symbols[q.symbol]!.location with
    | .inside n => live n
    | _ => false
  return if stays then some ⟨file,index,r,q.symbol,q.addend⟩ else none

theorem keep_is {m : Machine} {file index : Nat} {f : SystemLink.ObjectFile} {live : Nat → Bool} {t : SystemLink.Traces.Table} :
    SystemLink.Traces.keep m file index f live t = (do let rows ← t.rows.mapM (one m file index t.version f live); return rows.filterMap id) := rfl

/-- Bald and the claim look at the same relocations and symbols of an object. -/
structure Same (m : Machine) (version : Nat) (object : bald_input_types.ObjectFile) (placements : Slice bald_layout_placement.Placement) (relocation : Std.U32)
    (f : SystemLink.ObjectFile) (index : Nat) (live : Nat → Bool) (all : List Rela) : Prop where
  code : SystemLink.Traces.code m version = some relocation.val
  found : ∀ (site : Nat) q kind, all.find? (fun q => decide (q.r_offset.val = site)) = some q → bald_elf_abi.Rela.rtype q = ok kind →
    ∃ p, f.sections[index]!.relocs.find? (·.offset == site) = some p ∧ p.code = kind.val ∧ p.less = none ∧
      ∀ s, bald_elf_abi.Rela.sym q = ok s → p.symbol = s.val ∧ p.addend = q.r_addend.val
  stays : ∀ s b, is_live object placements s = ok b → b = match f.symbols[s.val]!.location with
    | .inside n => live n
    | _ => false

/-- A row that Bald keeps. -/
structure Holds (front file index : Nat) (own : bald_input_types.InputSectionId) (f : Fde) (k : SystemLink.Traces.Kept) : Prop where
  fits : Fits front f k.row
  symbol : k.symbol = f.sym.val
  addend : k.addend = f.addend.val
  file : k.file = file
  index : k.section_ = index
  own : f.section = own

theorem size64 (a : Std.Usize) : (UScalar.cast .U64 a).val = a.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.bv.isLt (Nat.pow_le_pow_right (by decide) ?_))
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]

/-- One round over the rows of a table. -/
theorem keep_round {m : Machine} {version front fileId index : Nat} {object placements relocation} {f : SystemLink.ObjectFile} {live : Nat → Bool} {all : List Rela}
    (same : Same m version object placements relocation f index live all) {own : bald_input_types.InputSectionId}
    {x : Fde} {it : alloc.vec.into_iter.IntoIter Fde} {xs : List Fde} (next : it.val = x::xs) {w : SystemLink.Traces.Row} (fits : Fits front x w)
    {relas : Relas} {before rs : List Rela} (left : Left relas rs) (whole : all = before++rs) (low : ∀ p ∈ before, p.r_offset.val < x.at.val)
    {kept : alloc.vec.Vec Fde} {c} (ran : keep_loop.body object own placements relocation it relas kept = ok c) :
    (∃ e a b, c = .done (.Err e,a,b)) ∨ ∃ it' relas' kept' before' rs' new k, c = .cont (it',relas',kept') ∧ it'.val = xs ∧ Left relas' rs' ∧ all = before'++rs' ∧
      (∀ p ∈ before', p.r_offset.val < x.at.val+1) ∧ kept'.val = kept.val++new ∧ one m fileId index version f live w = .ok k ∧
      List.Forall₂ (Holds front fileId index own) new k.toList := by
  unfold keep_loop.body at ran
  have step : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x,it') ∧ it'.val = xs := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rename_i none_; rw [next] at none_; cases none_
    · rename_i hd tl some_
      rw [next] at some_; cases some_
      exact ⟨_,rfl,by simp⟩
  obtain ⟨it',step,rest_⟩ := step
  replace ran := peel step ran
  replace ran := peel (m := lift _) rfl ran
  have site := size64 x.at
  obtain ⟨j,found,after⟩ := find_left left (UScalar.cast .U64 x.at)
  replace ran := peel found ran
  obtain ⟨o,filtered,rest⟩ := bound ran
  clear ran; rename' rest => ran
  cases o with
  | none =>
    obtain ⟨e,_,ran⟩ := bound ran
    exact .inl ⟨e,_,_,(ok_inj ran).symm⟩
  | some q =>
  have both : rs.find? (fun q => decide ((UScalar.cast .U64 x.at).val ≤ q.r_offset.val)) = some q ∧ q.r_offset.val = x.at.val := by
    cases h : rs.find? (fun q => decide ((UScalar.cast .U64 x.at).val ≤ q.r_offset.val)) with
    | none => rw [h] at filtered; simp [core.option.Option.filter] at filtered
    | some p =>
      rw [h] at filtered
      by_cases e : p.r_offset = UScalar.cast .U64 x.at
      · simp [core.option.Option.filter,keep.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7RelaBool.call_once,e] at filtered
        subst filtered; exact ⟨rfl,by rw [e,site]⟩
      · simp [core.option.Option.filter,keep.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7RelaBool.call_once,e] at filtered
  obtain ⟨is,at_⟩ := both
  obtain ⟨middle,behind,split_,small,left'⟩ := after q is
  have first : all.find? (fun q => decide (q.r_offset.val = x.at.val)) = some q := by
    rw [whole,split_,List.find?_append,List.find?_eq_none.mpr (by intro p mem; have := low p mem; simp; omega),Option.none_or,
      List.find?_append,List.find?_eq_none.mpr (by intro p mem; have := small p mem; simp; omega),Option.none_or]
    simp [at_]
  have parts : all = (before++middle++[q])++behind := by rw [whole,split_]; simp
  have low' : ∀ p ∈ before++middle++[q], p.r_offset.val < x.at.val+1 := by
    intro p mem
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with (mem | mem) | rfl
    · have := low p mem; omega
    · have := small p mem; omega
    · omega
  obtain ⟨kind,typed,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨p,claims,coded,less,named⟩ := same.found x.at.val q kind first typed
  have claims : f.sections[index]!.relocs.find? (·.offset == w.site) = some p := by rw [fits.site]; exact claims
  split at ran
  · rename_i zero
    refine .inr ⟨it',j,kept,_,behind,[],none,(ok_inj ran).symm,rest_,left',parts,low',by simp,?_,.nil⟩
    have zero : p.code = 0 := by rw [coded,zero]; rfl
    simp [one,claims,zero]; rfl
  rename_i some_
  have some_ : p.code ≠ 0 := by rw [coded]; intro no; exact some_ (UScalar.eq_of_val_eq no)
  split at ran
  · obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨e,_,ran⟩ := bound ran
    exact .inl ⟨e,_,_,(ok_inj ran).symm⟩
  rename_i right
  have right : kind = relocation := UScalar.eq_of_val_eq (by simpa using right)
  obtain ⟨s,sym,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨b,lives,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨isSym,isAdd⟩ := named s sym
  have verdict := same.stays s b lives
  have answer : one m fileId index version f live w = .ok (if b then some ⟨fileId,index,w,s.val,q.r_addend.val⟩ else none) := by
    unfold one
    simp only [claims]
    rw [verdict,← isSym,← isAdd]
    have nonzero : relocation.val ≠ 0 := by rw [← right,← coded]; exact some_
    simp [nonzero,same.code,coded,right,less,CoreLink.require]
  split at ran
  · rename_i yes
    obtain ⟨kept',push,ran⟩ := bound ran
    refine .inr ⟨it',j,kept',_,behind,_,_,(ok_inj ran).symm,rest_,left',parts,low',pushed push,answer,?_⟩
    rw [ite_eq_left yes]
    exact .cons ⟨⟨fits.site,fits.count,fits.first,fits.length⟩,rfl,rfl,rfl,rfl,rfl⟩ .nil
  · rename_i no
    refine .inr ⟨it',j,kept,_,behind,[],_,(ok_inj ran).symm,rest_,left',parts,low',by simp,answer,?_⟩
    rw [ite_eq_right no]
    exact .nil

theorem loop_ok {m : Machine} {version front fileId index : Nat} {object placements relocation} {f : SystemLink.ObjectFile} {live : Nat → Bool} {all : List Rela}
    (same : Same m version object placements relocation f index live all) {own : bald_input_types.InputSectionId} {relas' : Relas} {kept' : alloc.vec.Vec Fde} :
    ∀ (xs : List Fde) (ws : List SystemLink.Traces.Row) (it : alloc.vec.into_iter.IntoIter Fde) (relas : Relas) (kept : alloc.vec.Vec Fde) (before rs : List Rela) (low : Nat),
      it.val = xs → List.Forall₂ (Fits front) xs ws → Left relas rs → all = before++rs → (∀ p ∈ before, p.r_offset.val < low) → (∀ x ∈ xs, low ≤ x.at.val) →
      xs.Pairwise (·.at.val < ·.at.val) →
      loop (fun (x : alloc.vec.into_iter.IntoIter Fde × Relas × alloc.vec.Vec Fde) => keep_loop.body object own placements relocation x.1 x.2.1 x.2.2) (it,relas,kept) = ok (.Ok (),relas',kept') →
      ∃ before' rs' new ks, Left relas' rs' ∧ all = before'++rs' ∧ (∀ b, low ≤ b → (∀ x ∈ xs, x.at.val < b) → ∀ p ∈ before', p.r_offset.val < b) ∧
        kept'.val = kept.val++new ∧ ws.mapM (one m fileId index version f live) = .ok ks ∧ List.Forall₂ (Holds front fileId index own) new (ks.filterMap id) := by
  intro xs
  induction xs with
  | nil =>
    intro ws it relas kept before rs low none_ fits left whole small _ _ ran
    cases fits
    have body : keep_loop.body object own placements relocation it relas kept = ok (.done (.Ok (),relas,kept)) := by
      unfold keep_loop.body
      have step : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next
        split
        · rfl
        · rename_i hd tl some_; rw [none_] at some_; cases some_
      rw [step,bind_ok]; rfl
    rw [LoopRounds.last body] at ran
    cases ok_inj ran
    exact ⟨before,rs,[],[],left,whole,fun b le _ p mem => Nat.lt_of_lt_of_le (small p mem) le,by simp,rfl,.nil⟩
  | cons x xs ih =>
    intro ws it relas kept before rs low some_ fits left whole small above order ran
    cases fits with
    | @cons _ w _ ws fit fits =>
    have small' : ∀ p ∈ before, p.r_offset.val < x.at.val := fun p mem => Nat.lt_of_lt_of_le (small p mem) (above x List.mem_cons_self)
    rcases round ran with body | ⟨⟨it2,relas2,kept2⟩,body,rest⟩ <;>
      rcases keep_round (fileId := fileId) same some_ fit left whole small' body with ⟨_,_,_,no⟩ | ⟨it3,relas3,kept3,before3,rs3,new,k,is,left3,l3,whole3,low3,grown,answer,holds⟩
    · cases no
    · cases is
    · cases no
    cases is
    have later := List.pairwise_cons.mp order
    obtain ⟨before',rs',new',ks,a1,a2,a3,a4,a5,a6⟩ := ih ws it2 relas2 kept2 before3 rs3 (x.at.val+1) left3 fits l3 whole3 low3 (fun y mem => later.1 y mem) later.2 rest
    refine ⟨before',rs',new++new',k::ks,a1,a2,?_,by rw [a4,grown,List.append_assoc],?_,?_⟩
    · intro b le all_ p mem
      exact a3 b (all_ x List.mem_cons_self) (fun y own => all_ y (List.mem_cons_of_mem _ own)) p mem
    · rw [List.mapM_cons,answer,a5]; rfl
    · cases k with
      | none => cases holds; simpa using a6
      | some k =>
        cases holds with
        | cons h t => cases t; simpa using List.Forall₂.cons h a6

/-- Bald keeps what the claim keeps of a table. -/
theorem keep_ok {m : Machine} {version front fileId index : Nat} {object placements relocation} {f : SystemLink.ObjectFile} {live : Nat → Bool} {all : List Rela}
    (same : Same m version object placements relocation f index live all) {own : bald_input_types.InputSectionId} {relas relas' : Relas} {rows kept kept' : alloc.vec.Vec Fde}
    {t : SystemLink.Traces.Table} (kind : t.version = version) {before rs : List Rela} {low : Nat} (fits : List.Forall₂ (Fits front) rows.val t.rows) (left : Left relas rs)
    (whole : all = before++rs) (small : ∀ p ∈ before, p.r_offset.val < low) (above : ∀ x ∈ rows.val, low ≤ x.at.val) (order : rows.val.Pairwise (·.at.val < ·.at.val))
    (ran : keep object own placements relocation relas rows kept = ok (.Ok (),relas',kept')) :
    ∃ before' rs' new ks, Left relas' rs' ∧ all = before'++rs' ∧ (∀ b, low ≤ b → (∀ x ∈ rows.val, x.at.val < b) → ∀ p ∈ before', p.r_offset.val < b) ∧
      kept'.val = kept.val++new ∧ SystemLink.Traces.keep m fileId index f live t = .ok ks ∧ List.Forall₂ (Holds front fileId index own) new ks := by
  unfold keep keep_loop at ran
  obtain ⟨it,is,ran⟩ := bound ran
  obtain rfl : rows = it := ok_inj is
  obtain ⟨before',rs',new,ks,a1,a2,a3,a4,a5,a6⟩ := loop_ok same _ _ rows relas kept before rs low rfl fits left whole small above order ran
  exact ⟨before',rs',new,_,a1,a2,a3,a4,by rw [keep_is,kind,a5]; rfl,a6⟩

#print axioms keep_round
#print axioms keep_ok
end TraceKeep
