import PartialLoop
import UnwindComplete
import UnwindEntry

/-! `object_entries` goes through all compact records of an object, and `all_entries` through all objects. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item Boundary boundary_run key)
open UnwindFinish (step_eq)
open UnwindRecord UnwindPerson UnwindEntry
namespace UnwindObject

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- `es` are the entries `rows`, but the end of a function may be missing where another begins. -/
structure Gathers (rows es : List Item) : Prop where
  from_ : ∀ e ∈ es, e ∈ rows
  functions : ∀ e ∈ rows, Boundary e = false → e ∈ es
  there : ∀ e ∈ rows, ∃ f ∈ es, f.func_off.val = e.func_off.val
  few : es.length ≤ rows.length

theorem Gathers.nil : Gathers [] [] := ⟨by simp,by simp,by simp,Nat.le_refl _⟩

/-- `Gathers` of a list whose entries are themselves gathered. -/
theorem Gathers.join {rows es more fs : List Item} (h : Gathers rows es) (k : Gathers more fs) : Gathers (rows ++ more) (es ++ fs) := by
  refine ⟨fun e mem => ?_,fun e mem function => ?_,fun e mem => ?_,by simpa using Nat.add_le_add h.few k.few⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (h.from_ e mem)
    · exact List.mem_append_right _ (k.from_ e mem)
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (h.functions e mem function)
    · exact List.mem_append_right _ (k.functions e mem function)
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨f,mem,is⟩ := h.there e mem; exact ⟨f,List.mem_append_left _ mem,is⟩
    · obtain ⟨f,mem,is⟩ := k.there e mem; exact ⟨f,List.mem_append_right _ mem,is⟩

/-- The end of a function goes if a function starts there. -/
theorem met {es es' : alloc.vec.Vec Item} {next : Option Item} (h : drop_met_end es next = ok es') : es' = es ∨
    ∃ last n, next = some n ∧ es.val = es'.val ++ [last] ∧ last.func_off = n.func_off ∧ Boundary last = true ∧ Boundary n = false := by
  unfold drop_met_end at h
  have deref : es.deref.val = es.val := by simp [alloc.vec.Vec.deref]
  simp only [core.slice.Slice.last,step_eq,bind_ok,deref] at h
  cases last : es.val.getLast? with
  | none => rw [last] at h; exact .inl ((ok.injEq.mp h)).symm
  | some l =>
    rw [last] at h
    cases next with
    | none => exact .inl ((ok.injEq.mp h)).symm
    | some n =>
      simp only at h
      split at h
      · next same =>
        rw [boundary_run,boundary_run] at h
        simp only [step_eq,bind_ok] at h
        cases bl : Boundary l <;> cases bn : Boundary n <;> simp only [bl,bn,Bool.false_eq_true,ite_true,ite_false] at h
        · exact .inl ((ok.injEq.mp h)).symm
        · exact .inl ((ok.injEq.mp h)).symm
        · obtain ⟨⟨o,v⟩,pop,h⟩ := bound h
          simp only [uncurry,ok.injEq] at h
          subst h
          simp only [alloc.vec.Vec.pop,ok.injEq,Prod.mk.injEq] at pop
          refine .inr ⟨l,n,rfl,?_,same,bl,bn⟩
          rw [← pop.2,alloc.vec.Vec.from_val]
          exact (List.dropLast_append_getLast? l last).symm
        · exact .inl ((ok.injEq.mp h)).symm
      · exact .inl ((ok.injEq.mp h)).symm

/-- So the entries stay gathered, once the function's are added. -/
theorem Gathers.next {rows more fs : List Item} {es es' : alloc.vec.Vec Item} (h : Gathers rows es.val) (k : Gathers more fs)
    (dropped : drop_met_end es fs.head? = ok es') : Gathers (rows ++ more) (es'.val ++ fs) := by
  rcases met dropped with rfl | ⟨last,n,first,is,at_,blank,function⟩
  · exact h.join k
  · obtain ⟨rest,rfl⟩ : ∃ rest, fs = n :: rest := by cases fs with | nil => simp at first | cons a r => simp at first; exact ⟨r,by rw [first]⟩
    have j := h.join k
    refine ⟨fun e mem => j.from_ e ?_,fun e mem f => ?_,fun e mem => ?_,by have := j.few; rw [is] at this; simp at this ⊢; omega⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (by rw [is]; exact List.mem_append_left _ mem)
      · exact List.mem_append_right _ mem
    · have := j.functions e mem f
      rw [is,List.append_assoc] at this
      rcases List.mem_append.mp this with mem | mem
      · exact List.mem_append_left _ mem
      · rcases List.mem_append.mp mem with mem | mem
        · rw [List.mem_singleton.mp mem,blank] at f; cases f
        · exact List.mem_append_right _ mem
    · obtain ⟨g,mem,isg⟩ := j.there e mem
      rw [is,List.append_assoc] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨g,List.mem_append_left _ mem,isg⟩
      · rcases List.mem_append.mp mem with mem | mem
        · rw [List.mem_singleton.mp mem,at_] at isg
          exact ⟨n,List.mem_append_right _ List.mem_cons_self,isg⟩
        · exact ⟨g,List.mem_append_right _ mem,isg⟩

/-! ## The records of an object -/

/-- `self` is about the records of section `sec` of object `o`. -/
structure IsFor (self : CuResolver) (inputs : UnwindInfoInputs) (o : Std.Usize) (sec : bald_macho_input.MachoSection) : Prop where
  out_secs : self.out_secs = inputs.out_secs
  placements : self.placements = inputs.placements
  objects : self.objects = inputs.objects
  base : self.base = inputs.base
  index : bald_macho_ids.ObjectId.from_usize_unchecked o = ok self.object_index
  bytes : ∃ m, Slice.index_usize inputs.objects o = ok m ∧ bald_macho_input.MachoObject.section_bytes m sec = ok self.bytes
  relocations : by_offset sec.relocs.deref = ok self.relocations

/-- Record `r.2` of section `r.1` gives an entry and the end after it. -/
def Writes (σ : Type) [Foreign σ] (inputs : UnwindInfoInputs) (o : Std.Usize) (r : bald_macho_input.MachoSection × Nat) (p : Item × Item) : Prop :=
  ∃ self ps ps', IsFor self inputs o r.1 ∧ Wrote σ self inputs (32*r.2) ps ps' p.1 p.2

/-- It gives none. -/
def Drops (inputs : UnwindInfoInputs) (o : Std.Usize) (r : bald_macho_input.MachoSection × Nat) : Prop :=
  ∃ self, IsFor self inputs o r.1 ∧ Skips self inputs (32*r.2)

/-- What `push` returns has the new entry last. -/
theorem pushed {v w : alloc.vec.Vec Item} {e : Item} (h : alloc.vec.Vec.push v e = ok w) : w.val = v.val ++ [e] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h
    rw [← h,alloc.vec.Vec.from_val,List.concat_eq_append]
  · simp at h

/-- What the records `done_` give. -/
structure Walks (σ : Type) [Foreign σ] (inputs : UnwindInfoInputs) (o : Std.Usize) (done_ : List (bald_macho_input.MachoSection × Nat)) (pairs : List (Item × Item)) : Prop where
  from_ : ∀ p ∈ pairs, ∃ r ∈ done_, Writes σ inputs o r p
  all : ∀ r ∈ done_, Drops inputs o r ∨ ∃ p ∈ pairs, Writes σ inputs o r p
  few : pairs.length ≤ done_.length

def flat (pairs : List (Item × Item)) : List Item := pairs.flatMap fun p => [p.1,p.2]

/-- The entries `es` and the end `limit` are what the records `done_` give. -/
def Has (σ : Type) [Foreign σ] (inputs : UnwindInfoInputs) (o : Std.Usize) (done_ : List (bald_macho_input.MachoSection × Nat)) (es : List Item) (limit : Nat) : Prop :=
  ∃ pairs, Walks σ inputs o done_ pairs ∧ Gathers (flat pairs) es ∧ ∀ p ∈ pairs, p.2.func_off.val ≤ limit

theorem max_val (a b : Std.U32) : (core.cmp.impls.OrdU32.max a b).val = max a.val b.val := by
  simp only [core.cmp.impls.OrdU32.max]; split <;> scalar_tac

/-- What the object's records have found of its symbols is right. -/
def Kept (σ : Type) [Foreign σ] (inputs : UnwindInfoInputs) (o : Std.Usize) (ps : bald_macho_input.PointerSymbols) : Prop :=
  ∀ i, bald_macho_ids.ObjectId.from_usize_unchecked o = ok i → ∀ m, inputs.objects.val[UScalar.val i]? = some m → Valid σ m ps

theorem Kept.for_ {self : CuResolver} {inputs : UnwindInfoInputs} {o : Std.Usize} {sec} {ps} (is : IsFor self inputs o sec) : Kept σ inputs o ps ↔
    ∀ m, self.objects.val[UScalar.val self.object_index]? = some m → Valid σ m ps := by
  rw [IsFor.objects (self := self) is]
  exact ⟨fun h => h _ (IsFor.index (self := self) is),fun h i hi => by rw [ok_injective (hi.symm.trans (IsFor.index (self := self) is))]; exact h⟩

theorem add_run {self : CuResolver} {inputs : UnwindInfoInputs} {o at_ : Std.Usize} {sec : bald_macho_input.MachoSection} {k : Nat} {found found' : Found}
    {done_ : List (bald_macho_input.MachoSection × Nat)} (is : IsFor self inputs o sec) (here : at_.val = 32*k) (near : at_.val+32 ≤ Std.Usize.max)
    (frames : found.frames.fdes = inputs.fde_offsets) (valid : Kept σ inputs o found.pointer_symbols) (has : Has σ inputs o done_ found.entries.val found.end_off.val)
    (h : CuResolver.add (σ := σ) self inputs at_ found = ok (.Ok (),found')) :
    found'.frames.fdes = inputs.fde_offsets ∧ Kept σ inputs o found'.pointer_symbols ∧ Has σ inputs o (done_ ++ [(sec,k)]) found'.entries.val found'.end_off.val := by
  obtain ⟨pairs,walks,gathers,below⟩ := has
  unfold CuResolver.add at h
  obtain ⟨⟨r,fr,ps⟩,entry,h⟩ := bound h
  obtain ⟨_,goes,h⟩ := bound h
  rcases continues goes with ⟨r,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h
  obtain ⟨frames',valid',wrote⟩ := entry_run near frames ((Kept.for_ is).mp valid) entry
  have valid' := (Kept.for_ is).mpr valid'
  rw [here] at wrote
  cases r with
  | none =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq,true_and] at h
    subst h
    refine ⟨frames',valid',pairs,⟨fun p mem => ?_,fun r mem => ?_,by have := walks.few; simp; omega⟩,gathers,below⟩
    · obtain ⟨r,mem,w⟩ := walks.from_ p mem
      exact ⟨r,List.mem_append_left _ mem,w⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact walks.all r mem
      · rw [List.mem_singleton.mp mem]; exact .inl ⟨self,is,wrote⟩
  | some a =>
    obtain ⟨e,stop,isa,wrote⟩ := wrote
    have zero : Array.index_usize a 0#usize = ok e := by simp [Array.index_usize,isa]
    have one : Array.index_usize a 1#usize = ok stop := by simp [Array.index_usize,isa]
    simp only [zero,one,lift,step_eq,bind_ok] at h
    obtain ⟨v,dropped,h⟩ := bound h
    obtain ⟨v1,push1,h⟩ := bound h
    obtain ⟨v2,push2,h⟩ := bound h
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq,true_and] at h
    subst h
    have grown : v2.val = v.val ++ [e,stop] := by
      have := pushed push1; have := pushed push2; simp_all
    refine ⟨frames',valid',pairs ++ [(e,stop)],⟨fun p mem => ?_,fun r mem => ?_,by simpa using walks.few⟩,?_,fun p mem => ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨r,mem,w⟩ := walks.from_ p mem
        exact ⟨r,List.mem_append_left _ mem,w⟩
      · rw [List.mem_singleton.mp mem]; exact ⟨(sec,k),by simp,self,_,_,is,wrote⟩
    · rcases List.mem_append.mp mem with mem | mem
      · rcases walks.all r mem with d | ⟨p,mem,w⟩
        · exact .inl d
        · exact .inr ⟨p,List.mem_append_left _ mem,w⟩
      · rw [List.mem_singleton.mp mem]; exact .inr ⟨(e,stop),by simp,self,_,_,is,wrote⟩
    · simp only [grown]
      have : flat (pairs ++ [(e,stop)]) = flat pairs ++ [e,stop] := by simp [flat]
      rw [this]
      exact gathers.next (more := [e,stop]) (fs := [e,stop]) ⟨fun _ h => h,fun _ h _ => h,fun e h => ⟨e,h,rfl⟩,Nat.le_refl _⟩ dropped
    · rw [max_val]
      rcases List.mem_append.mp mem with mem | mem
      · exact Nat.le_trans (below p mem) (Nat.le_max_left _ _)
      · rw [List.mem_singleton.mp mem]; exact Nat.le_max_right _ _

/-- The number of records in a section. -/
def count (sec : bald_macho_input.MachoSection) : Nat := sec.size.val/32

def recordsOf (sec : bald_macho_input.MachoSection) : List (bald_macho_input.MachoSection × Nat) := (List.range (count sec)).map (sec,·)

theorem section_run {inputs : UnwindInfoInputs} {o : Std.Usize} {sec : bald_macho_input.MachoSection} {found found' : Found}
    {done_ : List (bald_macho_input.MachoSection × Nat)}
    (frames : found.frames.fdes = inputs.fde_offsets) (valid : Kept σ inputs o found.pointer_symbols) (has : Has σ inputs o done_ found.entries.val found.end_off.val)
    (h : section_entries (σ := σ) inputs o sec found = ok (.Ok (),found')) :
    found'.frames.fdes = inputs.fde_offsets ∧ Kept σ inputs o found'.pointer_symbols ∧ Has σ inputs o (done_ ++ recordsOf sec) found'.entries.val found'.end_off.val := by
  have record : RECORD = 32#usize := by simp [RECORD]
  unfold section_entries at h
  obtain ⟨relocations,byOffset,h⟩ := bound h
  obtain ⟨index,isIndex,h⟩ := bound h
  obtain ⟨m,isObject,h⟩ := bound h
  obtain ⟨bytes,isBytes,h⟩ := bound h
  obtain ⟨r,try_,h⟩ := bound h
  cases r with
  | Err _ =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    simp at h
  | Ok size =>
  have size_is : size.val = sec.size.val := by
    obtain ⟨r,try',ok_,err_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec sec.size)
    rw [try_,ok.injEq] at try'
    by_cases big : Std.Usize.max < sec.size.val
    · rw [err_ big] at try'; cases try'
    · obtain ⟨w,is,isw⟩ := ok_ (by omega)
      rw [is] at try'; cases try'; exact isw
  obtain ⟨n,div,h⟩ := bound h
  obtain ⟨n',div',isn⟩ := UScalar.div_spec size (y := RECORD) (by rw [record]; decide)
  have isn : n.val = count sec := by
    rw [div,ok.injEq] at div'; rw [div',isn,record,size_is]; rfl
  let self : CuResolver := ⟨inputs.out_secs,inputs.placements,inputs.objects,index,bytes,relocations,inputs.base⟩
  have is : IsFor self inputs o sec := ⟨rfl,rfl,rfl,rfl,isIndex,⟨m,isObject,isBytes⟩,byOffset⟩
  have top : 32*count sec ≤ Std.Usize.max := by
    have : size.val ≤ Std.Usize.max := by scalar_tac
    unfold count; omega
  -- From record `k` on.
  have rounds : ∀ (left k : Nat) (iter : core.ops.range.Range Std.Usize) (at_ : Std.Usize) (found : Found), iter.end.val = count sec → iter.start.val = k →
      count sec-k = left → k ≤ count sec → (k < count sec → at_.val = 32*k) → found.frames.fdes = inputs.fde_offsets → Kept σ inputs o found.pointer_symbols →
      Has σ inputs o (done_ ++ (List.range k).map (sec,·)) found.entries.val found.end_off.val →
      section_entries_loop (σ := σ) inputs iter inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room found relocations
        inputs.out_secs inputs.placements inputs.objects index bytes inputs.base at_ = ok (.Ok (),found') →
      found'.frames.fdes = inputs.fde_offsets ∧ Kept σ inputs o found'.pointer_symbols ∧ Has σ inputs o (done_ ++ recordsOf sec) found'.entries.val found'.end_off.val := by
    intro left
    induction left with
    | zero =>
      intro k iter at_ found last first left le _ frames valid has h
      have none_ := LoopRounds.noNumber iter.start iter.end (by omega)
      unfold section_entries_loop at h
      rw [LoopRounds.last (y := (.Ok (),found)) (by simp only [section_entries_loop.body,none_,step_eq,bind_ok,uncurry])] at h
      simp only [ok.injEq,Prod.mk.injEq,true_and] at h
      subst h
      have : k = count sec := by omega
      subst this
      exact ⟨frames,valid,has⟩
    | succ left ih =>
      intro k iter at_ found last first left le here frames valid has h
      obtain ⟨next,isnext,step⟩ := LoopRounds.number iter.start iter.end (by omega)
      have here := here (by omega)
      have body : ∀ {c}, section_entries_loop.body (σ := σ) inputs inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room relocations
          inputs.out_secs inputs.placements inputs.objects index bytes inputs.base iter found at_ = ok c →
          (∃ found1 at1, CuResolver.add (σ := σ) self inputs at_ found = ok (.Ok (),found1) ∧ (k+1 < count sec → at1.val = 32*(k+1)) ∧ c = .cont (⟨next,iter.end⟩,found1,at1)) ∨
          ∃ e f, c = .done (.Err e,f) := by
        intro c run
        unfold section_entries_loop.body at run
        rw [step] at run
        simp only [step_eq,bind_ok,uncurry] at run
        obtain ⟨⟨r,found1⟩,added,run⟩ := bound run
        obtain ⟨_,goes,run⟩ := bound run
        rcases continues goes with ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
        · obtain ⟨at1,moved,run⟩ := bound run
          simp only [ok.injEq] at run
          refine .inl ⟨found1,at1,added,fun more => ?_,run.symm⟩
          obtain ⟨z,add,wrap,isz⟩ := Straight.plusSize at_ RECORD (by rw [record,here]; simp; omega)
          simp only [add,wrap,lift,ok.injEq] at moved
          rw [← moved,isz,here,record]; simp; omega
        · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq,bind_ok,ok.injEq] at run
          exact .inr ⟨e,found1,run.symm⟩
      rcases round h with run | ⟨⟨iter',found1,at1⟩,run,h⟩
      · rcases body run with ⟨_,_,_,_,no⟩ | ⟨_,_,no⟩ <;> simp at no
      · rcases body run with ⟨_,_,added,moved,is'⟩ | ⟨_,_,no⟩
        · simp only [ControlFlow.cont.injEq,Prod.mk.injEq] at is'
          obtain ⟨rfl,rfl,rfl⟩ := is'
          obtain ⟨frames',valid',has'⟩ := add_run (k := k) is here (by omega) frames valid has added
          exact ih (k+1) ⟨next,iter.end⟩ at1 found1 last (by simp only; omega) (by omega) (by omega) moved frames' valid'
            (by rw [List.range_succ,List.map_append,← List.append_assoc]; exact has') h
        · simp at no
  exact rounds _ 0 _ _ found isn rfl rfl (Nat.zero_le _) (fun _ => rfl) frames valid (by simpa using has) h

/-- Whether a section has compact records. -/
def IsCompact (sec : bald_macho_input.MachoSection) : Prop := bald_macho_input.MachoSection.is_section sec .CompactUnwind = ok true

open Classical in
/-- All compact records of an object. -/
noncomputable def records (m : bald_macho_input.MachoObject) : List (bald_macho_input.MachoSection × Nat) :=
  (m.sections.val.filter fun sec => IsCompact sec).flatMap recordsOf

theorem object_run {inputs : UnwindInfoInputs} {o : Std.Usize} {es : alloc.vec.Vec Item} {limit : Std.U32}
    (h : object_entries (σ := σ) inputs o = ok (.Ok (es,limit))) :
    ∃ m, Slice.index_usize inputs.objects o = ok m ∧ Has σ inputs o (records m) es.val limit.val := by
  classical
  unfold object_entries at h
  obtain ⟨ps,empty,h⟩ := bound h
  obtain ⟨m,isObject,h⟩ := bound h
  refine ⟨m,isObject,?_⟩
  have rounds : ∀ (secs before : List bald_macho_input.MachoSection) (iter : core.slice.iter.Iter bald_macho_input.MachoSection) (found : Found),
      iter.slice.val.drop iter.i = secs → m.sections.val = before ++ secs → found.frames.fdes = inputs.fde_offsets → Kept σ inputs o found.pointer_symbols →
      Has σ inputs o ((before.filter fun sec => IsCompact sec).flatMap recordsOf) found.entries.val found.end_off.val →
      object_entries_loop (σ := σ) inputs iter inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room o found = ok (.Ok (es,limit)) →
      Has σ inputs o (records m) es.val limit.val := by
    intro secs
    induction secs with
    | nil =>
      intro before iter found rest whole frames valid has h
      have none_ := LoopRounds.noItem iter.slice iter.i rest
      unfold object_entries_loop at h
      rw [LoopRounds.last (y := .Ok (found.entries,found.end_off)) (by simp only [object_entries_loop.body,none_,step_eq,bind_ok,uncurry])] at h
      simp only [ok.injEq,core.result.Result.Ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [records,whole,List.append_nil]; exact has
    | cons sec secs ih =>
      intro before iter found rest whole frames valid has h
      obtain ⟨step,rest',_⟩ := LoopRounds.item iter.slice iter.i sec secs rest
      have whole' : m.sections.val = (before ++ [sec]) ++ secs := by simp [whole]
      unfold object_entries_loop at h
      have body : ∀ {c}, object_entries_loop.body (σ := σ) inputs inputs.arch inputs.unwind_sec inputs.base inputs.folds inputs.compressed inputs.room o iter found = ok c →
          (∃ found1, c = .cont (⟨iter.slice,iter.i+1⟩,found1) ∧ ((IsCompact sec ∧ section_entries (σ := σ) inputs o sec found = ok (.Ok (),found1)) ∨
            ¬ IsCompact sec ∧ found1 = found)) ∨ ∃ e, c = .done (.Err e) := by
        intro c run
        unfold object_entries_loop.body at run
        rw [step] at run
        simp only [step_eq,bind_ok,uncurry] at run
        obtain ⟨b,isb,run⟩ := bound run
        cases b with
        | false =>
          simp only [Bool.false_eq_true,ite_false,ok.injEq] at run
          exact .inl ⟨found,run.symm,.inr ⟨by unfold IsCompact; rw [isb]; simp,rfl⟩⟩
        | true =>
          simp only [ite_true] at run
          obtain ⟨⟨r,found1⟩,added,run⟩ := bound run
          obtain ⟨_,goes,run⟩ := bound run
          rcases continues goes with ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
          · simp only [ok.injEq] at run
            exact .inl ⟨found1,run.symm,.inl ⟨isb,added⟩⟩
          · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq,bind_ok,ok.injEq] at run
            exact .inr ⟨e,run.symm⟩
      rcases round h with run | ⟨⟨iter',found1⟩,run,rest_⟩
      · rcases body run with ⟨_,no,_⟩ | ⟨_,no⟩ <;> simp at no
      · rcases body run with ⟨f,is,how⟩ | ⟨_,no⟩
        · simp only [ControlFlow.cont.injEq,Prod.mk.injEq] at is
          obtain ⟨rfl,rfl⟩ := is
          rcases how with ⟨compact,added⟩ | ⟨other,rfl⟩
          · obtain ⟨frames',valid',has'⟩ := section_run frames valid has added
            refine ih (before ++ [sec]) _ found1 rest' whole' frames' valid' ?_ rest_
            rw [List.filter_append,List.flatMap_append]
            simpa [compact] using has'
          · refine ih (before ++ [sec]) ⟨iter.slice,iter.i+1⟩ _ rest' whole' frames valid ?_ rest_
            rw [List.filter_append,List.flatMap_append]
            simpa [other] using has
        · simp at no
  obtain ⟨it,isIt,h⟩ := bound h
  rw [show alloc.vec.IntoIteratorSharedVec.into_iter m.sections = ok ⟨m.sections.deref,0⟩ from rfl,ok.injEq] at isIt
  subst isIt
  refine rounds m.sections.val [] ⟨m.sections.deref,0⟩ _ (by simp [alloc.vec.Vec.deref]) rfl rfl (fun _ _ _ _ => ?_) ⟨[],⟨by simp,by simp,Nat.le_refl _⟩,by simpa [flat,alloc.vec.Vec.new] using Gathers.nil,by simp⟩ h
  obtain rfl : ps = ⟨none,none⟩ := by
    simp only [bald_macho_input.PointerSymbols.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,step_eq,bind_ok,ok.injEq] at empty
    exact empty.symm
  exact ⟨by simp,by simp⟩

/-! ## All objects -/

/-- The objects with their numbers. -/
def Numbered (inputs : UnwindInfoInputs) (o : Std.Usize) (m : bald_macho_input.MachoObject) : Prop := Slice.index_usize inputs.objects o = ok m

theorem calls {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by simp only [bald_par.each,ok.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    obtain ⟨y,one,h⟩ := bound h
    obtain ⟨zs,more,h⟩ := bound h
    simp only [ok.injEq] at h
    subst h
    exact .cons one (calls more)

/-- What `extend` returns has the new entries last. -/
theorem extended {T I J : Type} {into : core.iter.traits.collect.IntoIterator I T J} {v w : alloc.vec.Vec T} {extra : I} {i : J} {xs : List T}
    (start : into.into_iter extra = ok i) (yields : into.iteratorInst.Yields i xs) (run : alloc.vec.Vec.extend into v extra = ok w) :
    w.val = v.val ++ xs := by
  unfold alloc.vec.Vec.extend at run
  obtain ⟨i',start',run⟩ := bound run
  obtain rfl := ok_injective (start.symm.trans start')
  refine PartialLoop.returns (fun s => ∃ rest, into.iteratorInst.Yields s.2 rest ∧ s.1.val ++ rest = v.val ++ xs) (fun w => w.val = v.val ++ xs)
    ?_ ⟨xs,yields,rfl⟩ run
  rintro ⟨u,j⟩ r ⟨rest,more,sum⟩ step
  unfold alloc.vec.Vec.extendStep at step
  cases more with
  | nil stop =>
    simp only [stop,step_eq,bind_ok,uncurry] at step
    obtain rfl := ok_injective step
    simpa using sum
  | @cons _ j' x _ next tail =>
    simp only [next,step_eq,bind_ok,uncurry] at step
    obtain ⟨o,push,step⟩ := bound step
    obtain rfl := ok_injective step
    exact ⟨_,tail,by rw [PartialLoop.pushed _ push]; simpa using sum⟩

/-- What all objects give: each one's entries, in `parts`. -/
structure Everything (σ : Type) [Foreign σ] (inputs : UnwindInfoInputs) (es : List Item) (limit : Nat) : Prop where
  parts : ∃ parts : List (List Item × Nat), parts.length = inputs.objects.val.length ∧ Gathers (parts.flatMap (·.1)) es ∧ (∀ p ∈ parts, p.2 ≤ limit) ∧
    ∀ (i : Nat) (h : i < parts.length), ∃ (o : Std.Usize) (m : bald_macho_input.MachoObject), o.val = i ∧ Slice.index_usize inputs.objects o = ok m ∧
      Has σ inputs o (records m) parts[i].1 parts[i].2

theorem all_run {par : bald_par.Par} {inputs : UnwindInfoInputs} {es : alloc.vec.Vec Item} {limit : Std.U32}
    (h : all_entries (σ := σ) par inputs = ok (.Ok (es,limit))) : Everything σ inputs es.val limit.val := by
  unfold all_entries at h
  obtain ⟨i,isIter,h⟩ := bound h
  obtain ⟨e,isEnum,h⟩ := bound h
  obtain ⟨m,isMap,h⟩ := bound h
  obtain ⟨r,collected,after⟩ := bound h
  obtain ⟨_,goes,after⟩ := bound after
  rcases continues goes with ⟨v,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at after
  rw [show bald_par.Par.iter _ par inputs.objects = ok _ from rfl,ok.injEq] at isIter
  subst isIter
  rw [show rayon.iter.IndexedParallelIterator.enumerate.default _ _ = ok _ from rfl,ok.injEq] at isEnum
  subst isEnum
  rw [show rayon.iter.ParallelIterator.map.default _ _ _ inputs = ok _ from rfl,ok.injEq] at isMap
  subst isMap
  obtain ⟨ys,run,items,places⟩ := ParLaws.numbered_ok inputs.objects.val 0 (by have := inputs.objects.property; omega)
  have each_ := calls (ParLaws.collect_fine (ParLaws.gives_enumerate (ParLaws.gives_iter par inputs.objects) run) _ inputs collected)
  -- Each part is what its object gives.
  have part : ∀ (i : Nat) (hi : i < v.val.length), ∃ (o : Std.Usize) (m : bald_macho_input.MachoObject), o.val = i ∧
      Slice.index_usize inputs.objects o = ok m ∧ Has σ inputs o (records m) v.val[i].1.val v.val[i].2.val := by
    intro i hi
    have len := each_.length_eq
    rw [List.length_map] at len
    have hy : i < ys.length := by omega
    have one := List.forall₂_iff_get.mp each_ |>.2 i hy (by rw [List.length_map]; exact hi)
    simp only [List.get_eq_getElem,List.getElem_map] at one
    have number : ys[i].1.val = i := by
      have := congrArg (·[i]?) places
      simp only [List.getElem?_map,List.getElem?_eq_getElem hy,Option.map_some] at this
      have few : i < inputs.objects.val.length := by
        have := congrArg List.length items; rw [List.length_map] at this; omega
      rw [List.getElem?_range' few] at this
      simpa using this
    have object_ : object_entries (σ := σ) inputs ys[i].1 = ok (.Ok (v.val[i].1,v.val[i].2)) := one
    obtain ⟨m,at_,has⟩ := object_run object_
    exact ⟨_,m,number,at_,has⟩
  dsimp only at after
  obtain ⟨it,_,after⟩ := bound after
  obtain ⟨n,_,after⟩ := bound after
  obtain ⟨it',isIt',after⟩ := bound after
  obtain rfl := ok_injective isIt'
  obtain ⟨⟨all,last⟩,joined,after⟩ := bound after
  simp only [uncurry,ok.injEq,core.result.Result.Ok.injEq,Prod.mk.injEq] at after
  obtain ⟨rfl,rfl⟩ := after
  have rounds : ∀ (left : List (alloc.vec.Vec Item × Std.U32)) (rows : List Item) (w : alloc.vec.Vec (alloc.vec.Vec Item × Std.U32)) (es0 : alloc.vec.Vec Item) (limit0 : Std.U32),
      w.val = left → Gathers rows es0.val → all_entries_loop1 w es0 limit0 = ok (all,last) →
      Gathers (rows ++ left.flatMap (·.1.val)) all.val ∧ limit0.val ≤ last.val ∧ ∀ p ∈ left, p.2.val ≤ last.val := by
    intro left
    induction left with
    | nil =>
      intro rows w es0 limit0 is gathers h
      have next : alloc.vec.into_iter.IteratorIntoIter.next w = ok (none,w) := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next; split
        · rfl
        · next e => rw [is] at e; simp at e
      unfold all_entries_loop1 at h
      rw [LoopRounds.last (y := (es0,limit0)) (by
        dsimp only [all_entries_loop1.body]; simp only [next,step_eq,bind_ok,uncurry]; exact bind_ok _ _)] at h
      simp only [ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by simpa using gathers,Nat.le_refl _,by simp⟩
    | cons p left ih =>
      intro rows w es0 limit0 is gathers h
      obtain ⟨w',next,isw⟩ : ∃ w', alloc.vec.into_iter.IteratorIntoIter.next w = ok (some p,w') ∧ w'.val = left := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next; split
        · next e => rw [is] at e; simp at e
        · next hd tl e =>
          rw [is] at e; obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩
      unfold all_entries_loop1 at h
      rcases round h with run | ⟨⟨w1,es1,limit1⟩,run,more⟩
      · simp only [all_entries_loop1.body,next,step_eq,bind_ok,uncurry,lift] at run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        simp at run
      · simp only [all_entries_loop1.body,next,step_eq,bind_ok,uncurry,lift] at run
        obtain ⟨o,first,run⟩ := bound run
        obtain ⟨es2,dropped,run⟩ := bound run
        obtain ⟨es3,joined_,run⟩ := bound run
        simp only [ok.injEq,ControlFlow.cont.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl,rfl⟩ := run
        have firsts : o = p.1.val.head? := by
          simp only [core.slice.Slice.first,ok.injEq] at first
          rw [← first]; simp [alloc.vec.Vec.deref]
        rw [firsts] at dropped
        have grown := extended (i := p.1) rfl (core.iter.traits.iterator.Iterator.Yields.ofVec p.1) joined_
        obtain ⟨g,le,below⟩ := ih (rows ++ p.1.val) _ es3 _ isw (by
          rw [grown]
          exact gathers.next (more := p.1.val) (fs := p.1.val) ⟨fun _ h => h,fun _ h _ => h,fun e h => ⟨e,h,rfl⟩,Nat.le_refl _⟩ dropped) more
        rw [max_val] at le
        refine ⟨by simpa [List.append_assoc] using g,by omega,fun q mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · exact below q mem
  obtain ⟨gathers,_,below⟩ := rounds v.val [] v _ _ rfl (by simpa [alloc.vec.Vec.with_capacity] using Gathers.nil) joined
  have len : v.val.length = inputs.objects.val.length := by
    have := each_.length_eq; have := congrArg List.length items; simp only [List.length_map] at *; omega
  refine ⟨⟨v.val.map fun p => (p.1.val,p.2.val),by simpa using len,?_,fun p mem => ?_,fun i hi => ?_⟩⟩
  · simpa [List.flatMap_map] using gathers
  · obtain ⟨q,inside,rfl⟩ := List.mem_map.mp mem; exact below q inside
  · simpa using part i (by simpa using hi)

#print axioms add_run
#print axioms object_run
#print axioms all_run
end UnwindObject
