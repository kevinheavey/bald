import MachoChainedSteps

/-! The chain of a page: its words and links are the reference's `chain`. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (Write apart apart_tail le le_length put putAll)
open MachoLink.Tables.Chain (Slot Format chain link)
open MachoStore (whole)
namespace bald_macho_chained.MachoChainedPages
open MachoOctets (step)
open MachoChainedWords (slot)
open MachoChainedSteps (stride)
set_option linter.unusedSimpArgs false

local notation "Fixup" => bald_macho_chain_encoding.Fixup
local notation "Record" => bald_macho_chain_encoding.ImportRecordId
local notation "Span" => bald_macho_chain_encoding.SegmentSpan

/-- A fixup's position in the file. -/
def place (span : Span) (f : Fixup) : Nat := f.offset.val - span.offset.val + span.file_offset.val

/-- The fixups as the reference sees them: positions and contents. -/
def pointers (absolute arm : Bool) (base : Std.U64) (span : Span) : List Fixup → List (Option Record) → List (Nat × Slot)
  | [], _ => []
  | f :: fs, rs => (place span f,slot absolute arm base f rs.head?.join) :: pointers absolute arm base span fs rs.tail

/-- What the caller ensures: the fixups are in the segment and in order,
records have numbers below 2^24, and only arm64e has authentication. -/
structure Ready (arm : Bool) (span : Span) (fixups : List Fixup) (records : List (Option Record)) : Prop where
  inside : ∀ f ∈ fixups, span.offset.val ≤ f.offset.val
  order : fixups.Pairwise fun f g => f.offset.val ≤ g.offset.val
  alone : arm = false → ∀ f ∈ fixups, f.auth = none
  few : ∀ r, some r ∈ records → r.val < 2 ^ 24

theorem apart_append {size : Nat} : ∀ {a b : List Write}, apart size a → apart size b →
    (∀ x ∈ a, ∀ y ∈ b, x.position+x.bytes.length ≤ y.position) → apart size (a++b)
  | [], _, _, hb, _ => hb
  | [x], [], ha, _, _ => ha
  | [x], y :: b, _, hb, far => by
    simp only [List.cons_append,List.nil_append,apart,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨far x (by simp) y (by simp),hb⟩
  | x :: z :: a, b, ha, hb, far => by
    simp only [List.cons_append,apart,Bool.and_eq_true,decide_eq_true_eq] at ha ⊢
    exact ⟨ha.1,apart_append (a := z :: a) ha.2 hb fun w hw => far w (by simp [List.mem_cons.mp hw])⟩

private theorem got {α} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  rfl

/-- One turn of the loop. -/
private theorem round {absolute arm : Bool} {span : Span} {fixups : Slice Fixup} {records : Slice (Option Record)}
    {left base start : Std.U64} {image : Slice Std.U8} {k : Std.Usize} {r} (less : k.val < fixups.val.length)
    (run : pages.chain_page_loop.body absolute span fixups records left arm base start image k = ok r) :
    (∃ e i, r = .done (.Err e,i)) ∨ ∃ n w image₁ k₁,
      pages.strides (fixups.val[k.val]).offset fixups.val[k.val+1]? start left arm = ok (.Ok n) ∧
      pages.word absolute fixups.val[k.val] records.val[k.val]?.join n arm base = ok (.Ok w) ∧
      pages.store image span (fixups.val[k.val]).offset w = ok (.Ok (),image₁) ∧ k₁.val = k.val+1 ∧
      r = if n.val = 0 then .done (.Ok k₁,image₁) else .cont (image₁,k₁) := by
  have top : fixups.val.length ≤ Std.Usize.max := fixups.property
  obtain ⟨k₁,add,wadd,hk⟩ := Straight.plusSize k 1#usize (by change k.val + 1 ≤ _; omega)
  have hk : k₁.val = k.val+1 := hk
  obtain ⟨f,at_,rfl⟩ := Straight.result (Slice.index_usize_spec fixups k less)
  unfold pages.chain_page_loop.body at run
  simp only [at_,add,wadd,got,lift,bind_ok,hk] at run
  obtain ⟨a,h1,run⟩ := step run
  cases a with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
    exact .inl ⟨_,_,run.symm⟩
  | Ok n =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    have record : (match records.val[k.val]? with | none => ok none | some r => ok r : Result (Option Record)) =
        ok records.val[k.val]?.join := by cases records.val[k.val]? <;> rfl
    replace run := (Straight.pass record _).symm.trans run
    obtain ⟨a,h2,run⟩ := step run
    cases a with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
      exact .inl ⟨_,_,run.symm⟩
    | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨⟨a,image₁⟩,h3,run⟩ := step run
      cases a with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
        exact .inl ⟨_,_,run.symm⟩
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry_apply_pair,bind_ok] at run
        refine .inr ⟨n,w,image₁,k₁,h1,h2,h3,hk,?_⟩
        have zero : n = 0#u64 ↔ n.val = 0 := by scalar_tac
        simp only [zero] at run
        split at run <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact (by simpa using run.symm)

/-- What a page's chain is: the fixups `here` from `k` to `k'`, up to the
page's end, with the reference's words. -/
def Chained (fmt : Format) (limit : Nat) (point : Nat → List (Nat × Slot)) (first : Nat) (k k' : Nat)
    (image image' : Slice Std.U8) : Prop :=
  ∃ s here words, point k = (first,s) :: here ++ point k' ∧ k < k' ∧ (∀ x ∈ (first,s) :: here, x.1 < limit) ∧
    (∀ x ∈ (point k').head?, limit ≤ x.1) ∧ chain fmt limit ((first,s) :: here) = .ok words ∧
    apart image.val.length words ∧ (∀ w ∈ words, first ≤ w.position ∧ w.position+w.bytes.length ≤ limit) ∧
    whole image' = putAll (whole image) words

theorem page {absolute arm : Bool} {span : Span} {fixups : Slice Fixup} {records : Slice (Option Record)}
    {left base start : Std.U64} {fmt : Format} (ready : Ready arm span fixups.val records.val)
    (is : fmt.arm64e = arm) (by_ : fmt.stride = stride arm) (small : left.val < 2 ^ 63)
    (begins : span.offset.val ≤ start.val) :
    ∀ (m : Nat) (k k' : Std.Usize) (image image' : Slice Std.U8) (less : k.val < fixups.val.length),
      fixups.val.length - k.val = m → start.val ≤ (fixups.val[k.val]).offset.val →
      (fixups.val[k.val]).offset.val - start.val < left.val →
      pages.chain_page_loop absolute image span fixups records k left arm base start = ok (.Ok k',image') →
      Chained fmt (start.val - span.offset.val + span.file_offset.val + left.val)
        (fun i => pointers absolute arm base span (fixups.val.drop i) (records.val.drop i))
        (place span fixups.val[k.val]) k.val k'.val image image' := by
  intro m
  induction m with
  | zero => intro k _ _ _ less e; omega
  | succ m ih =>
    intro k k' image image' less e after inside run
    have mem : fixups.val[k.val] ∈ fixups.val := List.getElem_mem less
    have now : pointers absolute arm base span (fixups.val.drop k.val) (records.val.drop k.val) =
        (place span fixups.val[k.val],slot absolute arm base fixups.val[k.val] records.val[k.val]?.join) ::
          pointers absolute arm base span (fixups.val.drop (k.val+1)) (records.val.drop (k.val+1)) := by
      rw [List.drop_eq_getElem_cons less,pointers,List.head?_drop,List.tail_drop]
    have up : ∀ g ∈ fixups.val[k.val+1]?, (fixups.val[k.val]).offset.val ≤ g.offset.val := by
      intro g hg
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hg
      exact List.pairwise_iff_getElem.mp ready.order _ _ less h (by omega)
    rw [pages.chain_page_loop,loop.eq_def] at run
    obtain ⟨r,turn,run⟩ := step run
    rcases round less turn with ⟨err,i,rfl⟩ | ⟨n,w,image₁,k₁,h1,h2,h3,hk,rfl⟩
    · simp at run
    obtain ⟨fits,follows⟩ := MachoChainedSteps.strides after inside small up h1
    have made := MachoChainedWords.word (fun h => ready.alone h _ mem)
      (fun r hr => ready.few r (by
        cases h : records.val[k.val]? with
        | none => simp [h] at hr
        | some q => simp [h] at hr; subst hr; exact List.mem_of_getElem? h)) h2
    obtain ⟨len,room,stored⟩ := MachoChainedSteps.store (ready.inside _ mem) h3
    have low := ready.inside _ mem
    have one : (le 8 w.val).length = 8 := le_length ..
    rcases follows with ⟨zero,far⟩ | ⟨g,hg,near,long,whole_,hn,nonzero⟩
    · simp only [zero,ite_true,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨_,[],[⟨place span fixups.val[k.val],le 8 w.val⟩],by rw [hk]; exact now,by omega,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        obtain rfl := List.mem_singleton.mp hx
        simp only [place]; omega
      · intro x hx
        simp only [hk] at hx
        by_cases last : k.val+1 < fixups.val.length
        · rw [List.drop_eq_getElem_cons last,pointers] at hx
          simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx
          subst hx
          have := far _ (List.getElem?_eq_getElem last)
          have := up _ (List.getElem?_eq_getElem last)
          simp only [place]; omega
        · rw [List.drop_eq_nil_of_le (by omega)] at hx; simp [pointers] at hx
      · rw [zero] at made
        simp only [chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq,link,is]
        exact ⟨(),by simp only [place]; omega,_,rfl,_,made,_,rfl,rfl⟩
      · simp only [apart,decide_eq_true_eq,one,place]; exact room
      · intro x hx
        obtain rfl := List.mem_singleton.mp hx
        simp only [one,place]; omega
      · simp only [stored,putAll,List.foldl_cons,List.foldl_nil,place]
    · obtain ⟨next,rfl⟩ := List.getElem?_eq_some_iff.mp hg
      simp only [nonzero,ite_false] at run
      change pages.chain_page_loop absolute image₁ span fixups records k₁ left arm base start = _ at run
      have less' : k₁.val < fixups.val.length := by omega
      have same : fixups.val[k₁.val] = fixups.val[k.val+1] := by simp only [hk]
      obtain ⟨s,here,words,split_,lt,lim,head,linked,ap,within,stored'⟩ :=
        ih k₁ k' image₁ image' less' (by omega) (by rw [same]; omega) (by rw [same]; exact near) run
      rw [same] at split_ lim linked within
      simp only [hk] at split_ lt
      have q : place span fixups.val[k.val+1] - place span fixups.val[k.val] =
          (fixups.val[k.val+1]).offset.val - (fixups.val[k.val]).offset.val := by simp only [place]; omega
      have far : place span fixups.val[k.val] + 8 ≤ place span fixups.val[k.val+1] := by simp only [place]; omega
      have edge := lim _ (List.mem_cons_self ..)
      simp only at edge
      refine ⟨slot absolute arm base fixups.val[k.val] records.val[k.val]?.join,(place span fixups.val[k.val+1],s) :: here,⟨place span fixups.val[k.val],le 8 w.val⟩ :: words,?_,by omega,?_,head,?_,?_,?_,?_⟩
      · simp only [now,split_,List.cons_append]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only; omega
        · exact lim x hx
      · rw [hn] at made
        rw [chain]
        simp only [CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq,link,is,by_,q,
          Bool.and_eq_true]
        exact ⟨(),by omega,_,⟨(),⟨by omega,whole_⟩,rfl⟩,_,made,words,linked,rfl⟩
      · refine apart_append (a := [_]) ?_ (by rw [← len]; exact ap) ?_
        · simp only [apart,decide_eq_true_eq,one,place]; exact room
        · intro x hx y hy
          obtain rfl := List.mem_singleton.mp hx
          have := (within y hy).1
          simp only [one]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [one]; omega
        · have := within x hx
          omega
      · simp only [stored',stored,putAll,List.foldl_cons,place]

#print axioms page

end bald_macho_chained.MachoChainedPages
