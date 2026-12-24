import StubBytes
import MachoIncrChainPages

/-! Where the chains of a page start: one offset, or a list that ends at the word with the high bit. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
open bald_macho_incr_chain_pages
namespace MachoPageChains
set_option linter.unusedSimpArgs false

/-- The 16-bit word at `p`. -/
def half (l : List Std.U8) (p : Nat) : Nat := Stub.unsigned (Stub.field l p 2)

theorem none_val : bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE = 65535#u16 := by simp only [bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE]
theorem multi_val : bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI = 32768#u16 := by simp only [bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI]

theorem high (w : Std.U16) : (w &&& 32768#u16 = 0#u16) ↔ w.val < 32768 := by
  have : ∀ b : BitVec 16, b &&& 32768#16 = 0#16 ↔ b.toNat < 32768 := by
    intro b
    rw [← BitVec.toNat_inj,BitVec.toNat_and]
    change b.toNat &&& 2^15 = 0 ↔ _
    rw [Nat.and_two_pow,Nat.toNat_testBit]
    have := b.isLt
    omega
  rw [UScalar.eq_equiv_bv_eq]; exact this w.bv

theorem low (w : Std.U16) : (w &&& ~~~32768#u16).val = w.val % 32768 := by
  change (w.bv &&& ~~~32768#16 : BitVec 16).toNat = _
  rw [show (~~~32768#16 : BitVec 16) = 32767#16 from by decide,BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 15

/-- What a page's word says. -/
theorem decoded (w : Std.U16) : PageStart.decode w = ok (if w.val = 65535 then .Empty else if w.val < 32768 then .Single w else .Overflow (w &&& ~~~32768#u16)) := by
  unfold PageStart.decode
  rw [none_val,multi_val]
  have last : w = 65535#u16 ↔ w.val = 65535 := UScalar.eq_equiv ..
  simp only [lift,bind_ok,last,high]
  split_ifs <;> rfl

/-- When a segment gets `added` pages, a list index moves by as many words. Other starts stay. The index that would read as
an empty page is refused. -/
theorem shifted_exact (start added : Std.U16) : ∃ r, grow.shifted_start start added = ok r ∧ r.map (·.val) =
    if start.val = 65535 ∨ start.val < 32768 then some start.val
    else if start.val + added.val < 65535 then some (start.val + added.val) else none := by
  unfold grow.shifted_start
  rw [decoded]
  simp only [bind_ok]
  by_cases last : start.val = 65535
  · exact ⟨some start,by simp [last],by simp [last]⟩
  by_cases single : start.val < 32768
  · exact ⟨some start,by simp [last,single],by simp [last,single]⟩
  have small : start.val < 65536 := start.hBounds
  have index := low start
  simp only [last,single,ite_false,false_or]
  generalize start &&& ~~~32768#u16 = i at index
  have sum := U16.checked_add_bv_spec i added
  unfold grow.OverflowIndex.shifted grow.OverflowIndex.encode
  have limit : 32768#u16 - 1#u16 = ok 32767#u16 ∧ Std.U16.wrapping_sub 32768#u16 1#u16 = 32767#u16 := ⟨rfl,rfl⟩
  cases a : U16.checked_add i added with
  | none =>
    rw [a] at sum
    have : Std.U16.max < i.val + added.val := sum
    exact ⟨none,by simp [a,lift,core.option.Try.branch,core.option.FromResidual.from_residual],by rw [ite_eq_right (by scalar_tac)]; rfl⟩
  | some z =>
    rw [a] at sum
    have zv : z.val = i.val + added.val := sum.2.1
    by_cases fits : z.val < 32767
    · have tagged : (z ||| 32768#u16).val = z.val + 32768 := by
        rw [UScalar.val_or]
        change z.val ||| 2^15 = _
        rw [Nat.or_comm]
        have := Nat.two_pow_add_eq_or_of_lt (i := 15) (b := z.val) (by omega) 1
        rw [Nat.mul_one] at this
        rw [← this]; omega
      refine ⟨some (z ||| 32768#u16),?_,?_⟩
      · have : z < 32767#u16 := fits
        simp only [a,lift,bind_ok,core.option.Try.branch,multi_val,limit.1,limit.2,core.bool.Bool.then_some,this,decide_true,ite_true]
      · rw [ite_eq_left (by omega),Option.map_some,tagged]; congr 1; omega
    · refine ⟨none,?_,by rw [ite_eq_right (by omega)]; rfl⟩
      have : ¬ z < 32767#u16 := fits
      simp only [a,lift,bind_ok,core.option.Try.branch,multi_val,limit.1,limit.2,core.bool.Bool.then_some,this,decide_false,Bool.false_eq_true,ite_false,
        core.option.FromResidual.from_residual]

/-- The starts in the list from byte `p`, whose words end at `stop`. None is a list without an end. -/
def starts (l : List Std.U8) (stop p : Nat) : List (Option Nat) :=
  if h : p + 2 ≤ stop then
    if half l p < 32768 then some (half l p) :: starts l stop (p+2) else [some (half l p % 32768)]
  else [none]
termination_by stop - p

theorem read_half (d : Slice Std.U8) (p : Std.Usize) (fits : p.val + 2 ≤ d.val.length) :
    ∃ w : Std.U16, bald_binary_read.read_u16_le d p = ok (some w) ∧ w.val = half d.val p.val := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  have sum := Std.Usize.checked_add_bv_spec p 2#usize
  cases e : Std.Usize.checked_add p 2#usize with
  | none => rw [e] at sum; have : Std.Usize.max < p.val + 2 := sum; omega
  | some m =>
    rw [e] at sum
    have is : m.val = p.val + 2 := sum.2.1
    obtain ⟨s,at_,part⟩ := Stub.middle d p m (by omega) (by omega)
    obtain ⟨a,copy,same⟩ := Stub.array (n := 2#usize) s (by rw [part,List.length_take,List.length_drop]; change min _ _ = 2; omega)
    have : m.val ≤ d.val.length := by omega
    refine ⟨core.num.U16.from_le_bytes a,?_,by rw [Stub.word16,same,part,half,Stub.field]; congr 2; omega⟩
    simp [bald_binary_read.read_u16_le,bald_binary_read.slice,bald_binary_read.range_end,lift,e,core.option.Option.filter,core.option.Try.branch,this,
      core.slice.index.Slice.index,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,at_,copy,
      core.result.Result.ok]

/-- The chain starts of a page, for a segment whose pages' words are at `first` and whose record ends at `stop`. -/
def paged (l : List Std.U8) (first stop page : Nat) : List (Option Nat) :=
  let w := half l (first + 2 * page)
  if w = 65535 then [] else if w < 32768 then [some w] else starts l stop (first + 2 * (w % 32768))

def steps : Iterator PageChains (core.result.Result Std.U16 String) := {next := PageChains.Insts.CoreIterTraitsIteratorIteratorResultU16String.next}

def seen : core.result.Result Std.U16 String → Option Nat
  | .Ok w => some w.val
  | .Err _ => none

private theorem ended (d : Slice Std.U8) (e : Std.Usize) : steps.Yields ⟨d,.Done,e⟩ [] := .nil (t := ⟨d,.Done,e⟩) rfl

private theorem unterminated : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "unterminated chained page overflow list") = ok "unterminated chained page overflow list" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "unterminated chained page overflow list" := by rw [← he]; decide +kernel
  rw [h]

private theorem outside : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "chain page is outside its segment") = ok "chain page is outside its segment" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "chain page is outside its segment" := by rw [← he]; decide +kernel
  rw [h]

private theorem wide : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "chain page index exceeds usize") = ok "chain page index exceeds usize" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "chain page index exceeds usize" := by rw [← he]; decide +kernel
  rw [h]

private theorem overlaps : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "chain overflow index overlaps page starts") = ok "chain overflow index overlaps page starts" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "chain overflow index overlaps page starts" := by rw [← he]; decide +kernel
  rw [h]

private theorem list_refused (d : Slice Std.U8) (stop p : Std.Usize) (no : ¬ p.val + 2 ≤ stop.val) : ∃ xs, steps.Yields ⟨d,.Overflow p,stop⟩ xs ∧ xs.map seen = starts d.val stop.val p.val := by
  have past : core.option.Option.is_none_or IteratorPageChainsResultU16String.next.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
      (Std.Usize.checked_add p 2#usize) stop = ok true := by
    have spec := Std.Usize.checked_add_bv_spec p 2#usize
    cases e : Std.Usize.checked_add p 2#usize with
    | none => rfl
    | some m =>
      rw [e] at spec
      have mv : m.val = p.val + 2 := spec.2.1
      have : m > stop := by change stop.val < m.val; omega
      simp [core.option.Option.is_none_or,IteratorPageChainsResultU16String.next.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,this]
  obtain ⟨why,next⟩ : ∃ why, steps.next ⟨d,.Overflow p,stop⟩ = ok (some (.Err why),⟨d,.Done,stop⟩) := by
    change ∃ why, PageChains.Insts.CoreIterTraitsIteratorIteratorResultU16String.next ⟨d,.Overflow p,stop⟩ = ok (some (.Err why),⟨d,.Done,stop⟩)
    unfold PageChains.Insts.CoreIterTraitsIteratorIteratorResultU16String.next
    simp only [core.mem.replace,lift,bind_ok,uncurry,past,ite_true]
    simp only [core.convert.IntoFrom.into,unterminated,bind_ok]
    exact ⟨_,rfl⟩
  exact ⟨[_],.cons next (ended _ _),by rw [starts,dite_eq_right no]; rfl⟩

private theorem list_yields (d : Slice Std.U8) (stop : Std.Usize) (le : stop.val ≤ d.val.length) :
    ∀ (left : Nat) (p : Std.Usize), stop.val - p.val ≤ left → ∃ xs, steps.Yields ⟨d,.Overflow p,stop⟩ xs ∧ xs.map seen = starts d.val stop.val p.val := by
  intro left
  induction left with
  | zero =>
    intro p small
    exact list_refused d stop p (by omega)
  | succ left ih =>
    intro p small
    by_cases fits : p.val + 2 ≤ stop.val
    case neg => exact list_refused d stop p fits
    obtain ⟨w,read,wv⟩ := read_half d p (by omega)
    have cap := d.property
    obtain ⟨q,add,wadd,qv⟩ := Straight.plusSize p 2#usize (by change _ + 2 ≤ _; omega)
    have qv : q.val = p.val + 2 := qv
    have sum : Std.Usize.checked_add p 2#usize = some q := by
      have spec := Std.Usize.checked_add_bv_spec p 2#usize
      cases e : Std.Usize.checked_add p 2#usize with
      | none => rw [e] at spec; have : Std.Usize.max < p.val + 2 := spec; omega
      | some m => rw [e] at spec; exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans qv.symm))
    have inside : ¬ q > stop := by change ¬ stop.val < q.val; omega
    rw [starts,dite_eq_left fits,← wv]
    have next (more : NextChain) (is : (if w.val < 32768 then NextChain.Overflow q else NextChain.Done) = more) :
        steps.next ⟨d,.Overflow p,stop⟩ = ok (some (.Ok (w &&& ~~~32768#u16)),⟨d,more,stop⟩) := by
      subst is
      change PageChains.Insts.CoreIterTraitsIteratorIteratorResultU16String.next ⟨d,.Overflow p,stop⟩ = _
      unfold PageChains.Insts.CoreIterTraitsIteratorIteratorResultU16String.next
      simp only [core.mem.replace,lift,bind_ok,uncurry,sum,core.option.Option.is_none_or,
        IteratorPageChainsResultU16String.next.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,inside,decide_false,Bool.false_eq_true,
        ite_false,read,multi_val,high,add,wadd]
      split_ifs <;> simp only [bind_ok]
    by_cases more : w.val < 32768
    · obtain ⟨xs,rest,is⟩ := ih q (by omega)
      refine ⟨_ :: xs,.cons (next _ (ite_eq_left more)) rest,?_⟩
      rw [ite_eq_left more,List.map_cons,is,qv,seen,low,Nat.mod_eq_of_lt more]
    · refine ⟨[_],.cons (next _ (ite_eq_right more)) (ended _ _),?_⟩
      rw [ite_eq_right more,List.map_cons,seen,low]; rfl

/-- The iterator gives the starts of the page and stops. It refuses a page outside the segment, and a list among the words of
the pages. -/
theorem chains_exact (s : SegmentStarts) (d : Slice Std.U8) (page : Std.U64) (inside : s.starts.val + 2 * s.page_count.val ≤ s.end.val)
    (stop : s.end.val ≤ d.val.length) (room : s.starts.val + 65536 ≤ Std.Usize.max) : ∃ r, SegmentStarts.chains s d page = ok r ∧
      ((∃ why, r = .Err why) ↔ s.page_count.val ≤ page.val ∨
        (32768 ≤ half d.val (s.starts.val + 2 * page.val) ∧ half d.val (s.starts.val + 2 * page.val) ≠ 65535 ∧
          half d.val (s.starts.val + 2 * page.val) % 32768 < s.page_count.val)) ∧
      ∀ c, r = .Ok c → ∃ xs, steps.Yields c xs ∧ xs.map seen = paged d.val s.starts.val s.end.val page.val := by
  obtain ⟨n,conv,nv⟩ | ⟨conv,big⟩ : (∃ n : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from page = ok (.Ok n) ∧ n.val = page.val) ∨
      (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from page = ok (.Err ()) ∧ Std.Usize.max < page.val) := by
    obtain ⟨r,run,fits,over⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec page)
    by_cases h : page.val ≤ Std.Usize.max
    · obtain ⟨n,rfl,nv⟩ := fits h; exact .inl ⟨n,run,nv⟩
    · obtain rfl := over (by omega); exact .inr ⟨run,by omega⟩
  case inr =>
    have : s.page_count.val ≤ page.val := by have := s.page_count.hBounds; scalar_tac
    refine ⟨.Err "chain page index exceeds usize",?_,by simp [this],by simp⟩
    · have call : SegmentStarts.chains.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorShared1Str.call_once () () =
          ok (toStr "chain page index exceeds usize") := rfl
      have mapped : core.result.Result.map_err SegmentStarts.chains.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorShared1Str
          (.Err () : core.result.Result Std.Usize core.num.error.TryFromIntError) () = ok (.Err (toStr "chain page index exceeds usize")) :=
        Straight.pass call _
      unfold SegmentStarts.chains
      simp only [conv,mapped,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,wide]
      exact Straight.pass rfl _
  unfold SegmentStarts.chains
  simp only [conv,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  by_cases past : s.page_count.val ≤ page.val
  · have : n >= s.page_count := by change s.page_count.val ≤ n.val; omega
    refine ⟨.Err "chain page is outside its segment",?_,by simp [past],by simp⟩
    simp only [this,ite_true,core.convert.IntoFrom.into,outside,bind_ok]
  have within : ¬ n >= s.page_count := by change ¬ s.page_count.val ≤ n.val; omega
  have cap := d.property
  obtain ⟨t,mul,wmul,tv⟩ := Straight.timesSize n 2#usize (by change n.val * 2 ≤ _; omega)
  have tv : t.val = n.val * 2 := tv
  obtain ⟨p,add,wadd,pv⟩ := Straight.plusSize s.starts t (by omega)
  obtain ⟨w,read,wv⟩ := read_half d p (by omega)
  have wv : w.val = half d.val (s.starts.val + 2 * page.val) := by rw [wv,pv,tv,nv]; congr 1; omega
  have word := low w
  have small : w.val < 65536 := w.hBounds
  simp only [within,ite_false,mul,wmul,add,wadd,read,core.option.Option.ok_or,bind_ok,lift,decoded,paged,← wv,past,false_or]
  by_cases empty : w.val = 65535
  · refine ⟨.Ok ⟨d,.Done,s.end⟩,by simp [empty],by simp [empty],?_⟩
    rintro _ ⟨⟩; exact ⟨[],ended _ _,by simp [empty]⟩
  by_cases single : w.val < 32768
  · refine ⟨.Ok ⟨d,.Single w,s.end⟩,by simp [empty,single],by simp [single],?_⟩
    rintro _ ⟨⟩
    exact ⟨[.Ok w],.cons (t := ⟨d,.Done,s.end⟩) rfl (ended _ _),by simp [empty,single,seen]⟩
  simp only [empty,single,ite_false,ne_eq,not_false_eq_true,true_and,show 32768 ≤ w.val by omega]
  generalize w &&& ~~~32768#u16 = i at word
  have iv : (core.convert.num.FromUsizeU16.from i).val = i.val := by simp
  by_cases clash : i.val < s.page_count.val
  · have : core.convert.num.FromUsizeU16.from i < s.page_count := by change (core.convert.num.FromUsizeU16.from i).val < _; rw [iv]; exact clash
    refine ⟨.Err "chain overflow index overlaps page starts",?_,by simp [← word,clash],by simp⟩
    simp only [this,ite_true,core.convert.IntoFrom.into,overlaps,bind_ok]
  · have : ¬ core.convert.num.FromUsizeU16.from i < s.page_count := by change ¬ (core.convert.num.FromUsizeU16.from i).val < _; rw [iv]; exact clash
    obtain ⟨t',mul',wmul',tv'⟩ := Straight.timesSize (core.convert.num.FromUsizeU16.from i) 2#usize (by change _ * 2 ≤ _; rw [iv]; omega)
    have tv' : t'.val = i.val * 2 := by rw [tv',iv]; rfl
    obtain ⟨p',add',wadd',pv'⟩ := Straight.plusSize s.starts t' (by omega)
    refine ⟨.Ok ⟨d,.Overflow p',s.end⟩,by simp only [this,ite_false,mul',wmul',add',wadd',bind_ok],by simp [← word]; omega,?_⟩
    rintro _ ⟨⟩
    obtain ⟨xs,yields,is⟩ := list_yields d s.end stop _ p' (Nat.le_refl _)
    exact ⟨xs,yields,by rw [is,pv',tv',← word,Nat.mul_comm]⟩

#print axioms shifted_exact
#print axioms chains_exact
end MachoPageChains
