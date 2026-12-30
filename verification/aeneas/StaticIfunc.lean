import LayoutDynGot
import IteratorIndex
import PartialLoop
import Straight

/-! The address words of a static program that get a relocation of their own. An indirect function whose address is not that of its stub needs one for each such word
(`static_ifunc_words` in `bald-layout-dyn-got`). The layout makes room for as many rows as this function counts, and `static_ifunc::write` in `bald-output-dyn` has the same loop. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_got
open PartialLoop (Gives bound returns next_element)
open Relr.Dynamic.Extracted (enumerate stop stepEnum)
namespace StaticIfunc
variable {σ : Type} [Foreign σ] [Calls σ]
-- The two overflow modes need different steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Site := bald_input_types.SectionRelocationId
abbrev Object (σ : Type) [Foreign σ] := bald_input_types.ObjectFile (σ := σ)
abbrev Target (σ : Type) [Foreign σ] := bald_got_key.GotTarget (σ := σ)

/-- The relocation at a site of file `i` is `R_X86_64_64` without an addend, and names the indirect function `g` (`some g`), or it needs no row (`none`). -/
def Answers (resolution : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (iplt : bald_iplt_table.IpltTable (σ := σ)) (i : Nat) (object : Object σ) (site : Site)
    (answer : Option (Target σ)) : Prop :=
  ∃ rows r, bald_input_types.ObjectFile.relas_for object (UScalar.cast .Usize site.section) = ok (.Ok rows) ∧
    bald_reloc_records.Relocations.at rows (UScalar.cast .Usize site.relocation) = ok r ∧
    if r.r_info.val % 2^32 = 1 ∧ r.r_addend = 0#i64 then
      ∃ target : bald_input_types.InputSymbolId, target.file.val = i % 2^32 ∧ target.sym.val = r.r_info.val / 2^32 ∧
        bald_reloc.irelative_site object resolution (flags,some iplt) target = ok answer
    else answer = none

/-- How many sites need a row. -/
def count (l : List (Option (Target σ))) : Nat := (l.filter Option.isSome).length

omit [Calls σ] in
theorem count_add (l : List (Option (Target σ))) (x : Option (Target σ)) : count (l ++ [x]) = count l + if x.isSome then 1 else 0 := by
  unfold count
  rw [List.filter_append,List.length_append]
  cases x <;> simp

theorem narrow {x : Std.U64} {n : Std.U32} (small : x.val < 2^32)
    (run : (do let r ← core.convert.num.TryFromU32U64.try_from x; core.result.Result.expect core.fmt.DebugTryFromIntError r text) = ok n) : n.val = x.val := by
  obtain ⟨r,got,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec x)
  obtain ⟨u,rfl,is⟩ := fits (by scalar_tac)
  rw [got,bind_ok] at run
  exact (Result.ok_injective run) ▸ is

theorem kind {r : bald_elf_abi.Rela} {n : Std.U32} (run : bald_elf_abi.Rela.rtype r = ok n) : n.val = r.r_info.val % 2^32 := by
  unfold bald_elf_abi.Rela.rtype at run
  simp only [lift,bind_ok] at run
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  exact (narrow (by rw [low]; omega) run).trans low

theorem symbol {r : bald_elf_abi.Rela} {n : Std.U32} (run : bald_elf_abi.Rela.sym r = ok n) : n.val = r.r_info.val / 2^32 := by
  have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
  have high : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have top : r.r_info.val < 2^64 := r.r_info.bv.isLt
  unfold bald_elf_abi.Rela.sym at run
  simp only [shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,lift,bind_ok] at run
  exact (narrow (by rw [high]; omega) run).trans high

theorem file {i : Std.Usize} {n : Std.U32} (run : bald_input_types.FileId.from_usize_unchecked i = ok n) : n.val = i.val % 2^32 := by
  have is : n = UScalar.cast .U32 i := by
    unfold bald_input_types.FileId.from_usize_unchecked at run
    simp only [lift,bind_ok] at run
    first
      | exact (Result.ok_injective run).symm
      | (obtain ⟨_,_,run⟩ := bound run; exact (Result.ok_injective run).symm)
  rw [is]; exact UScalar.cast_val_eq ..

theorem residual {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  exact Aeneas.Std.bind_ok _ _

variable {resolution : bald_resolve_types.Resolution (σ := σ)} {flags : Slice Std.U8} {iplt : bald_iplt_table.IpltTable (σ := σ)}

/-- The sites of one file. -/
theorem sites_counted {i : Std.Usize} {object : Object σ} {sites : Slice Site} {n m : Std.U64} {o : Option (core.result.Result Std.U64 anyhow.Error)}
    (room : n.val+sites.val.length < 2^64) (ran : static_ifunc.static_ifunc_words_loop0_loop0 ⟨sites,0⟩ resolution flags iplt n i object = ok (m,o)) :
    (∃ e, o = some (.Err e)) ∨ o = none ∧ ∃ answers, List.Forall₂ (Answers resolution flags iplt i.val object) sites.val answers ∧ m.val = n.val+count answers := by
  unfold static_ifunc.static_ifunc_words_loop0_loop0 at ran
  refine returns (inv := fun x : core.slice.iter.Iter Site × Std.U64 => x.1.slice = sites ∧ x.1.i ≤ sites.val.length ∧
      ∃ answers, List.Forall₂ (Answers resolution flags iplt i.val object) (sites.val.take x.1.i) answers ∧ x.2.val = n.val+count answers)
    (post := fun r => (∃ e, r.2 = some (.Err e)) ∨ r.2 = none ∧ ∃ answers, List.Forall₂ (Answers resolution flags iplt i.val object) sites.val answers ∧ r.1.val = n.val+count answers)
    ?_ ⟨rfl,Nat.zero_le _,[],by simp,by simp [count]⟩ ran
  rintro ⟨it,c⟩ r ⟨rfl,low,answers,all,sum⟩ ran
  dsimp only at room low all sum ran
  have few : count answers ≤ it.i := by
    have := all.length_eq
    rw [List.length_take] at this
    exact Nat.le_trans (List.length_filter_le _ _) (by omega)
  unfold static_ifunc.static_ifunc_words_loop0_loop0.body at ran
  obtain ⟨⟨o,it'⟩,next,ran⟩ := bound ran
  obtain ⟨same,stops,goes⟩ := next_element _ next
  simp only [uncurry_apply_pair] at ran same
  cases o with
  | none =>
    obtain ⟨past,_⟩ := stops rfl
    obtain rfl := (Result.ok_injective ran).symm
    rw [List.take_of_length_le past] at all
    exact .inr ⟨rfl,answers,all,sum⟩
  | some site =>
    obtain ⟨at_,step⟩ := goes site rfl
    dsimp only at step
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have grows : it.slice.val.take (it.i+1) = it.slice.val.take it.i ++ [site] := by rw [List.take_add_one,at_]; rfl
    simp only [bald_input_types.SectionRelocationId.impl.section,bald_input_types.SectionRelocationId.impl.relocation,bald_input_types.SectionId.index,
      bald_input_types.RelocationId.index,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bind_ok] at ran
    obtain ⟨rows,look,ran⟩ := bound ran
    cases rows with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,residual,bind_ok] at ran
      obtain rfl := (Result.ok_injective ran).symm
      exact .inl ⟨_,rfl⟩
    | Ok rows =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ran
      obtain ⟨rel,read,ran⟩ := bound ran
      obtain ⟨k,type,ran⟩ := bound ran
      have code : bald_elf_types.R_X86_64_64.val = 1 := by unfold bald_elf_types.R_X86_64_64; rfl
      -- With the answer for this site, the count goes on.
      have go {a : Option (Target σ)} {c' : Std.U64} (answer : Answers resolution flags iplt i.val object site a) (more : c'.val = c.val+if a.isSome then 1 else 0) :
          (it'.slice = it.slice ∧ it'.i ≤ it.slice.val.length ∧
            ∃ answers, List.Forall₂ (Answers resolution flags iplt i.val object) (it.slice.val.take it'.i) answers ∧ c'.val = n.val+count answers) :=
        ⟨same,by omega,answers ++ [a],by rw [step,grows]; exact List.rel_append all (.cons answer .nil),by rw [more,count_add,sum]; omega⟩
      split at ran
      · rename_i one
        split at ran
        · rename_i zero
          obtain ⟨f,number,ran⟩ := bound ran
          obtain ⟨y,sym,ran⟩ := bound ran
          obtain ⟨a,answer,ran⟩ := bound ran
          have answer : Answers resolution flags iplt i.val object site a :=
            ⟨rows,rel,look,read,by rw [ite_eq_left ⟨by rw [← kind type,one,code],zero⟩]; exact ⟨_,file number,symbol sym,answer⟩⟩
          have one_ : (core.convert.num.FromU64Bool.from (core.option.Option.is_some a)).val = if a.isSome then 1 else 0 := by cases a <;> rfl
          obtain ⟨c',add,wrap,is⟩ := Straight.plus64 c (core.convert.num.FromU64Bool.from (core.option.Option.is_some a)) (by
            have top : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
            rw [one_]; split <;> omega)
          simp only [lift,add,wrap,bind_ok] at ran
          obtain rfl := (Result.ok_injective ran).symm
          exact go answer (by rw [is,one_])
        · rename_i some_
          obtain rfl := (Result.ok_injective ran).symm
          exact go (a := none) ⟨rows,rel,look,read,by rw [ite_eq_right fun h => some_ h.2]⟩ (by simp)
      · rename_i other
        obtain rfl := (Result.ok_injective ran).symm
        exact go (a := none) ⟨rows,rel,look,read,by rw [ite_eq_right fun h => other (UScalar.eq_of_val_eq (by rw [kind type,code]; exact h.1))]⟩ (by simp)

/-- **The function counts each address word that needs a row**: one for each site whose relocation asks for the address of an indirect function without a stub of its own address. -/
theorem counted {files : Slice (Object σ)} {sites : Slice (alloc.vec.Vec Site)} {n : Std.U64} (room : (sites.val.map (·.val.length)).sum < 2^64)
    (ran : static_ifunc.static_ifunc_words files resolution flags iplt sites = ok (.Ok n)) :
    ∃ answers : List (List (Option (Target σ))), answers.length = files.val.length ∧ n.val = count answers.flatten ∧
      ∀ (i : Nat) object, files.val[i]? = some object → ∃ here own, sites.val[i]? = some here ∧ answers[i]? = some own ∧ List.Forall₂ (Answers resolution flags iplt i object) here.val own := by
  unfold static_ifunc.static_ifunc_words at ran
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at ran
  let Held (i : Nat) (object : Object σ) (answers : List (List (Option (Target σ)))) : Prop :=
    ∃ here own, sites.val[i]? = some here ∧ answers[i]? = some own ∧ List.Forall₂ (Answers resolution flags iplt i object) here.val own
  let lens := sites.val.map (·.val.length)
  have room : lens.sum < 2^64 := room
  unfold static_ifunc.static_ifunc_words_loop0 at ran
  refine returns (inv := fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Object σ)) × Std.U64 => ∃ (i : Std.Usize) (answers : List (List (Option (Target σ)))),
      x.1 = enumerate files i ∧ i.val ≤ files.val.length ∧ answers.length = i.val ∧ x.2.val = count answers.flatten ∧ count answers.flatten ≤ (lens.take i.val).sum ∧
      ∀ (j : Nat) object, j < i.val → files.val[j]? = some object → Held j object answers)
    (post := fun r => ∀ n, r = .Ok n → ∃ answers : List (List (Option (Target σ))), answers.length = files.val.length ∧ n.val = count answers.flatten ∧
      ∀ (j : Nat) object, files.val[j]? = some object → Held j object answers) ?_ ⟨0#usize,[],rfl,Nat.zero_le _,rfl,by simp [count],by simp [count],by simp⟩ ran n rfl
  rintro ⟨it,c⟩ r ⟨i,answers,rfl,low,long,sum,few,all⟩ ran
  dsimp only at sum ran
  unfold static_ifunc.static_ifunc_words_loop0.body at ran
  cases rest : files.val.drop i.val with
  | nil =>
    rw [show core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter _) (enumerate files i) = _ from stop files i rest] at ran
    simp only [bind_ok,uncurry_apply_pair] at ran
    obtain rfl := (Result.ok_injective ran).symm
    have past := List.drop_eq_nil_iff.mp rest
    intro n is
    obtain rfl := core.result.Result.Ok.inj is
    exact ⟨answers,by omega,sum,fun j object at_ => all j object (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) at_⟩
  | cons object others =>
    obtain ⟨next,_,after,step,_,_⟩ := stepEnum files i object others rest
    rw [show core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter _) (enumerate files i) = _ from step] at ran
    simp only [bind_ok,uncurry_apply_pair] at ran
    obtain ⟨here,look,ran⟩ := bound ran
    have at_ : files.val[i.val]? = some object := by rw [← List.head?_drop,rest]; rfl
    have look : sites.val[i.val]? = some here := by
      unfold Slice.index_usize at look
      split at look
      · simp at look
      · rename_i x is
        exact is.trans (congrArg some (Result.ok_injective look))
    simp only [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,bind_ok] at ran
    obtain ⟨⟨c',o⟩,run,ran⟩ := bound ran
    have grows : (lens.take (i.val+1)).sum = (lens.take i.val).sum+here.val.length := by
      rw [List.take_add_one,show lens[i.val]? = some here.val.length by simp [lens,look]]
      simp
    have total : (lens.take (i.val+1)).sum ≤ lens.sum := (List.take_sublist _ _).sum_le_sum (by simp)
    have view : here.deref.val = here.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
    rcases sites_counted (by rw [view]; omega) run with ⟨e,rfl⟩ | ⟨rfl,own,answers',sum'⟩
    · simp only [uncurry_apply_pair] at ran
      obtain rfl := (Result.ok_injective ran).symm
      intro n no; cases no
    · rw [view] at answers'
      simp only [uncurry_apply_pair] at ran
      obtain rfl := (Result.ok_injective ran).symm
      have added : count (answers ++ [own]).flatten = count answers.flatten+count own := by simp [count]
      have bounded : count own ≤ here.val.length := Nat.le_trans (List.length_filter_le _ _) answers'.length_eq.ge
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      refine ⟨next,answers ++ [own],rfl,by omega,by simp [long,after],by show c'.val = _; omega,by rw [after]; omega,fun j object' lt at' => ?_⟩
      rcases Nat.lt_or_eq_of_le (show j ≤ i.val by omega) with lt | rfl
      · obtain ⟨here,own',a,b,c⟩ := all j object' lt at'
        exact ⟨here,own',a,by rw [List.getElem?_append_left (by omega)]; exact b,c⟩
      · obtain rfl := Option.some.inj (at_.symm.trans at')
        exact ⟨here,own,look,by rw [← long]; simp,answers'⟩

#print axioms sites_counted
#print axioms counted
end StaticIfunc
