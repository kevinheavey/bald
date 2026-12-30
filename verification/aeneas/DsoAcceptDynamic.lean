import DsoAccept
import DsoDynamic
import LoopRounds

set_option linter.unusedSimpArgs false

/-! Bald accepts the dynamic section of a tidy library. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- One more element fits in the memory of the computer. -/
theorem push_gives {T : Type} (v : alloc.vec.Vec T) (x : T) (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val.length = v.val.length + 1 := by
  obtain ⟨w,run,w_⟩ := Straight.result (alloc.vec.Vec.push_spec v x room)
  exact ⟨w,run,by rw [w_]; simp⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem put_folders_gives (list : alloc.vec.Vec (Slice Std.U8)) (text : Slice Std.U8) (room : list.val.length + text.val.length < Std.Usize.max) :
    ∃ w, put_folders list text = ok w ∧ w.val.length ≤ list.val.length + text.val.length + 1 := by
  have most := text.property
  have looped := loop_gives (body := fun (x : core.ops.range.Range Std.Usize × alloc.vec.Vec (Slice Std.U8) × Std.Usize) => put_folders_loop.body text x.1 x.2.1 x.2.2)
    (fun x => x.1.end.val = text.val.length ∧ x.2.2.val ≤ x.1.start.val ∧ x.1.start.val ≤ text.val.length ∧ x.2.1.val.length ≤ list.val.length + x.1.start.val)
    (fun x => x.1.end.val - x.1.start.val)
    (fun u => u.2.val ≤ text.val.length ∧ u.1.val.length ≤ list.val.length + text.val.length) (by
      rintro ⟨⟨a,z⟩,l,st⟩ ⟨ends,low,high,len⟩
      dsimp only at ends low high len ⊢
      unfold put_folders_loop.body
      by_cases more : a.val < z.val
      · obtain ⟨n,isN,go⟩ := LoopRounds.number a z more
        obtain ⟨b,at_,_⟩ := Straight.result (Slice.index_usize_spec text a (by show a.val < text.val.length; omega))
        simp only [go,Std.bind_ok,uncurry,at_]
        split
        · obtain ⟨s,cut⟩ := cuts (d := text) low (by omega)
          obtain ⟨w,push,w_⟩ := push_gives l s (by omega)
          obtain ⟨k,add1,add2,k_⟩ := Straight.plusSize a 1#usize (by show a.val + 1 ≤ _; omega)
          have k_ : k.val = a.val + 1 := k_
          simp only [cut,push,add1,add2,lift,Std.bind_ok]
          exact .value ⟨⟨ends,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega⟩
        · exact .value ⟨⟨ends,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega⟩
      · simp only [LoopRounds.noNumber a z more,Std.bind_ok,uncurry]
        exact .value ⟨by dsimp only; omega,by dsimp only; omega⟩)
    (⟨0#usize,Slice.len text⟩,list,0#usize) ⟨by simp,Nat.le_refl _,Nat.zero_le _,by simp⟩
  obtain ⟨⟨l,st⟩,run,inside,len⟩ := looped
  dsimp only at inside len
  obtain ⟨s,cut⟩ := from_ (d := text) (a := st) inside
  obtain ⟨w,push,w_⟩ := push_gives l s (by omega)
  refine ⟨w,?_,by omega⟩
  unfold put_folders put_folders_loop
  simp only [run,Std.bind_ok,uncurry,cut,push]

/-- The lists have at most `n` elements. -/
structure DynamicEntries.Within (d : DynamicEntries) (n : Nat) : Prop where
  audit : d.audit.val.length ≤ n
  needed : d.needed.val.length ≤ n
  refs : d.refs.val.length ≤ n
  runpath : d.runpath.val.length ≤ n
  rpath : d.rpath.val.length ≤ n

theorem DynamicEntries.Within.more {d : DynamicEntries} {n m : Nat} (h : d.Within n) (le : n ≤ m) : d.Within m :=
  ⟨by have := h.audit; omega,by have := h.needed; omega,by have := h.refs; omega,by have := h.runpath; omega,by have := h.rpath; omega⟩

/-- The value of this entry is the offset of a name, if its tag says so. -/
def Names (size : Nat) (x : bald_elf_abi.Dyn) : Prop := x.d_tag.val ∈ [1,14,15,29,0x6ffffefc] → x.d_val.val < size

theorem entry_accepts (host : Host σ) (scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n) {d : DynamicEntries} {n : Nat} (within : d.Within n) {nm : Str}
    {strtab : Slice Std.U8} (room : n + strtab.val.length < Std.Usize.max) {x : bald_elf_abi.Dyn} (names : Names strtab.val.length x) (lld : Bool) :
    ∃ d', d.read (σ := σ) nm strtab x lld = ok (.Ok (),d') ∧ d'.Within (n + strtab.val.length + 1) := by
  have reads (mem : x.d_tag.val ∈ [1,14,15,29,0x6ffffefc]) : ∃ s, bald_elf_string_table.c_str (σ := σ) strtab x.d_val = ok (some s) ∧
      s.val.length ≤ strtab.val.length := by
    obtain ⟨s,run⟩ := spells host scans (names mem)
    refine ⟨s,run,?_⟩
    rw [(name_ok host run).2,spelled]
    exact Nat.le_trans (List.takeWhile_prefix _).length_le (by simp)
  have same_ := within.more (m := n + strtab.val.length + 1) (by omega)
  unfold DynamicEntries.read
  split
  · simp only [lift,Std.bind_ok]
    exact ⟨_,rfl,⟨same_.audit,same_.needed,same_.refs,same_.runpath,same_.rpath⟩⟩
  · rename_i tag
    obtain ⟨s,run,_⟩ := reads (by rw [tag]; decide)
    obtain ⟨w,copy,_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
    simp only [run,Std.bind_ok,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.is_empty,copy]
    split
    · exact ⟨_,rfl,⟨same_.audit,same_.needed,same_.refs,same_.runpath,same_.rpath⟩⟩
    split
    · exact ⟨_,rfl,same_⟩
    · exact ⟨_,rfl,⟨same_.audit,same_.needed,same_.refs,same_.runpath,same_.rpath⟩⟩
  · rename_i tag
    obtain ⟨s,run,_⟩ := reads (by rw [tag]; decide)
    have := within.audit
    obtain ⟨w,push,w_⟩ := push_gives d.audit s (by omega)
    simp only [run,Std.bind_ok,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,push]
    exact ⟨_,rfl,⟨by dsimp only; omega,same_.needed,same_.refs,same_.runpath,same_.rpath⟩⟩
  · rename_i tag
    obtain ⟨s,run,_⟩ := reads (by rw [tag]; decide)
    have := within.needed
    have := within.refs
    obtain ⟨w,push,w_⟩ := push_gives d.needed s (by omega)
    obtain ⟨w1,push1,w1_⟩ := push_gives d.refs ({ variant_cc := false, «name» := s, kind := DsoRefKind.Needed, sym_type := bald_elf_types.STT_NOTYPE, versioned := false, symbol_index := 0#u32 } : DsoRef) (by omega)
    simp only [run,Std.bind_ok,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.is_empty,push,push1]
    split
    · exact ⟨_,rfl,same_⟩
    · exact ⟨_,rfl,⟨same_.audit,by dsimp only; omega,by dsimp only; omega,same_.runpath,same_.rpath⟩⟩
  · rename_i tag
    obtain ⟨s,run,short⟩ := reads (by rw [tag]; decide)
    have := within.runpath
    obtain ⟨w,put,w_⟩ := put_folders_gives d.runpath s (by omega)
    unfold folders
    simp only [run,Std.bind_ok,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,put]
    exact ⟨_,rfl,⟨same_.audit,same_.needed,same_.refs,by dsimp only; omega,same_.rpath⟩⟩
  · rename_i tag
    obtain ⟨s,run,short⟩ := reads (by rw [tag]; decide)
    have := within.rpath
    obtain ⟨w,put,w_⟩ := put_folders_gives d.rpath s (by omega)
    unfold folders
    simp only [run,Std.bind_ok,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,put]
    exact ⟨_,rfl,⟨same_.audit,same_.needed,same_.refs,same_.runpath,by dsimp only; omega⟩⟩
  · exact ⟨_,rfl,same_⟩

/-- The loop over the entries of the section. `n` counts the elements of the lists before it. -/
theorem entries_accept (host : Host σ) (scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n) {nm : Str} {strtab : Slice Std.U8} {xs : Slice bald_elf_abi.Dyn}
    {d : DynamicEntries} {n : Nat} (within : d.Within n) (small : strtab.val.length < 2^32) (few : xs.val.length ≤ 2^28) (low : n ≤ 2^61) (wide : 2^63 ≤ Std.Usize.max)
    (names : ∀ x ∈ xs.val.takeWhile (fun x => x.d_tag.val ≠ 0), Names strtab.val.length x) (lld : Bool) :
    ∃ d', Library.read_dynamic_loop (σ := σ) ⟨xs,0⟩ d nm lld strtab = ok (.Ok (),d') ∧ d'.Within (n + 2^60) := by
  have looped := loop_gives (body := fun (x : core.slice.iter.Iter bald_elf_abi.Dyn × DynamicEntries) => Library.read_dynamic_loop.body (σ := σ) nm lld strtab x.1 x.2)
    (fun x => x.1.slice = xs ∧ x.1.i ≤ xs.val.length ∧ x.2.Within (n + x.1.i * 2^32) ∧
      ∀ y ∈ (xs.val.drop x.1.i).takeWhile (fun x => x.d_tag.val ≠ 0), Names strtab.val.length y)
    (fun x => xs.val.length - x.1.i) (fun u => u.1 = .Ok () ∧ u.2.Within (n + 2^60)) (by
      rintro ⟨⟨s,i⟩,e⟩ ⟨same_,le,within,names⟩
      dsimp only at same_ le within names ⊢
      subst same_
      have done : e.Within (n + 2^60) := within.more (by omega)
      unfold Library.read_dynamic_loop.body
      cases rest : s.val.drop i with
      | nil =>
        simp only [LoopRounds.noItem s i rest,Std.bind_ok,uncurry]
        exact .value ⟨rfl,done⟩
      | cons x xs =>
        obtain ⟨go,after,_⟩ := LoopRounds.item s i x xs rest
        simp only [go,Std.bind_ok,uncurry]
        by_cases last : x.d_tag = bald_elf_types.DT_NULL
        · rw [ite_eq_left last]; exact .value ⟨rfl,done⟩
        rw [ite_eq_right last]
        have tag : x.d_tag.val ≠ 0 := fun h => last (IScalar.eq_of_val_eq (by rw [h,bald_elf_types.DT_NULL]; rfl))
        have inside : i < s.val.length := by
          by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
        rw [rest,List.takeWhile_cons,ite_eq_left (by simpa using tag)] at names
        obtain ⟨e',run,within'⟩ := entry_accepts host scans within (nm := nm) (by omega) (names x List.mem_cons_self) lld
        simp only [run,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        refine ⟨_,rfl,?_⟩
        dsimp only
        refine ⟨⟨rfl,by omega,within'.more (by omega),?_⟩,by omega⟩
        rw [after]
        exact fun y mem => names y (List.mem_cons_of_mem _ mem))
    (⟨xs,0⟩,d) ⟨rfl,Nat.zero_le _,within.more (Nat.le_add_right _ _),by simpa using names⟩
  obtain ⟨⟨r,d'⟩,run,rfl,within'⟩ := looped
  exact ⟨d',run,within'⟩

/-- The dynamic section that this header describes is whole, and its entries name strings that are there. -/
structure Dynamic_ (d : List Std.U8) (hs : List bald_elf_abi.Shdr) (x : bald_elf_abi.Shdr) : Prop where
  stride : x.sh_entsize.val = 16
  whole : x.sh_size.val % 16 = 0
  aligned : x.sh_offset.val % 8 = 0
  fits : x.sh_offset.val + x.sh_size.val ≤ d.length
  strings : ∃ t, hs[x.sh_link.val]? = some t ∧ Strings d t ∧ ∀ xs, Table 16 DynOf d x.sh_offset.val xs → xs.length * 16 = x.sh_size.val →
    ∀ y ∈ xs.takeWhile (fun x => x.d_tag.val ≠ 0), Names t.sh_size.val y

theorem read_dynamic_accepts (host : Host σ) (scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n)
    (layout : Casts σ bald_elf_abi.Dyn.Insts.BytemuckPodPod 16 DynOf) {l : Library (σ := σ)}
    (at_ : CastsAt σ bald_elf_abi.Dyn.Insts.BytemuckPodPod 16 8 l.data.val) (small : l.data.val.length < 2^32) (wide : 2^63 ≤ Std.Usize.max)
    {x : bald_elf_abi.Shdr} (table : Dynamic_ l.data.val l.sections.val x) {d : DynamicEntries} {n : Nat} (within : d.Within n) (low : n ≤ 2^61) :
    ∃ d', l.read_dynamic (σ := σ) x d = ok (.Ok (),d') ∧ d'.Within (n + 2^60) := by
  obtain ⟨t,link,strings,names⟩ := table.strings
  have fits := table.fits
  have whole := table.whole
  have stride : x.sh_entsize = 16#u64 := UScalar.eq_of_val_eq (by rw [table.stride]; rfl)
  obtain ⟨q,quot,q_⟩ := quotient x.sh_size 16#u64 (by decide)
  have q_ : q.val = x.sh_size.val / 16 := q_
  have count_ := host.kept q
  obtain ⟨xs,cast,_⟩ := casts host layout at_ (off := x.sh_offset) (count := UScalar.cast .Usize q) (what := toStr ".dynamic") table.aligned (by omega)
  obtain ⟨len,are⟩ := cast_ok host layout cast (by decide)
  obtain ⟨text,linked,_⟩ := links host (names := (l.name,toStr ".dynamic",toStr ".dynamic strtab")) link strings.kind strings.fits
  obtain ⟨t',link',_,room,text_⟩ := linked_ok host linked
  rw [link] at link'; cases link'
  obtain ⟨strtab,valid,_⟩ := bounds (nm := l.name) (what := toStr ".dynamic string table") (strings.bounded text_)
  have tlen : text.val.length = t.sh_size.val := by rw [text_]; simp [Stub.field]; omega
  have slen : t.sh_size.val ≤ strtab.val.length ∧ strtab.val.length < 2^32 := by
    rcases validated valid with h | ⟨h,h'⟩
    · rw [h]; omega
    · rw [h] at tlen; rw [h']; simp at tlen ⊢; omega
  obtain ⟨d',run,within'⟩ := entries_accept host scans within (nm := l.name) (strtab := strtab) (xs := xs) slen.2 (by omega) low wide
    (fun y mem tag => Nat.lt_of_lt_of_le (names xs.val are (by omega) y mem tag) slen.1) l.lld
  refine ⟨d',?_,within'⟩
  unfold Library.read_dynamic
  simp only [stride,bne_self_eq_false,Bool.false_eq_true,ite_false,multiple x.sh_size 16#u64 whole,ite_true,quot,lift,Std.bind_ok,cast,
    core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,linked,valid,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

#print axioms put_folders_gives
#print axioms entries_accept
#print axioms read_dynamic_accepts
#print axioms entry_accepts
end bald_dynamic
