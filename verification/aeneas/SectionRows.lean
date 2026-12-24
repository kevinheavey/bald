import SectionNames

/-! The section header table of a static x86-64 image. The rows of the output
sections say where their bytes are. What they link to does not matter to a
loader: the proof holds for any result of `relations` and `dynamic_links`. -/
open Aeneas Aeneas.Std Result
namespace SectionRows
open bald_output_section_headers FileParts SectionNames
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

abbrev Shdr := bald_elf_abi.Shdr
abbrev Links := bald_output_section_links.SectionLinks
def number (id : Id) : Nat := UScalar.val (ty := .U32) id

/-! ## Which sections hold relocations for --emit-relocs -/

/-- Only a section with a record in `emit_relocs` is written as a relocation section. -/
def Sourced (relocs : List bald_layout_types.OutputRelocationSection) (links : List Links) : Prop :=
  ∀ (i : Nat) (x : Links), links[i]? = some x → x.relocation_target ≠ none → ∃ r ∈ relocs, number r.section = i

theorem fetched {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]

theorem usize (id : Id) : (UScalar.cast .Usize (id : Std.U32) : Std.Usize).val = number id := by simp [number]

theorem opt {T : Type} (l : List T) (i : Nat) : l.set_opt i none = l ∧ ∀ x, l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt,ih i]

/-- Changing one entry of the links, if there is one. -/
theorem changed (links : alloc.vec.Vec Links) (i : Std.Usize) : ∃ t whole back, alloc.vec.Vec.deref_mut links = (t,whole) ∧
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Links) t i = ok (links.val[i.val]?,back) ∧
      (whole (back none)).val = links.val ∧ ∀ x, (whole (back (some x))).val = links.val.set i.val x := by
  refine ⟨links.slice,fun s => {slice := s},links.slice.set_opt i,rfl,?_,?_,?_⟩
  · simp [core.slice.Slice.get_mut,core.slice.index.SliceIndexUsizeSlice]
    rfl
  · simp [alloc.vec.Vec.val,Slice.set_opt,opt]
  · intro x
    simp [alloc.vec.Vec.val,Slice.set_opt,opt]

theorem lookup (indices : alloc.vec.Vec Std.U32) (id : Id) : ∃ n,
    bald_output_section_links.index_section_links.closure.Insts.CoreOpsFunctionFnTupleOutputSectionIdU32.call indices id = ok n := by
  unfold bald_output_section_links.index_section_links.closure.Insts.CoreOpsFunctionFnTupleOutputSectionIdU32.call
  simp only [bald_layout_merge_types.OutputSectionId.index,bind_ok,fetched,core.option.Option.copied]
  exact ⟨_,rfl⟩

theorem Sourced.set {rs links i x} (h : Sourced rs links) (ok_ : x.relocation_target ≠ none → ∃ r ∈ rs, number r.section = i) :
    Sourced rs (links.set i x) := by
  intro j y at_ some_
  rw [List.getElem?_set] at at_
  split at at_
  · rename_i same
    split at at_
    · cases at_
      exact same ▸ ok_ some_
    · cases at_
  · exact h j y at_ some_

/-- The header index of a section, which `index_section_links` collects first. -/
theorem indexed (order : Slice Id) (n : bald_output_section_links.SectionNumbering) (v : alloc.vec.Vec Std.U32)
    (valid : ∀ id ∈ order.val, number id < v.val.length) (fits : order.val.length ≤ n.output_count.val ∧ order.val.length < 2 ^ 31) :
    ∃ w, bald_output_section_links.index_section_links_loop0 ⟨⟨order,0⟩,0#usize⟩ n v = ok w := by
  unfold bald_output_section_links.index_section_links_loop0
  suffices all : ∀ k (i : Std.Usize) (v : alloc.vec.Vec Std.U32), order.val.length - i.val = k → (∀ id ∈ order.val, number id < v.val.length) →
      i.val ≤ order.val.length → ∃ w, loop (fun (x : _ × _) => bald_output_section_links.index_section_links_loop0.body n x.1 x.2) (⟨⟨order,i.val⟩,i⟩,v) = ok w from
    all _ 0#usize v rfl valid (Nat.zero_le _)
  intro k
  induction k with
  | zero =>
    intro i v left _ le
    have done_ : i.val = order.val.length := by omega
    refine ⟨v,?_⟩
    rw [loop.eq_def]
    simp [bald_output_section_links.index_section_links_loop0.body,core.iter.adapters.enumerate.IteratorEnumerate.next,done_,next_none]
  | succ k ih =>
    intro i v left valid le
    have lt : i.val < order.val.length := by omega
    have here := List.getElem?_eq_getElem lt
    obtain ⟨j,up,up',vj⟩ := Straight.plusSize i 1#usize (by have := order.property; scalar_tac)
    have vj : j.val = i.val + 1 := by simpa using vj
    have ok_ := valid _ (List.getElem_mem lt)
    obtain ⟨x,read,_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize (order.val[i.val] : Std.U32)) (by rw [usize]; exact ok_))
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Id) ⟨⟨order,i.val⟩,i⟩ =
        ok (some (i,order.val[i.val]),⟨⟨order,j.val⟩,j⟩) := by
      simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,next_some here,bind_ok,uncurry_apply_pair,up,up',vj]
    by_cases zero : x = 0#u32
    · have small : i.val < 2 ^ 32 := by omega
      have cast_ : (UScalar.cast .U32 i : Std.U32).val = i.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
      obtain ⟨y,plus,plus',_⟩ := Straight.plus32 (UScalar.cast .U32 i) 1#u32 (by rw [cast_]; scalar_tac)
      have out : bald_output_section_links.SectionNumbering.output n i = ok y := by
        have : i < n.output_count := by scalar_tac
        simp [bald_output_section_links.SectionNumbering.output,this,lift,plus,plus',massert]
      obtain ⟨⟨_,back⟩,write,_,is⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v
        (UScalar.cast .Usize (order.val[i.val] : Std.U32)) (by rw [usize]; exact ok_))
      obtain ⟨w,rest⟩ := ih j (back y) (by omega) (by intro id mem; have := valid id mem; rw [is]; simpa using this) (by omega)
      refine ⟨w,?_⟩
      have round : bald_output_section_links.index_section_links_loop0.body n ⟨⟨order,i.val⟩,i⟩ v = ok (.cont (⟨⟨order,j.val⟩,j⟩,back y)) := by
        simp only [bald_output_section_links.index_section_links_loop0.body,next,bind_ok,uncurry_apply_pair,
          bald_layout_merge_types.OutputSectionId.index,alloc.vec.Vec.index_slice_index,read,zero,ite_true,out,
          alloc.vec.Vec.index_mut_slice_index,write]
      rw [loop.eq_def]
      simp only [round,bind_ok]
      exact rest
    · obtain ⟨w,rest⟩ := ih j v (by omega) valid (by omega)
      refine ⟨w,?_⟩
      have round : bald_output_section_links.index_section_links_loop0.body n ⟨⟨order,i.val⟩,i⟩ v = ok (.cont (⟨⟨order,j.val⟩,j⟩,v)) := by
        simp only [bald_output_section_links.index_section_links_loop0.body,next,bind_ok,uncurry_apply_pair,
          bald_layout_merge_types.OutputSectionId.index,alloc.vec.Vec.index_slice_index,read,zero,ite_false]
      rw [loop.eq_def]
      simp only [round,bind_ok]
      exact rest

theorem linked (count : Std.Usize) (order : Slice Id) (n : bald_output_section_links.SectionNumbering)
    (rs : Slice bald_layout_types.OutputRelocationSection) (os : Slice bald_layout_merge_types.LinkOrderTarget)
    (valid : ∀ id ∈ order.val, number id < count.val) (fits : order.val.length ≤ n.output_count.val ∧ order.val.length < 2 ^ 31)
    (few : rs.val.length + os.val.length ≤ Std.Usize.max) :
    ∃ links, bald_output_section_links.index_section_links count order n rs os = ok links ∧ Sourced rs.val links.val := by
  unfold bald_output_section_links.index_section_links
  obtain ⟨t,sum,sum',vt⟩ := Straight.plusSize (Slice.len rs) (Slice.len os) (by simpa using few)
  simp only [sum,sum',bind_ok]
  by_cases none_ : t = 0#usize
  · exact ⟨_,by simp only [lift,bind_ok,none_,ite_true]; rfl,by intro i x h; simp at h⟩
  obtain ⟨z,make,isZero,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 count rfl)
  obtain ⟨w,first⟩ := indexed order n z (by rw [isZero,List.length_replicate]; exact valid) fits
  obtain ⟨l0,make',isDefault,_⟩ := Straight.result (alloc.vec.from_elem_global_spec
    bald_output_section_links.SectionLinks.Insts.CoreCloneClone ⟨none,none⟩ count (by simp [bald_output_section_links.SectionLinks.Insts.CoreCloneClone,
      bald_output_section_links.SectionLinks.Insts.CoreCloneClone.clone]))
  have start : Sourced rs.val l0.val := by
    intro i x h some_
    rw [isDefault] at h
    have := (List.mem_replicate.mp (List.mem_of_getElem? h)).2
    subst this
    exact absurd rfl some_
  have one : ∃ l1, bald_output_section_links.index_section_links_loop1 ⟨rs,0⟩ w l0 = ok l1 ∧ Sourced rs.val l1.val := by
    unfold bald_output_section_links.index_section_links_loop1
    refine sweep rs _ (fun i v => (i,v)) (fun _ v => Sourced rs.val v.val) _ ?_ ?_ l0 start
    · intro k r v here so
      obtain ⟨t,whole,back,open_,get,same,set_⟩ := changed v (UScalar.cast .Usize (r.section : Std.U32))
      obtain ⟨m,find⟩ := lookup w r.target
      unfold bald_output_section_links.index_section_links_loop1.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,lift,bald_layout_merge_types.OutputSectionId.index]
      cases e : v.val[(UScalar.cast .Usize (r.section : Std.U32) : Std.Usize).val]? with
      | none =>
        rw [e] at get
        exact .inl ⟨whole (back none),by simp only [open_,get,bind_ok,uncurry_apply_pair],by rw [same]; exact so⟩
      | some x =>
        rw [e] at get
        refine .inl ⟨whole (back (some {x with relocation_target := some m})),
          by simp only [open_,get,bind_ok,find,uncurry_apply_pair],?_⟩
        rw [set_]
        exact so.set fun _ => ⟨r,List.mem_of_getElem? here,(usize _).symm⟩
    · intro v so
      unfold bald_output_section_links.index_section_links_loop1.body
      simp only [next_none,bind_ok,uncurry_apply_pair]
      exact ⟨_,rfl,so⟩
  obtain ⟨l1,second,so1⟩ := one
  have two : ∃ l2, bald_output_section_links.index_section_links_loop2 ⟨os,0⟩ w l1 = ok l2 ∧ Sourced rs.val l2.val := by
    unfold bald_output_section_links.index_section_links_loop2
    refine sweep os _ (fun i v => (i,v)) (fun _ v => Sourced rs.val v.val) _ ?_ ?_ l1 so1
    · intro k r v here so
      obtain ⟨t,whole,back,open_,get,same,set_⟩ := changed v (UScalar.cast .Usize (r.section : Std.U32))
      obtain ⟨m,find⟩ := lookup w r.target
      unfold bald_output_section_links.index_section_links_loop2.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,lift,bald_layout_merge_types.OutputSectionId.index]
      cases e : v.val[(UScalar.cast .Usize (r.section : Std.U32) : Std.Usize).val]? with
      | none =>
        rw [e] at get
        exact .inl ⟨whole (back none),by simp only [open_,get,bind_ok,uncurry_apply_pair],by rw [same]; exact so⟩
      | some x =>
        rw [e] at get
        have keep : x.relocation_target ≠ none → ∃ r' ∈ rs.val, number r'.section = (UScalar.cast .Usize (r.section : Std.U32) : Std.Usize).val :=
          so _ x e
        cases o : x.order_target with
        | none =>
          refine .inl ⟨whole (back (some {x with order_target := some m})),
            by simp [open_,get,o,find],?_⟩
          rw [set_]
          exact so.set keep
        | some _ =>
          refine .inl ⟨whole (back (some x)),by simp [open_,get,o],?_⟩
          rw [set_]
          exact so.set keep
    · intro v so
      unfold bald_output_section_links.index_section_links_loop2.body
      simp only [next_none,bind_ok,uncurry_apply_pair]
      exact ⟨_,rfl,so⟩
  obtain ⟨l2,third,so2⟩ := two
  refine ⟨l2,?_,so2⟩
  simp only [none_,ite_false,make,bind_ok,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default]
  simp only [core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  erw [first]
  simp only [lift,none_,ite_false,bind_ok,bald_output_section_links.SectionLinks.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,make',iter,second,third]

/-! ## Rows -/

/-- The row of an output section. -/
structure OutputRow (l : TailLayout) (id : Id) (o : Std.U32) (r : Shdr) : Prop where
  spelt : r.sh_name = o
  place : ∃ s, l.outsecs.val[number id]? = some s ∧ r.sh_offset = s.offset ∧ r.sh_size = s.size ∧
    r.sh_flags.val &&& 2 = s.flags.val &&& 2 ∧
    ((r.sh_type = s.sh_type ∧ r.sh_addr = s.addr) ∨ ∃ x ∈ l.emit_relocs.val, number x.section = number id)

/-- The parts that choose what a dynamic section links to return something. -/
structure Returns (σ : Type) [Foreign σ] (l : TailLayout) : Prop where
  dynamic : ∀ n, ∃ d, dynamic_links (σ := σ) l n = ok (.Ok d)
  relations : ∀ d k s, ∃ r, relations (σ := σ) l d k s = ok r

theorem allocation (x c : Std.U64) (h : c.val &&& 2 = 0) : (x ||| c).val &&& 2 = x.val &&& 2 := by
  simp [Nat.and_or_distrib_right,h]

theorem order_flag : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by unfold bald_elf_types.SHF_LINK_ORDER; rfl
theorem info_flag : bald_elf_types.SHF_INFO_LINK = ok 64#u64 := by unfold bald_elf_types.SHF_INFO_LINK; rfl

theorem entry (a : bald_elf_types.Arch) : ∃ n, bald_elf_types.Arch.reloc_entry_size a = ok n ∧ True := by
  unfold bald_elf_types.Arch.reloc_entry_size
  refine follow (fun _ => True) (by cases a <;> simp [bald_elf_types.Arch.reloc_format,
    bald_elf_types.Arch.is_32bit,bald_elf_types.Arch.uses_rela]) fun _ _ => ⟨_,rfl,trivial⟩

theorem row (l : TailLayout) (ret : Returns σ l) (d : DynamicLinks) (links : Slice Links) (so : Sourced l.emit_relocs.val links.val)
    (k : Std.Usize) (id : Id) (o : Std.U32) (here : l.order.val[k.val]? = some id) (valid : number id < l.outsecs.val.length)  :
    ∃ r, output_row (σ := σ) l (d,links) k o = ok r ∧ OutputRow l id o r := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨i,read1,v1⟩ := Straight.result (Slice.index_usize_spec l.order k (by simpa using lt))
  obtain rfl : i = id := by rw [v1,← is]
  obtain ⟨s,read2,v2⟩ := Straight.result (Slice.index_usize_spec l.outsecs (UScalar.cast .Usize (i : Std.U32)) (by rw [usize]; simpa using valid))
  have at_ : l.outsecs.val[number i]? = some s := by
    rw [v2,List.getElem?_eq_getElem valid]
    simp [number]
  obtain ⟨⟨a,b,c⟩,rel⟩ := ret.relations d k s
  unfold output_row
  simp only [uncurry_apply_pair,read1,bind_ok,bald_layout_merge_types.OutputSectionId.index,read2,fetched]
  refine follow (fun x : Links => x.relocation_target ≠ none → ∃ r ∈ l.emit_relocs.val, number r.section = number i) ?_ ?_
  · cases e : links.val[(UScalar.cast .Usize (i : Std.U32) : Std.Usize).val]? with
    | none =>
      exact ⟨⟨none,none⟩,by simp [bald_output_section_links.SectionLinks.Insts.CoreDefaultDefault.default,
        core.option.Option.Insts.CoreDefaultDefault.default],fun h => absurd rfl h⟩
    | some y => exact ⟨y,rfl,fun h => usize i ▸ so _ y e h⟩
  intro x from_
  cases target : x.relocation_target with
  | some t =>
    have by_record := from_ (by simp [target])
    refine follow (fun _ => True) (by cases l.arch <;> simp [bald_elf_types.Arch.uses_rela]) fun b _ => ?_
    refine follow (fun _ => True) (by cases b <;> simp) fun _ _ => ?_
    simp only [bald_address_domains.FileOffset.get,bind_ok]
    refine follow (fun _ => True) (entry l.arch) fun _ _ => ?_
    exact ⟨_,rfl,rfl,s,at_,rfl,rfl,rfl,.inr by_record⟩
  | none =>
    simp only [rel,bind_ok,uncurry_apply_pair]
    refine follow (fun f : Std.U64 × Std.U32 => f.1.val &&& 2 = s.flags.val &&& 2) ?_ ?_
    · cases x.order_target with
      | none => exact ⟨_,rfl,rfl⟩
      | some t => exact ⟨(s.flags ||| 128#u64,t),by simp only [order_flag,bind_ok,lift],allocation _ _ (by decide)⟩
    rintro ⟨f,y⟩ same
    simp only [bind_ok,uncurry_apply_pair,lift]
    refine follow (fun _ => True) (by split <;> simp) fun info _ => ?_
    refine follow (fun g : Std.U64 => g.val &&& 2 = s.flags.val &&& 2) ?_ ?_
    · split
      · refine follow (fun _ => True) (by split <;> simp) fun b _ => ?_
        split
        · exact ⟨f ||| 64#u64,by simp only [info_flag,bind_ok],(allocation _ _ (by decide)).trans same⟩
        · exact ⟨f,rfl,same⟩
      · exact ⟨f,rfl,same⟩
    intro g same'
    simp only [bald_address_domains.FileOffset.get,bind_ok,core.num.U64.isolate_lowest_one]
    split
    · exact ⟨_,rfl,rfl,s,at_,rfl,rfl,same',.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,rfl,rfl,s,at_,rfl,rfl,same',.inl ⟨rfl,rfl⟩⟩

theorem rows (l : TailLayout) (ret : Returns σ l) (d : DynamicLinks) (links : Slice Links) (so : Sourced l.emit_relocs.val links.val)
    (v : alloc.vec.Vec Shdr) (names : Slice Std.U32) (size : names.val.length = l.order.val.length)
    (valid : ∀ id ∈ l.order.val, number id < l.outsecs.val.length) (few : v.val.length + l.order.val.length < 2 ^ 32) :
    ∃ (w : alloc.vec.Vec Shdr) (new : List Shdr), push_outputs (σ := σ) v l (d,links) names = ok w ∧ w.val = v.val ++ new ∧ new.length = l.order.val.length ∧
      ∀ (k : Nat) id o r, l.order.val[k]? = some id → names.val[k]? = some o → new[k]? = some r → OutputRow l id o r := by
  unfold push_outputs
  simp only [uncurry_apply_pair,core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  unfold push_outputs_loop
  let I (k : Nat) (w : alloc.vec.Vec Shdr) : Prop := ∃ new : List Shdr, w.val = v.val ++ new ∧ new.length = k ∧
    ∀ (k : Nat) id o r, l.order.val[k]? = some id → names.val[k]? = some o → new[k]? = some r → OutputRow l id o r
  suffices all : ∀ n (i : Std.Usize) (w : alloc.vec.Vec Shdr), names.val.length - i.val = n → i.val ≤ names.val.length → I i.val w →
      ∃ z, loop (fun (x : _ × _) => push_outputs_loop.body (σ := σ) l l.arch l.lld l.dynamic_tables l.plt_relocations l.verneed_count
        l.verdef_count d links x.1 x.2) (⟨⟨names,i.val⟩,i⟩,w) = ok z ∧ I names.val.length z by
    obtain ⟨w,run,new,is,n,each⟩ := all _ 0#usize v rfl (Nat.zero_le _) ⟨[],by simp,rfl,by simp⟩
    exact ⟨w,new,run,is,n.trans size,each⟩
  intro n
  induction n with
  | zero =>
    intro i w left le inv
    have done_ : i.val = names.val.length := by omega
    refine ⟨w,?_,done_ ▸ inv⟩
    rw [loop.eq_def]
    simp [push_outputs_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,done_,next_none]
  | succ n ih =>
    rintro i w left le ⟨new,is,count,each⟩
    have lt : i.val < names.val.length := by omega
    have here := List.getElem?_eq_getElem lt
    have at_ := List.getElem?_eq_getElem (size ▸ lt : i.val < l.order.val.length)
    obtain ⟨j,up,up',vj⟩ := Straight.plusSize i 1#usize (by have := names.property; scalar_tac)
    have vj : j.val = i.val + 1 := by simpa using vj
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨⟨names,i.val⟩,i⟩ =
        ok (some (i,names.val[i.val]),⟨⟨names,j.val⟩,j⟩) := by
      simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,next_some here,bind_ok,uncurry_apply_pair,up,up',vj]
    obtain ⟨r,run,good⟩ := row l ret d links so i _ names.val[i.val] at_ (valid _ (List.getElem_mem _))
    obtain ⟨x,push,isx⟩ := Straight.result (alloc.vec.Vec.push_spec w r (by have := congrArg List.length is; simp at this; scalar_tac))
    have isx : x.val = w.val ++ [r] := by simpa using isx
    obtain ⟨z,rest,inv⟩ := ih j x (by omega) (by omega) ⟨new ++ [r],by rw [isx,is,List.append_assoc],by simp [count,vj],by
      intro k id o r' a b c
      rw [List.getElem?_append] at c
      split at c
      · exact each k id o r' a b c
      · rename_i ge
        have : k = i.val := by
          by_contra ne
          rw [List.getElem?_eq_none (by simp; omega)] at c
          cases c
        subst this
        rw [count,Nat.sub_self] at c
        rw [at_] at a
        rw [here] at b
        cases a; cases b; cases c
        exact good⟩
    refine ⟨z,?_,inv⟩
    have round : push_outputs_loop.body (σ := σ) l l.arch l.lld l.dynamic_tables l.plt_relocations l.verneed_count
        l.verdef_count d links ⟨⟨names,i.val⟩,i⟩ w = ok (.cont (⟨⟨names,j.val⟩,j⟩,x)) := by
      simp only [push_outputs_loop.body,next,bind_ok,uncurry_apply_pair]
      change Std.bind (output_row (σ := σ) l (d,links) i names.val[i.val]) (fun s => Std.bind (alloc.vec.Vec.push w s) fun t =>
        ok (ControlFlow.cont (_,t))) = _
      rw [run,bind_ok,push,bind_ok]
    rw [loop.eq_def]
    simp only [round,bind_ok]
    exact rest

/-- A table that only a reader of section headers finds. -/
structure SideRow (l : TailLayout) (plan : SectionHeaderPlan) (r : Shdr) : Prop where
  flags : r.sh_flags.val = 0
  kind : r.sh_type.val = 2 ∨ r.sh_type.val = 3 ∨ r.sh_type.val = 18
  spelt : some r.sh_name = plan.symtab_name ∨ some r.sh_name = plan.strtab_name ∨ some r.sh_name = plan.symtab_shndx.map (·.name)

def one {α} (o : Option α) : Nat := if o.isSome then 1 else 0

theorem push_row (v : alloc.vec.Vec Shdr) (r : Shdr) (few : v.val.length < 2 ^ 32 - 1) :
    ∃ w, alloc.vec.Vec.push v r = ok w ∧ w.val = v.val ++ [r] := by
  simpa using Straight.result (alloc.vec.Vec.push_spec v r (by scalar_tac))

theorem side (l : TailLayout) (plan : SectionHeaderPlan) (n : bald_output_section_links.SectionNumbering) (t : SymbolTables)
    (v : alloc.vec.Vec Shdr) (few : v.val.length < 2 ^ 32 - 4) :
    ∃ (w : alloc.vec.Vec Shdr) (new : List Shdr), push_tables v l.arch n (plan.symtab_name,plan.strtab_name,plan.symtab_shndx) t = ok w ∧ w.val = v.val ++ new ∧
      new.length = one plan.symtab_name + one plan.strtab_name + one plan.symtab_shndx ∧ ∀ r ∈ new, SideRow l plan r := by
  have word : ∃ x, bald_elf_types.Arch.word_size l.arch = ok x := by
    unfold bald_elf_types.Arch.word_size
    cases l.arch <;> simp [bald_elf_types.Arch.is_32bit]
  have width : ∃ x, bald_layout_placement.sym_size l.arch = ok x := by
    unfold bald_layout_placement.sym_size
    cases l.arch <;> simp [bald_elf_types.Arch.is_32bit]
  obtain ⟨a,word⟩ := word
  obtain ⟨b,width⟩ := width
  unfold push_tables
  simp only [uncurry_apply_pair,word,width,bind_ok]
  let P (n : Nat) (w : alloc.vec.Vec Shdr) : Prop := ∃ new : List Shdr, w.val = v.val ++ new ∧ new.length = n ∧ ∀ r ∈ new, SideRow l plan r
  suffices h : ∃ w, _ = ok w ∧ P (one plan.symtab_name + one plan.strtab_name + one plan.symtab_shndx) w by
    obtain ⟨w,run,new,is⟩ := h
    exact ⟨w,new,run,is⟩
  have more {n w r} (p : P n w) (le : n ≤ 3) (good : SideRow l plan r) : ∃ x, alloc.vec.Vec.push w r = ok x ∧ P (n+1) x := by
    obtain ⟨new,is,count,all⟩ := p
    obtain ⟨x,run,isx⟩ := push_row w r (by rw [is,List.length_append]; omega)
    exact ⟨x,run,new ++ [r],by rw [isx,is,List.append_assoc],by simp [count],by
      intro y mem
      rcases List.mem_append.mp mem with h | h
      · exact all y h
      · rw [List.mem_singleton.mp h]; exact good⟩
  have least {α} (o : Option α) : one o ≤ 1 := by unfold one; split <;> omega
  refine follow (fun x : alloc.vec.Vec Shdr × _ × SymbolTables => P (one plan.symtab_name) x.1) ?_ ?_
  · cases e : plan.symtab_name with
    | none => exact ⟨(v,n,t),rfl,[],by simp,rfl,by simp⟩
    | some o =>
      obtain ⟨x,run,p⟩ := more (n := 0) (w := v) (r := ⟨o,bald_elf_types.SHT_SYMTAB,BLANK.sh_flags,BLANK.sh_addr,t.symtab_off,
        t.symtab_size,n.strtab,t.first_global,a,b⟩) ⟨[],by simp,rfl,by simp⟩ (by decide)
        ⟨by simp [BLANK],by simp [bald_elf_types.SHT_SYMTAB],.inl e.symm⟩
      exact ⟨(x,n,t),by simp only [run,bind_ok],p⟩
  rintro ⟨w,m,u⟩ p
  simp only [uncurry_apply_pair]
  refine follow (P (one plan.symtab_name + one plan.strtab_name)) ?_ ?_
  · cases e : plan.strtab_name with
    | none => exact ⟨w,rfl,p⟩
    | some o => exact more p (by have := least plan.symtab_name; omega) ⟨by simp [BLANK],by simp [bald_elf_types.SHT_STRTAB],.inr (.inl e.symm)⟩
  intro x p
  cases e : plan.symtab_shndx with
  | none => exact ⟨x,rfl,p⟩
  | some o =>
    exact more p (by have := least plan.symtab_name; have := least plan.strtab_name; omega)
      ⟨by simp [BLANK],by simp [bald_elf_types.SHT_SYMTAB_SHNDX],.inr (.inr (by simp [e]))⟩

/-! ## The table -/

/-- The header table: an empty row, the output sections, the symbol tables and the names. -/
structure Table (l : TailLayout) (plan : SectionHeaderPlan) (rows : List Shdr) : Prop where
  parts : ∃ first outs side last, rows = first :: (outs ++ side ++ [last]) ∧
    (first.sh_type.val = 0 ∧ first.sh_flags.val = 0 ∧ first.sh_name.val = 0) ∧
    first.sh_size.val = (if 0xff00 ≤ rows.length then rows.length else 0) ∧
    first.sh_link.val = (if 0xff00 ≤ rows.length - 1 then rows.length - 1 else 0) ∧
    outs.length = l.order.val.length ∧
    (∀ (k : Nat) id o r, l.order.val[k]? = some id → plan.name_offsets.val[k]? = some o → outs[k]? = some r → OutputRow l id o r) ∧
    side.length = one plan.symtab_name + one plan.strtab_name + one plan.symtab_shndx ∧ (∀ r ∈ side, SideRow l plan r) ∧
    last.sh_type.val = 3 ∧ last.sh_flags.val = 0 ∧ last.sh_name = plan.shstrtab_name ∧ last.sh_offset = plan.shstrtab_off ∧
    last.sh_size.val = plan.shstrtab.val.length

theorem inside (l : TailLayout) (valid : ∀ id ∈ l.order.val, number id < l.outsecs.val.length) : in_range l = ok true := by
  unfold in_range in_range_loop
  rw [iter,bind_ok]
  obtain ⟨c,run,rfl⟩ := sweep l.order (fun i => in_range_loop.body l i) (fun i (_ : Unit) => i) (fun _ _ => True) (· = true)
    (by
      intro k id _ here _
      have ok_ := valid id (List.mem_of_getElem? here)
      have : ¬(UScalar.cast .Usize (id : Std.U32) : Std.Usize) ≥ Slice.len l.outsecs := by
        change ¬(Slice.len l.outsecs).val ≤ (UScalar.cast .Usize (id : Std.U32) : Std.Usize).val
        rw [usize,Slice.len_val]
        exact Nat.not_le.mpr ok_
      refine .inl ⟨(),?_,trivial⟩
      unfold in_range_loop.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,bald_layout_merge_types.OutputSectionId.index,this,ite_false])
    (by
      intro _ _
      unfold in_range_loop.body
      simp only [next_none,bind_ok,uncurry_apply_pair]
      exact ⟨_,rfl,rfl⟩) () trivial
  exact run

theorem table (l : TailLayout) (plan : SectionHeaderPlan) (t : SymbolTables) (ret : Returns σ l)
    (size : plan.name_offsets.val.length = l.order.val.length) (valid : ∀ id ∈ l.order.val, number id < l.outsecs.val.length)
    (few : l.order.val.length < 2 ^ 31) (sources : l.emit_relocs.val.length + l.link_order_targets.val.length ≤ Std.Usize.max) :
    ∃ rows, bald_output_section_headers.headers (σ := σ) l plan t = ok (.Ok rows) ∧ Table l plan rows.val := by
  have same : Slice.len plan.name_offsets = Slice.len l.order := UScalar.eq_of_val_eq (by simpa using size)
  have numbering : ∃ n, bald_output_section_links.SectionNumbering.new (Slice.len l.order) = ok (.Ok n) ∧ n.output_count = Slice.len l.order := by
    have five : ∃ z, Usize.checked_add (Slice.len l.order) 5#usize = some z ∧ z.val = l.order.val.length + 5 := by
      have spec := Usize.checked_add_bv_spec (Slice.len l.order) 5#usize
      cases h : Usize.checked_add (Slice.len l.order) 5#usize with
      | none => rw [h] at spec; simp at spec; scalar_tac
      | some z => rw [h] at spec; exact ⟨z,rfl,by simpa using spec.2.1⟩
    obtain ⟨z,add_,vz⟩ := five
    obtain ⟨w,run,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec z)
    obtain ⟨y,is,vy⟩ := wide.1 (by scalar_tac)
    subst is
    clear wide
    obtain ⟨a,one_,one',_⟩ := Straight.minus32 y 4#u32 (by simp; omega)
    obtain ⟨b,two,two',_⟩ := Straight.minus32 y 3#u32 (by simp; omega)
    exact ⟨⟨Slice.len l.order,a,b⟩,by simp only [bald_output_section_links.SectionNumbering.new,lift,bind_ok,add_,
      core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,run,
      core.result.Result.map_err,one_,one',two,two'],rfl⟩
  obtain ⟨n,numbers,out⟩ := numbering
  obtain ⟨d,dynamic⟩ := ret.dynamic n
  obtain ⟨links,link,so⟩ := linked (Slice.len l.outsecs) l.order n l.emit_relocs l.link_order_targets
    (by simpa using valid) (by rw [out]; simp; omega) sources
  obtain ⟨c,cap,cap',_⟩ := Straight.plusSize (Slice.len l.order) 5#usize (by simp; scalar_tac)
  let v0 : alloc.vec.Vec Shdr := alloc.vec.Vec.with_capacity Shdr c
  have zero : v0.val = [] := rfl
  obtain ⟨v1,run1,e1⟩ := push_row v0 BLANK (by rw [zero]; decide)
  rw [zero,List.nil_append] at e1
  obtain ⟨v2,outs,run2,e2,n2,each⟩ := rows l ret d (alloc.vec.Vec.deref links) (by simpa [alloc.vec.Vec.deref] using so) v1 plan.name_offsets size valid
    (by rw [e1]; simp; omega)
  have s2 : v2.val.length = 1 + l.order.val.length := by rw [e2,e1,List.length_append,n2]; rfl
  obtain ⟨v3,sides,run3,e3,n3,all⟩ := side l plan n t v2 (by omega)
  have least {α} (o : Option α) : one o ≤ 1 := by unfold one; split <;> omega
  have b1 := least plan.symtab_name; have b2 := least plan.strtab_name; have b3 := least plan.symtab_shndx
  have s3 : v3.val.length = v2.val.length + sides.length := by rw [e3,List.length_append]
  let last : Shdr := ⟨plan.shstrtab_name,bald_elf_types.SHT_STRTAB,BLANK.sh_flags,BLANK.sh_addr,plan.shstrtab_off,
    UScalar.cast .U64 (Slice.len plan.shstrtab),BLANK.sh_link,BLANK.sh_info,1#u64,BLANK.sh_entsize⟩
  obtain ⟨v4,run4,e4⟩ := push_row v3 last (by omega)
  have s4 : v4.val.length = v3.val.length + 1 := by rw [e4,List.length_append]; rfl
  have whole : v4.val = BLANK :: (outs ++ sides ++ [last]) := by rw [e4,e3,e2,e1]; simp
  have vlast : last.sh_size.val = plan.shstrtab.val.length := by
    change (UScalar.cast .U64 (Slice.len plan.shstrtab)).val = _
    rw [UScalar.cast_val_eq,Slice.len_val]
    exact Nat.mod_eq_of_lt (length64 plan.shstrtab)
  have len4 : (alloc.vec.Vec.len v4).val = v4.val.length := by simp
  obtain ⟨m,minus,minus',vm⟩ := Straight.minusSize (alloc.vec.Vec.len v4) 1#usize (by rw [len4]; scalar_tac)
  have vm : m.val = v4.val.length - 1 := by simpa using vm
  have wide : (core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val = 0xff00 := by
    simp [bald_elf_types.SHN_LORESERVE]
  -- Changing the first row.
  have first (v : alloc.vec.Vec Shdr) (r : Shdr) (rest : List Shdr) (h : v.val = r :: rest) : ∃ back,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Shdr) v 0#usize = ok (r,back) ∧ ∀ x, (back x).val = x :: rest := by
    obtain ⟨⟨a,back⟩,run,is,isb⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v 0#usize (by simp [h]))
    refine ⟨back,?_,fun x => ?_⟩
    · rw [alloc.vec.Vec.index_mut_slice_index]
      refine run.trans ?_
      rw [is]
      simp [h]
    · rw [isb]; simp [h]
  let r1 : Shdr := if 0xff00 ≤ v4.val.length then {BLANK with sh_size := UScalar.cast .U64 (alloc.vec.Vec.len v4)} else BLANK
  have five : ∃ v5, (if alloc.vec.Vec.len v4 ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE then
      Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Shdr) v4 0#usize) (uncurry fun s back =>
        ok (back {s with sh_size := UScalar.cast .U64 (alloc.vec.Vec.len v4)})) else ok v4) = ok v5 ∧
      v5.val = r1 :: (outs ++ sides ++ [last]) := by
    by_cases big : 0xff00 ≤ v4.val.length
    · have big' : alloc.vec.Vec.len v4 ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE := by
        change (core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val ≤ (alloc.vec.Vec.len v4).val
        rw [wide,len4]; exact big
      obtain ⟨back,run,is⟩ := first v4 BLANK _ whole
      exact ⟨back {BLANK with sh_size := UScalar.cast .U64 (alloc.vec.Vec.len v4)},
        by simp only [big',ite_true,run,bind_ok,uncurry_apply_pair],by rw [is]; simp [r1,big]⟩
    · have big' : ¬alloc.vec.Vec.len v4 ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE := by
        change ¬(core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val ≤ (alloc.vec.Vec.len v4).val
        rw [wide,len4]; exact big
      exact ⟨v4,by simp only [big',ite_false],by rw [whole]; simp [r1,big]⟩
  obtain ⟨v5,run5,e5⟩ := five
  have size1 : r1.sh_size.val = (if 0xff00 ≤ v4.val.length then v4.val.length else 0) := by
    by_cases big : 0xff00 ≤ v4.val.length
    · simp only [r1,big,ite_true]
      rw [UScalar.cast_val_eq,len4]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    · simp [r1,big,BLANK]
  have plain : r1.sh_type.val = 0 ∧ r1.sh_flags.val = 0 ∧ r1.sh_name.val = 0 ∧ r1.sh_link.val = 0 := by
    by_cases big : 0xff00 ≤ v4.val.length <;> simp [r1,big,BLANK]
  suffices h : ∃ y, bald_output_section_headers.headers (σ := σ) l plan t = ok y ∧ ∃ rows, y = .Ok rows ∧ Table l plan rows.val by
    obtain ⟨_,run,rows,rfl,good⟩ := h
    exact ⟨rows,run,good⟩
  unfold bald_output_section_headers.headers
  simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false,inside l valid,bind_ok,ite_true,numbers,
    core.result.Result.Insts.CoreOpsTry.branch,dynamic,link,cap,cap',lift]
  erw [run1]
  simp only [bind_ok,run2,run3]
  erw [run4]
  simp only [bind_ok,minus,minus']
  refine follow (fun v5 : alloc.vec.Vec Shdr => v5.val = r1 :: (outs ++ sides ++ [last])) ⟨v5,run5,e5⟩ ?_
  clear run5 e5 v5
  intro v5 e5
  by_cases big : 0xff00 ≤ v4.val.length - 1
  · have big' : m ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE := by
      change (core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val ≤ m.val
      rw [wide,vm]; exact big
    obtain ⟨q,run,ok_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec m)
    obtain ⟨x,is,vx⟩ := ok_.1 (by rw [vm]; scalar_tac)
    subst is
    clear ok_
    obtain ⟨back,run6,e6⟩ := first v5 r1 _ e5
    refine ⟨_,by simp only [big',ite_true,run,bind_ok,core.result.Result.map_err,run6,uncurry_apply_pair],
      back {r1 with sh_link := x},rfl,⟨_,outs,sides,last,e6 _,⟨plain.1,plain.2.1,plain.2.2.1⟩,?_,?_,
      n2,each,n3,all,by simp [last,bald_elf_types.SHT_STRTAB],by simp [last,BLANK],rfl,rfl,vlast⟩⟩
    · have : (back {r1 with sh_link := x}).val.length = v4.val.length := by rw [e6,whole]; rfl
      rw [this]; exact size1
    · have : (back {r1 with sh_link := x}).val.length = v4.val.length := by rw [e6,whole]; rfl
      rw [this,ite_eq_left big]
      exact vx.trans vm
  · have big' : ¬m ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE := by
      change ¬(core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val ≤ m.val
      rw [wide,vm]; exact big
    have same_ : v5.val.length = v4.val.length := by rw [e5,whole]; rfl
    refine ⟨_,by simp only [big',ite_false],v5,rfl,⟨r1,outs,sides,last,e5,⟨plain.1,plain.2.1,plain.2.2.1⟩,?_,?_,
      n2,each,n3,all,by simp [last,bald_elf_types.SHT_STRTAB],by simp [last,BLANK],rfl,rfl,vlast⟩⟩
    · rw [same_]; exact size1
    · rw [same_,ite_eq_right big]; exact plain.2.2.2

#print axioms table
end SectionRows
