import OutputDynRelocs
import IteratorIndex
import LinkFields
import LoopRounds
import Straight

/-! The relocations with which the loader chooses indirect functions (`write_iplt` in `bald-output-dyn-relocs`), for x86-64. They follow those of the PLT, so a resolver can call it.
`IpltRecords` says what one of them does for its stub. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_relocs
open Relr.Dynamic.Extracted (enumerate advance stop stepEnum)
open LinkBytes (bytes)
namespace LoaderIplt
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

abbrev Rela := bald_elf_abi.Rela
abbrev Layout (σ : Type) [Foreign σ] := bald_output_dyn_records.context.RelocationLayout (σ := σ)
abbrev Dynamic (σ : Type) [Foreign σ] := bald_output_dyn_records.context.RelocationInfo (σ := σ)
abbrev Section := bald_layout_merge_types.OutputSection
abbrev Image := bald_parallel_write.image.ImageMut

/-- The number in the eight bytes from `p`. -/
def word (l : List Std.U8) (p : Nat) : Nat := Stub.unsigned (Stub.field l p 8)

/-- `bytemuck` casts a relocation to its three numbers, which x86-64 stores with the low byte first. -/
def Casts (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ r : Rela, ∃ b,
  bytemuck.bytes_of (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_elf_abi.Rela.Insts.BytemuckPodPod) r = ok b ∧ b.val.length = 24 ∧
    word b.val 0 = r.r_offset.val ∧ word b.val 8 = r.r_info.val ∧ word b.val 16 = (r.r_addend.val % 2^64).toNat

/-- The bytes from `p` to `p+n` are `b`, and no other byte differs. -/
structure Stored (old new : List Std.U8) (p : Nat) (b : List Std.U8) : Prop where
  long : new.length = old.length
  own : ∀ j < b.length, new[p+j]? = b[j]?
  rest : ∀ j, j < p ∨ p+b.length ≤ j → new[j]? = old[j]?

/-- One relocation goes to its place, and the next one starts after it. -/
theorem put_is (casts : Casts σ) {layout : Layout σ} (x64 : layout.arch = .X86_64) (out : Image) (at_ : Std.Usize) (r : Rela) (room : at_.val+24 ≤ out.bytes.ptr.val.length) :
    ∃ out' next b, layout.put out at_ r = ok (.Ok (),out',next) ∧ next.val = at_.val+24 ∧ Stored out.bytes.ptr.val out'.bytes.ptr.val at_.val b ∧ b.length = 24 ∧
      word b 0 = r.r_offset.val ∧ word b 8 = r.r_info.val ∧ word b 16 = (r.r_addend.val % 2^64).toNat := by
  obtain ⟨b,cast_,long,w0,w1,w2⟩ := casts r
  obtain ⟨n,old,back,new,sum,sum',cut,copy,put,is⟩ := LeFields.store out.bytes.ptr b at_ 24#usize long room
  have vn : n.val = at_.val+24 := by
    obtain ⟨m,run,_,vm⟩ := Straight.plusSize at_ 24#usize (by have := out.bytes.ptr.property; change at_.val+24 ≤ _; omega)
    rw [Result.ok_injective (sum.symm.trans run)]; exact vm
  have cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut {start := at_, «end» := n} out.bytes.ptr = ok (old,back) := cut
  have narrow : bald_elf_types.Arch.is_32bit (.X86_64 : bald_elf_types.Arch) = ok false := by simp [bald_elf_types.Arch.is_32bit]
  refine ⟨⟨{ out.bytes with ptr := new }⟩,n,b.val,?_,vn,?_,long,w0,w1,w2⟩
  · simp only [bald_output_dyn_records.context.RelocationLayout.put,x64,narrow,bind_ok,Bool.false_eq_true,ite_false,sum,sum',lift,
      bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut,cut,cast_]
    simp only [uncurry,bind_ok,copy,put]
  · have split : new.val = out.bytes.ptr.val.take at_.val ++ b.val ++ out.bytes.ptr.val.drop (at_.val+24) := by
      have fits : min b.val.length (out.bytes.ptr.val.length-at_.val) = 24 := by omega
      rw [is]
      simp only [List.setSlice!,fits]
      rw [List.take_of_length_le (l := b.val) (by omega)]
    have first : (out.bytes.ptr.val.take at_.val).length = at_.val := by simp; omega
    refine ⟨by rw [is]; simp,fun j lt => ?_,fun j far => ?_⟩
    · show new.val[at_.val+j]? = _
      rw [split,List.append_assoc,List.getElem?_append_right (by omega),first,Nat.add_sub_cancel_left,List.getElem?_append_left lt]
    · show new.val[j]? = _
      rw [long] at far
      rw [split]
      rcases far with low | high
      · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
      · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
        congr 1; simp; omega

/-- What the loop has written after `rs`, whose first is number `i`, from `p` on. -/
structure Rows (old new : List Std.U8) (p g i : Nat) (rs : List Std.U64) : Prop where
  long : new.length = old.length
  rest : ∀ j, j < p ∨ p+24*rs.length ≤ j → new[j]? = old[j]?
  row : ∀ k r, rs[k]? = some r → word new (p+24*k) = g+8*(i+k) ∧ word new (p+24*k+8) = 37 ∧ word new (p+24*k+16) = r.val

theorem word_same {a b : List Std.U8} {p q : Nat} (h : ∀ j < 8, a[p+j]? = b[q+j]?) : word a p = word b q := by
  have : Stub.field a p 8 = Stub.field b q 8 := by
    apply List.ext_getElem?
    intro j
    simp only [Stub.field,List.getElem?_take,List.getElem?_drop]
    split
    · exact h j ‹_›
    · rfl
  rw [word,word,this]

theorem record_is (g : bald_iplt_table.Igot) (i : Std.Usize) (kind : Std.U32) (resolver : Std.U64) (eight : g.word.val = 8) (room : g.address.val+8*i.val < 2^64) :
    ∃ r, g.record i kind resolver = ok r ∧ r.r_offset.val = g.address.val+8*i.val ∧ r.r_info.val = kind.val ∧ (r.r_addend.val % 2^64).toNat = resolver.val := by
  have cast_ : (UScalar.cast .U64 i).val = i.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have := i.hBounds
    rcases System.Platform.numBits_eq with bits | bits <;> simp only [UScalarTy.numBits,bits] at this ⊢ <;> omega
  obtain ⟨n,mul,mul',vn⟩ := Straight.times64 (UScalar.cast .U64 i) g.word (by rw [cast_,eight]; scalar_tac)
  rw [cast_,eight] at vn
  obtain ⟨a,add,add',va⟩ := Straight.plus64 g.address n (by rw [vn]; scalar_tac)
  refine ⟨⟨a,core.convert.num.FromU64U32.from kind,UScalar.hcast .I64 resolver⟩,?_,by rw [va,vn,Nat.mul_comm],by simp,?_⟩
  · have both := And.intro mul mul'
    have both' := And.intro add add'
    simp only [bald_iplt_table.Igot.record,bald_iplt_table.Igot.slot,lift,bind_ok,both,both']
  · have small : resolver.val < 2^64 := resolver.hBounds
    have same : (UScalar.hcast .I64 resolver : Std.I64).val = Int.bmod resolver.val (2^64) := by simp [UScalar.hcast_val_eq]
    have wrapped : Int.bmod resolver.val (2^64) % ((2^64 : Nat) : Int) = resolver.val := by
      rw [Int.bmod_emod]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast small)
    show ((UScalar.hcast .I64 resolver : Std.I64).val % ((2^64 : Nat) : Int)).toNat = _
    rw [same,wrapped]
    exact Int.toNat_natCast _

/-- The loop writes a relocation for each resolver, in order. -/
theorem loop_is (casts : Casts σ) {layout : Layout σ} (x64 : layout.arch = .X86_64) {f : bald_layout_types.IfuncSections} (g : bald_iplt_table.Igot) (eight : g.word.val = 8) :
    ∀ (rs : List Std.U64) (i : Std.Usize) (out : Image) (at_ : Std.Usize), layout.iplt_resolvers.val.drop i.val = rs → at_.val+24*rs.length ≤ out.bytes.ptr.val.length →
      g.address.val+8*(i.val+rs.length) ≤ 2^64 →
      ∃ out', write_iplt_loop (enumerate layout.iplt_resolvers i) out layout.compare_reused layout.cet layout.arch layout.lld
          layout.outsecs layout.placements layout.got layout.got_addr layout.got_sec layout.iplt_resolvers layout.iplt f layout.eh layout.abs64_sites
          layout.auth_data_sites layout.global_flags layout.merge layout.values layout.tls_base layout.pie layout.shared
          layout.addends layout.deletions g at_ = ok (out',none) ∧ Rows out.bytes.ptr.val out'.bytes.ptr.val at_.val g.address.val i.val rs := by
  intro rs
  induction rs with
  | nil =>
    intro i out at_ here _ _
    refine ⟨{ bytes := { out.bytes with borrow := () } },?_,rfl,fun _ _ => rfl,fun _ _ no => by simp at no⟩
    unfold write_iplt_loop
    have over : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) (enumerate layout.iplt_resolvers i) = _ := stop _ i here
    exact LoopRounds.last (by simp only [write_iplt_loop.body,over,bind_ok,uncurry])
  | cons r rs ih =>
    intro i out at_ here room slots
    rw [List.length_cons] at room slots
    obtain ⟨j,-,vj,next,rest,-⟩ := stepEnum layout.iplt_resolvers i r rs here
    obtain ⟨x,made,offset,info,addend⟩ := record_is g i 37#u32 r eight (by omega)
    obtain ⟨mid,n,b,put,vn,stored,long,w0,w1,w2⟩ := put_is casts (layout := { layout with ifunc_sections := some f }) x64 out at_ x (by omega)
    obtain ⟨out',run,done⟩ := ih j mid n rest (by rw [stored.long]; omega) (by omega)
    have kind : bald_elf_arch_dynamic.r_irelative (σ := σ) .X86_64 = ok 37#u32 := by
      simp only [bald_elf_arch_dynamic.r_irelative,bald_elf_arch_dynamic.dynamic,bind_ok]
      with_unfolding_all rfl
    refine ⟨out',?_,?_⟩
    · unfold write_iplt_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) (enumerate layout.iplt_resolvers i) = _ := next
      rw [x64] at put
      simp only [write_iplt_loop.body,uncurry,next,bind_ok,x64,kind,made,put,core.result.Result.Insts.CoreOpsTry.branch]
    · refine ⟨done.long.trans stored.long,fun k far => ?_,fun k y at_y => ?_⟩
      · rw [List.length_cons] at far
        rw [done.rest k (by omega),stored.rest k (by omega)]
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at at_y
          subst at_y
          have own (q : Nat) (small : q+8 ≤ 24) : word out'.bytes.ptr.val (at_.val+q) = word b q := word_same fun t lt => by
            rw [done.rest _ (by omega),Nat.add_assoc,stored.own _ (by omega)]
          simp only [Nat.mul_zero,Nat.add_zero]
          refine ⟨?_,?_,?_⟩
          · rw [show at_.val = at_.val+0 from rfl,own 0 (by decide),w0,offset]
          · rw [own 8 (by decide),w1,info]; rfl
          · rw [own 16 (by decide),w2,addend]
        | succ k =>
          have := done.row k y (by simpa using at_y)
          rw [vn,vj] at this
          rw [show at_.val+24*(k+1) = at_.val+24+24*k by omega,show i.val+(k+1) = i.val+1+k by omega]
          exact this

/-- How many relocations of `.rela.plt` come first: those of the PLT, and those of the descriptors of thread-local variables. -/
def before (dynamic : Dynamic σ) : Nat := dynamic.plt_symbol_count.val+(dynamic.tlsdesc.elim 0 (·.count.val))

omit [Calls σ] in
theorem count_is (dynamic : Dynamic σ) : ∃ n, core.option.Option.map_or write_iplt.closure.Insts.CoreOpsFunctionFnOnceTupleShared5LayoutU64 dynamic.tlsdesc 0#u64 () = ok n ∧
    n.val = dynamic.tlsdesc.elim 0 (·.count.val) := by
  cases dynamic.tlsdesc with
  | none => exact ⟨0#u64,rfl,rfl⟩
  | some x => exact ⟨x.count,rfl,rfl⟩

theorem cast_ {i : Std.Usize} : (UScalar.cast .U64 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  have := i.hBounds
  rcases System.Platform.numBits_eq with bits | bits <;> simp only [UScalarTy.numBits,bits] at this ⊢ <;> omega

theorem at_section {s : Slice (Section)} {id : bald_layout_merge_types.OutputSectionId} {x : Section} (h : s.val[id.val]? = some x) :
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index s id = ok x := by
  have same : (UScalar.cast .Usize id : Std.Usize).val = id.val := by simp
  simp only [SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index,bald_layout_merge_types.OutputSectionId.index,bind_ok,
    Slice.index_usize,Slice.getElem?_Usize_eq,same,h]

variable {layout : Layout σ} {dynamic : Dynamic σ} {out : Image} {p : bald_layout_merge_types.OutputSectionId} {f : bald_layout_types.IfuncSections} {rela igot_ : Section}

/-- **The table of the PLT then has a relocation for each indirect function**: that for the word of stub `k` gives the address of its resolver. No other byte of the file changes. -/
theorem written (casts : Casts σ) (x64 : layout.arch = .X86_64) (plt : dynamic.rela_plt_sec = some p) (sections : layout.ifunc_sections = some f) (apart : f.in_rela_dyn = false)
    (none_ : f.rela_iplt = none) (at_p : layout.outsecs.val[p.val]? = some rela) (bits : rela.sh_type ≠ 8#u32) (at_g : layout.outsecs.val[f.igot.val]? = some igot_)
    (room : rela.offset.val+24*before dynamic+24*layout.iplt_resolvers.val.length ≤ out.bytes.ptr.val.length)
    (slots : igot_.addr.val+8*layout.iplt_resolvers.val.length ≤ 2^64) :
    ∃ out', write_iplt out layout dynamic = ok (.Ok (),out') ∧
      Rows out.bytes.ptr.val out'.bytes.ptr.val (rela.offset.val+24*before dynamic) igot_.addr.val 0 layout.iplt_resolvers.val := by
  by_cases empty : layout.iplt_resolvers.val = []
  · have none_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok true := by simp [core.slice.Slice.is_empty,empty]
    refine ⟨{ bytes := { out.bytes with borrow := () } },by simp only [write_iplt,plt,none_,bind_ok,ite_true],rfl,fun _ _ => rfl,fun k r no => ?_⟩
    rw [empty] at no; cases no
  have some_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok false := by simp [core.slice.Slice.is_empty,empty]
  have kind : bald_layout_merge_types.OutputSection.is_nobits rela = ok false := by
    simp only [bald_layout_merge_types.OutputSection.is_nobits,bald_elf_types.SHT_NOBITS,bits,decide_false]
  have stride : bald_elf_types.Arch.reloc_entry_size layout.arch = ok 24#u64 := by
    rw [x64]
    simp [bald_elf_types.Arch.reloc_entry_size,bald_elf_types.Arch.reloc_format,bald_elf_types.Arch.uses_rela,bald_elf_types.Arch.is_32bit]
    rfl
  have other : (Aeneas.Std.Discriminant.read_discriminant bald_elf_types.Arch.X86_64 = Aeneas.Std.Discriminant.read_discriminant bald_elf_types.Arch.Ppc64V1) = False := by
    simp [Aeneas.Std.Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have cells : igot layout f.igot = ok ⟨igot_.addr,8#u64⟩ := by
    simp [igot,x64,other,at_section at_g,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,bald_elf_types.Arch.got_entry_size,bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
  obtain ⟨t,tls,vt⟩ := count_is dynamic
  have top : out.bytes.ptr.val.length ≤ Std.Usize.max := out.bytes.ptr.property
  have top64 : Std.Usize.max < 2^64 := by
    simp only [Std.Usize.max,Std.Usize.numBits,UScalar.max,UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have limit : Std.Usize.max+1 = 2^UScalarTy.Usize.numBits := by
    simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have whole : before dynamic = dynamic.plt_symbol_count.val+t.val := by rw [vt]; rfl
  obtain ⟨a,r1,w1,v1⟩ := Straight.plus64 (UScalar.cast .U64 dynamic.plt_symbol_count) t (by rw [cast_]; scalar_tac)
  rw [cast_] at v1
  obtain ⟨b,r2,w2,v2⟩ := Straight.times64 a 24#u64 (by change a.val*24 ≤ _; scalar_tac)
  have v2 : b.val = a.val*24 := v2
  obtain ⟨c,r3,w3,v3⟩ := Straight.plus64 rela.offset b (by scalar_tac)
  have start : (UScalar.cast .Usize c : Std.Usize).val = rela.offset.val+24*before dynamic := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨out',run,rows⟩ := loop_is casts x64 (f := f) ⟨igot_.addr,8#u64⟩ rfl layout.iplt_resolvers.val 0#usize { bytes := { out.bytes with borrow := () } } (UScalar.cast .Usize c)
    rfl (by rw [start]; exact room) (by simpa using slots)
  rw [start] at rows
  refine ⟨{ bytes := { out'.bytes with borrow := () } },?_,rows⟩
  simp only [write_iplt,plt,some_,bind_ok,Bool.false_eq_true,ite_false,sections,apart,none_,core.option.Option.is_some,at_section at_p,kind,stride,cells,lift,tls,r1,w1,r2,w2,
    bald_address_domains.FileOffset.Insts.CoreOpsArithAddU64FileOffset.add,r3,w3,bald_address_domains.FileOffset.get,core.slice.Slice.iter]
  have first : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Std.U64) ⟨layout.iplt_resolvers,0⟩ =
      ok (enumerate layout.iplt_resolvers 0#usize) := rfl
  simp only [Option.isSome_none,Bool.false_eq_true,ite_false,first,bind_ok]
  simp only at run
  simp only [run,bind_ok,uncurry]

/-- **Else the file stays as it is**: without a table for the PLT or indirect functions, or if another table has their relocations. -/
theorem kept (h : dynamic.rela_plt_sec = none ∨ layout.iplt_resolvers.val = [] ∨ layout.ifunc_sections = none ∨ (∃ f, layout.ifunc_sections = some f ∧ (f.in_rela_dyn = true ∨ f.rela_iplt.isSome = true))) :
    ∃ out', write_iplt out layout dynamic = ok (.Ok (),out') ∧ out'.bytes.ptr = out.bytes.ptr := by
  refine ⟨{ bytes := { out.bytes with borrow := () } },?_,rfl⟩
  cases plt : dynamic.rela_plt_sec with
  | none => simp only [write_iplt,plt]
  | some p =>
    by_cases empty : layout.iplt_resolvers.val = []
    · have none_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok true := by simp [core.slice.Slice.is_empty,empty]
      simp only [write_iplt,plt,none_,bind_ok,ite_true]
    · have some_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok false := by simp [core.slice.Slice.is_empty,empty]
      rcases h with no | no | no | ⟨f,at_,other⟩
      · rw [plt] at no; cases no
      · exact absurd no empty
      · simp only [write_iplt,plt,some_,bind_ok,Bool.false_eq_true,ite_false,no]
      · by_cases dyn : f.in_rela_dyn = true
        · simp only [write_iplt,plt,some_,bind_ok,Bool.false_eq_true,ite_false,at_,dyn,ite_true]
        · have iplt := other.resolve_left dyn
          simp only [write_iplt,plt,some_,bind_ok,Bool.false_eq_true,ite_false,at_,dyn,core.option.Option.is_some,iplt,ite_true]

#print axioms put_is
#print axioms kept
#print axioms loop_is
#print axioms written
end LoaderIplt
