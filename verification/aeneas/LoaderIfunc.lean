import LoaderIplt

/-! The same relocations in `.rela.dyn` (`write_ifunc_records` in `bald-output-dyn-relocs`), for x86-64: Bald puts them there if it has no table for the PLT. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_relocs
open Relr.Dynamic.Extracted (enumerate advance)
namespace LoaderIfunc
open LoaderIplt
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

variable {layout : Layout σ} {out : Image} {f : bald_layout_types.IfuncSections} {igot_ : LoaderIplt.Section} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {imports : Slice bald_input_types.GlobalId}

theorem others : (Aeneas.Std.Discriminant.read_discriminant bald_elf_types.Arch.X86_64 = Aeneas.Std.Discriminant.read_discriminant bald_elf_types.Arch.Ppc64V1) = False ∧
    (Aeneas.Std.Discriminant.read_discriminant bald_elf_types.Arch.X86_64 = Aeneas.Std.Discriminant.read_discriminant bald_elf_types.Arch.Ppc32) = False := by
  constructor <;> simp [Aeneas.Std.Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

omit [Calls σ] in
theorem other_kinds (x64 : layout.arch = .X86_64) : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq layout.arch .Ppc64V1 = ok false ∧
    bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq layout.arch .Ppc32 = ok false := by
  rw [x64]
  constructor <;> simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,others.1,others.2]

/-- **Without such functions, or with a table of their own**, this step leaves the file as it is. -/
theorem kept_dyn (x64 : layout.arch = .X86_64) (at_ : Std.Usize) (h : layout.iplt_resolvers.val = [] ∨ layout.ifunc_sections = none ∨ ∃ f, layout.ifunc_sections = some f ∧ f.in_rela_dyn = false) :
    ∃ out', write_ifunc_records out files layout imports at_ = ok (.Ok (),out',at_) ∧ out'.bytes.ptr = out.bytes.ptr := by
  refine ⟨{ bytes := { out.bytes with borrow := () } },?_,rfl⟩
  obtain ⟨a,b⟩ := other_kinds x64
  by_cases empty : layout.iplt_resolvers.val = []
  · have none_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok true := by simp [core.slice.Slice.is_empty,empty]
    simp only [write_ifunc_records,none_,bind_ok,ite_true,a,b,Bool.false_eq_true,ite_false]
  · have some_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok false := by simp [core.slice.Slice.is_empty,empty]
    have filtered : core.option.Option.filter write_ifunc_records.closure.Insts.CoreOpsFunctionFnOnceTupleShared8IfuncSectionsBool layout.ifunc_sections () = ok none := by
      rcases h with no | no | ⟨f,at_,no⟩
      · exact absurd no empty
      · rw [no]; rfl
      · rw [at_]; simp [core.option.Option.filter,no,write_ifunc_records.closure.Insts.CoreOpsFunctionFnOnceTupleShared8IfuncSectionsBool.call_once]
    simp only [write_ifunc_records,some_,bind_ok,filtered,a,b,Bool.false_eq_true,ite_false]

/-- **Each indirect function gets its relocation** from `at_` on, and the next one can start behind them. No other byte changes. -/
theorem written_dyn (casts : Casts σ) (x64 : layout.arch = .X86_64) (sections : layout.ifunc_sections = some f) (here : f.in_rela_dyn = true)
    (at_g : layout.outsecs.val[f.igot.val]? = some igot_) (at_ : Std.Usize) (room : at_.val+24*layout.iplt_resolvers.val.length ≤ out.bytes.ptr.val.length)
    (slots : igot_.addr.val+8*layout.iplt_resolvers.val.length ≤ 2^64) :
    ∃ out' next, write_ifunc_records out files layout imports at_ = ok (.Ok (),out',next) ∧ next.val = at_.val+24*layout.iplt_resolvers.val.length ∧
      Rows out.bytes.ptr.val out'.bytes.ptr.val at_.val igot_.addr.val 0 layout.iplt_resolvers.val := by
  by_cases empty : layout.iplt_resolvers.val = []
  · obtain ⟨out',run,same⟩ := kept_dyn (files := files) (imports := imports) (out := out) x64 at_ (.inl empty)
    refine ⟨out',at_,run,by rw [empty]; rfl,by rw [same],fun _ _ => by rw [same],fun k r no => ?_⟩
    rw [empty] at no; cases no
  obtain ⟨a,b⟩ := other_kinds x64
  have some_ : core.slice.Slice.is_empty layout.iplt_resolvers = ok false := by simp [core.slice.Slice.is_empty,empty]
  have filtered : core.option.Option.filter write_ifunc_records.closure.Insts.CoreOpsFunctionFnOnceTupleShared8IfuncSectionsBool layout.ifunc_sections () = ok (some f) := by
    rw [sections]; simp [core.option.Option.filter,here,write_ifunc_records.closure.Insts.CoreOpsFunctionFnOnceTupleShared8IfuncSectionsBool.call_once]
  have cells := cells_is x64 at_g
  obtain ⟨out',next,run,end_,rows⟩ := loop_rows casts x64 ⟨igot_.addr,8#u64⟩ rfl (rows := layout.iplt_resolvers)
    (body := fun (iter1,out1,offset1) => write_ifunc_records_loop4.body layout.compare_reused layout.cet layout.arch layout.lld
          layout.outsecs layout.placements layout.got layout.got_addr layout.got_sec layout.iplt_resolvers layout.iplt layout.ifunc_sections layout.eh layout.abs64_sites
          layout.auth_data_sites layout.global_flags layout.merge layout.values layout.tls_base layout.pie layout.shared
          layout.addends layout.deletions ⟨igot_.addr,8#u64⟩ iter1 out1 offset1)
    (finish := fun out at_ => ({ bytes := { out.bytes with borrow := () } },at_,none))
    (fun i out at_ over => by
      have over : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) (enumerate layout.iplt_resolvers i) = _ := over
      simp only [write_ifunc_records_loop4.body,over,bind_ok,uncurry])
    (fun i j r out at_ mid next step ⟨x,made,put⟩ => by
      have step : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) (enumerate layout.iplt_resolvers i) = _ := step
      have put : ({ layout with arch := .X86_64 } : Layout σ).put out at_ x = ok (.Ok (),mid,next) := by rw [with_arch x64]; exact put
      simp only [write_ifunc_records_loop4.body,uncurry,step,bind_ok,x64,kind_is,made,put,core.result.Result.Insts.CoreOpsTry.branch])
    layout.iplt_resolvers.val 0#usize { bytes := { out.bytes with borrow := () } } at_ rfl room (by simpa using slots)
  refine ⟨{ bytes := { out'.bytes with borrow := () } },next,?_,end_,rows⟩
  have first : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Std.U64) ⟨layout.iplt_resolvers,0⟩ =
      ok (enumerate layout.iplt_resolvers 0#usize) := rfl
  simp only [write_ifunc_records,some_,bind_ok,Bool.false_eq_true,ite_false,filtered,cells,core.slice.Slice.iter,first,write_ifunc_records_loop4]
  simp only at run
  simp only [run,bind_ok,uncurry,a,b,Bool.false_eq_true,ite_false]

#print axioms written_dyn
#print axioms kept_dyn
end LoaderIfunc
