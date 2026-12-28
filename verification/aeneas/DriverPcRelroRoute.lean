import DriverAddressPassRoute
import DriverPcRelroCommand

/-! GNU ordinary route with headers. The headerless GNU special case
is disabled, while the ordinary layout receives the enabled switch. -/
open Aeneas Aeneas.Std Result
namespace DriverPcRelro
open LoadStage DriverAddressPass DriverAddressPass.Route
open bald_layout_assign_addresses

theorem configured {xs : Slice Step.Section} (h : Simple xs) (base headers : Std.U64) (apart : Bool) :
    ∃ o, bald_layout_default_addresses.options (link base headers apart false true) (over DefaultCalls.given xs) = ok (some o) ∧
      OrdinaryOptions.Given (link base headers apart false true) o ∧ o.lazy = 24#u64 := by
  obtain ⟨r,run,yes,no⟩ := OrdinaryOptions.options_exact (link base headers apart false true) (over DefaultCalls.given xs)
  cases r with
  | none =>
    rcases no rfl with ⟨s,mem,wide⟩ | bad
    · simp only [over,Slice.from_val,List.mem_map] at mem
      obtain ⟨t,m,rfl⟩ := mem
      exact absurd wide.1 (Nat.not_lt.mpr (h.page t m))
    · exact absurd ⟨⟨12,rfl⟩,⟨12,rfl⟩⟩ bad
  | some o =>
    have given := (yes o rfl).1
    exact ⟨o,run,given,given.lazy⟩

/-- Success uses precisely four defaults. State the actual values that
reach the result. The error callbacks are unrestricted here. -/
theorem success {σ : Type} [Foreign σ] [bald_layout_assign_addresses.Calls σ]
    (i : AddressInputs (σ := σ)) (o : bald_layout_assign_addresses.bald_layout_default_addresses.Options)
    (xs ys : Slice (OrdinaryRoute.Section σ)) (gs : alloc.vec.Vec OrdinaryRoute.Segment)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := σ)))
    (a : bald_layout_assign_addresses.bald_layout_default_addresses.Addresses)
    (run : bald_layout_assign_addresses.bald_layout_default_addresses.assign xs i.order gs o = ok (.Ok a,ys))
    (blocks : bald_layout_script_types.BlockBases.Insts.CoreDefaultDefault.default (σ := σ) =
      ok ⟨none,nil,0#u64,nil⟩)
    (script : bald_layout_assign_state.PreparedScript.Insts.CoreDefaultDefault.default (σ := σ) =
      ok ⟨nil,⟨[]⟩,none,nil,none,nil,none,none⟩)
    (maps : ∀ (K V : Type), std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      (σ := σ) K V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩) :
    ∃ r, ordinary.addresses i o xs gs writes = ok (.Ok r,ys) ∧ OrdinaryRoute.Carried i writes a r ∧
      r.block_bases = ⟨none,nil,0#u64,nil⟩ ∧
      r.script = ⟨nil,⟨[]⟩,none,writes,none,nil,none,none⟩ ∧ r.script_syms = ⟨[]⟩ ∧ r.script_sym_sections = ⟨[]⟩ := by
  have p := maps (alloc.vec.Vec Std.U8) Std.U64
  have q := maps (alloc.vec.Vec Std.U8) (bald_script_expr.eval.SymbolSection (σ := σ))
  refine ⟨{ headers_addr := if a.base != i.base then some a.base else none, adjusted_phnum := none,
            unused_phdrs := 0#u64, order := none, segments := a.segments, vaddr := a.memory,
            file_data_end := a.file, block_bases := ⟨none,nil,0#u64,nil⟩,
            script := ⟨nil,⟨[]⟩,none,writes,none,nil,none,none⟩, script_syms := ⟨[]⟩, script_sym_sections := ⟨[]⟩,
            relro_addr := a.relro.address, relro_offset := a.relro.offset, relro_size := a.relro.size },?_,
    ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,?_,rfl,⟨rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl⟩
  · unfold ordinary.addresses
    exact (Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans
      ((Straight.pass blocks _).trans ((Straight.pass script _).trans ((Straight.pass p _).trans (Straight.pass q _)))))))
  · by_cases same : a.base = i.base <;> simp [same]

variable {p : SystemLink.Meaning.Selection} {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}
  {i : AddressInputs (σ := Unit)}

theorem arguments (cmd : Enabled p) (site : Site i p) (gs : Slice OrdinaryRoute.Segment)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false) :
    OrdinaryRoute.Plain i gs ∧
    readLink (OrdinaryRoute.link i) = link i.base i.headers_size i.headers_apart false true := by
  have page : i.page = 4096#u64 := UScalar.eq_of_val_eq (site.page.trans cmd.page)
  refine ⟨⟨site.script,site.starts,site.rodata,site.ldata,site.gnu,site.headers,
    by obtain ⟨_,e⟩ := site.ld; simpa [site.headers] using e,site.normal,(by rw [site.separate]; intro e; cases e),first⟩,?_⟩
  simp [readLink,OrdinaryRoute.link,OrdinaryRoute.guard,site.maxPage,page,site.separate,site.enabled,
    cmd.on_,site.headers,site.now,cmd.later,link]

theorem routed (cmd : Enabled p) (site : Site i p)
    {xs ys : Slice Step.Section} {after : Slice LoadBody.Id} {gs : alloc.vec.Vec DefaultCalls.Given.Segment}
    {o : _root_.bald_layout_default_addresses.Options} {a : _root_.bald_layout_default_addresses.Addresses}
    {pair : Stack} {s : Scans} {last : Slice FinishPages.Segment}
    (run : Prepared p explicit ns xs ys i.order after i.base i.headers_size i.headers_apart gs o a pair s last)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    ∃ r rest w, ordinary.route (σ := Unit) i false (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg gs) writes =
      ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧ OrdinaryRoute.Carried i writes (answer a) r ∧
      r.block_bases = ⟨none,nil,0#u64,nil⟩ ∧ r.script = ⟨nil,⟨[]⟩,none,writes,none,nil,none,none⟩ ∧
      r.script_syms = ⟨[]⟩ ∧ r.script_sym_sections = ⟨[]⟩ := by
  have start : ∃ g, (alloc.vec.Vec.deref (DefaultCalls.vec seg gs)).val[0]? = some g ∧ g.flags.val.testBit 1 = false := by
    obtain ⟨g,e,f⟩ := first
    exact ⟨seg g,by rw [HeaderHandover.deref,HeaderHandover.slice_val,DefaultStage.vec_val]; simp [e],f⟩
  obtain ⟨plain,same⟩ := arguments cmd site _ start
  have back : over unwrap (over wrap (over DefaultCalls.given xs)) = over DefaultCalls.given xs :=
    DefaultCalls.over_over (fun _ => rfl) _
  have options : bald_layout_assign_addresses.bald_layout_default_addresses.options (σ := Unit)
      (OrdinaryRoute.link i) (over wrap (over DefaultCalls.given xs)) = ok (some (give o)) := by
    have eq := run.options
    rw [cmd.on_,cmd.later] at eq
    change (do let r ← _root_.bald_layout_default_addresses.options (readLink (OrdinaryRoute.link i))
                  (over unwrap (over wrap (over DefaultCalls.given xs)))
               ok (r.map give)) = _
    rw [back,same,eq]
    simp
  have opt : undo (give o) = o := by
    cases o with
    | mk _ _ _ sep _ _ _ _ _ => cases sep <;> rfl
  have vs : DefaultCalls.vec unseg (DefaultCalls.vec seg gs) = gs := by
    apply DefaultStage.vec_ext
    rw [DefaultStage.vec_val,DefaultStage.vec_val,List.map_map]
    exact List.map_id _
  have assigned : bald_layout_assign_addresses.bald_layout_default_addresses.assign (σ := Unit)
      (over wrap (over DefaultCalls.given xs)) i.order (DefaultCalls.vec seg gs) (give o) =
      ok (.Ok (answer a),over wrap (over DefaultCalls.given ys)) := by
    change (do
      let (r,ys') ← _root_.bald_layout_default_addresses.assign (σ := Unit) (over unwrap (over wrap (over DefaultCalls.given xs))) i.order
        (DefaultCalls.vec unseg (DefaultCalls.vec seg gs)) (undo (give o))
      ok ((match r with | .Ok z => core.result.Result.Ok (answer z) | .Err e => core.result.Result.Err (error e)),over wrap ys')) = _
    simp [back,vs,opt,run.assign]
  obtain ⟨r,go,carried⟩ := success i _ _ _ _ writes _ assigned rfl rfl (fun _ _ => rfl)
  obtain ⟨rest,w,result⟩ := (OrdinaryRoute.link_route i false _ _ writes site.arch).2 rfl plain _ _ _ options go
  exact ⟨r,rest,w,result,carried⟩

#print axioms configured
#print axioms success
#print axioms arguments
#print axioms routed
end DriverPcRelro
