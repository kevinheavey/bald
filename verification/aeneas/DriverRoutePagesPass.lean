import DriverRoutePagesHeaders

/-! From the actual segment builder and mapped count to the no-script
route and the premises of DriverAddressPass.passed. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverRoutePages
open LoadStage DriverAddressPass DriverAddressPass.Route LayoutFinished
open SystemLink.Meaning SystemLink.Stages
open bald_layout_assign_addresses (AddressInputs)

/-- The caller's section vector and nonempty permutation. -/
structure Batch (xs : Slice Step.Section) (order : Slice LoadBody.Id) (ss : List Step.Section) : Prop where
  row : LoadBody.Ordered xs order ss
  whole : ∀ (k : Nat) t, xs.val[k]? = some t → k ∈ order.val.map LoadBody.number
  ne : ss ≠ []
  direct : ∀ t ∈ xs.val, Direct t
  page : ∀ t ∈ xs.val, t.align.val ≤ 4096
  few : xs.val.length + 2 < 2^16

variable {ss : List Step.Section} {xs ys : Slice Step.Section} {order : Slice LoadBody.Id}
  {p : Selection} {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}
  {i : AddressInputs (σ := Unit)} {v : alloc.vec.Vec Seg.Segment}
  {n : Std.Usize} {o : bald_layout_default_addresses.Options} {a : bald_layout_default_addresses.Addresses}

def ranks (now : Bool) : OrderCalls.Given.Rules :=
  { lld := false, now, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false }

/-- Get the permutation from arrange itself. Its ranking hypotheses are
independent of the address options. The test rules in arranged classify
sections and do not enable RELRO in the later assignment. -/
theorem arrange {τ : Type} [bald_layout_builtin_order.Foreign τ] (total : SectionKeys.Total τ)
    {now : Bool} {raw : Slice Step.Section} (inputs : DefaultOrder.Inputs now raw)
    (ne : raw.val ≠ []) (direct : ∀ s ∈ raw.val, Direct s)
    (page : ∀ s ∈ raw.val, s.align.val ≤ 4096) (few : raw.val.length + 2 < 2^16)
    {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (f : F)
    (notes : NotePlaces.Total (inst.call_once f ())) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id) (xs : Slice Step.Section) (ss : List Step.Section),
      bald_layout_default_order.arrange (σ := Unit) inst (over OrderCalls.given raw) (ranks now) 62#u16 false f =
        ok (ids,over OrderCalls.given xs) ∧ Batch xs ids.slice ss := by
  obtain ⟨T,_,tests⟩ := RelroTests.tests now
  let traits : DefaultCalls.Rules :=
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Loadable, relro := true, lazy := 0#u64,
      bss := none, word := 8#u64, apart := false }
  obtain ⟨ids,out,_,run,perm,len,each,good,final_,_⟩ :=
    DefaultOrder.arranged total (link := ranks now) ⟨rfl,rfl,rfl,rfl,rfl⟩
      (traits := traits) rfl tests inputs inst f notes false
  obtain ⟨ss,row,_,size,whole⟩ := DefaultOrder.usable perm len (fun s m => (good s m).2) final_
  have kept (s) (m : s ∈ out.val) : ∃ t ∈ raw.val, s = {t with rank := s.rank} := by
    obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
    have lt := (List.getElem?_eq_some_iff.mp e).1
    rw [len] at lt
    obtain ⟨u,h,a⟩ := each k _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (h.symm.trans e)
    have clear : raw.val[k].flags &&& 1024#u64 = 0#u64 := by
      rcases (direct _ (List.getElem_mem lt)).flags with b|b <;> rw [b] <;> decide
    have align := a.align.resolve_right (fun bad => bad clear)
    exact ⟨_,List.getElem_mem lt,by rw [a.same,align]⟩
  refine ⟨ids,out,ss,run,row,fun k t e => whole k (by rw [← len]; exact (List.getElem?_eq_some_iff.mp e).1),
    fun e => ne (List.eq_nil_of_length_eq_zero (by rw [← size,e]; rfl)),?_,?_,by rw [len]; exact few⟩
  · intro s m
    obtain ⟨t,mt,e⟩ := kept s m
    rw [e]
    have d := direct t mt
    exact ⟨d.flags,d.file,d.bytes,d.aligned⟩
  · intro s m
    obtain ⟨t,mt,e⟩ := kept s m
    rw [e]; exact page t mt

theorem Batch.ordered (h : Batch xs order ss) : ∀ t ∈ ss, Direct t := by
  intro t m
  have mem := List.mem_map_of_mem (f := some) m
  rw [← h.row.row] at mem
  obtain ⟨_,_,e⟩ := List.mem_map.mp mem
  exact h.direct _ (List.mem_of_getElem? e)

theorem Batch.length (h : Batch xs order ss) : order.val.length ≤ xs.val.length := by
  simpa using (List.Nodup.subperm h.row.once (l₂ := List.range xs.val.length) (fun k m => by
    obtain ⟨id,mem,rfl⟩ := List.mem_map.mp m
    have e := List.mem_map_of_mem (f := fun i => xs.val[LoadBody.number i]?) mem
    rw [h.row.row] at e
    obtain ⟨_,_,f⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp f.symm).1)).length_le

theorem Batch.input (h : Batch xs order ss) : Input xs order order ss := by
  refine ⟨⟨?_,?_,h.page⟩,h.row,⟨fun _ => true,by simp⟩,?_⟩
  · intro s m
    rcases (h.direct s m).flags with e|e <;> rw [e] <;> decide
  · intro s m
    rw [(h.direct s m).file]; decide
  · have := h.length
    have := h.few
    exact lt_of_lt_of_le (show order.val.length < 2^16 by omega) (by scalar_tac)

theorem Batch.ready (h : Batch xs order ss) {base headers now apart}
    (g : OrdinaryOptions.Given (link base headers apart now false) o) :
    DefaultStage.Ready xs order ss o policy := by
  have page : UScalar.val (ty := .U64) o.pages.load = 4096 := g.load
  have guard : UScalar.val (ty := .U64) o.pages.relro = 4096 := g.relroPage
  have word : o.word = 8#u64 := g.word
  refine ⟨h.row,usual h.ordered,fun k s f _ => h.whole k s f,h.ne,
    by rw [← h.row.length]; exact h.input.small,⟨rfl,rfl⟩,?_,by rw [page]⟩
  rw [page,guard,word]
  decide

/-- The two calls in prepare and the fields read in ordinary::options.
The outer policy choosing headers_apart is outside the extraction. -/
structure Plan (i : AddressInputs (σ := Unit)) (p : Selection) (xs : Slice Step.Section)
    (v : alloc.vec.Vec Seg.Segment) (n : Std.Usize) (o : bald_layout_default_addresses.Options) : Prop where
  built : bald_layout_segments.build_load_segments () (over grouped xs) i.order (.Normal,.X86_64,false)
    i.rosegment i.page i.section_start (i.execute_only,false,i.control.xosegment) (false,none,true,i.base) = ok (v,false)
  mapped : bald_layout_segments.mapped_load_count v.slice (over grouped xs) i.order (!i.headers_apart) = ok n
  options : bald_layout_default_addresses.options (readLink (OrdinaryRoute.link i))
    (over DefaultCalls.given xs) = ok (some o)
  settings : OrdinaryOptions.Given (link i.base i.headers_size i.headers_apart p.options.now false) o

theorem plan (cmd : Command p explicit ns) (site : Site i p)
    (ro : i.rosegment = true) (xo : i.control.xosegment = false) (readable : i.execute_only = false)
    (h : Batch xs i.order ss) :
    ∃ v n o, Plan i p xs v n o ∧ n.val = runs ss ∧ 0 < n.val ∧ n.val ≤ xs.val.length := by
  obtain ⟨v,_,l,built⟩ := build h.row h.ordered i.base i.section_start site.starts
  obtain ⟨n,run,len,pos,few,g,f,bit⟩ := count h.row h.ordered h.ne l i.headers_apart
  obtain ⟨o,opt,given,_⟩ := configured h.input.simple i.base i.headers_size i.headers_apart p.options.now
  have page : i.page = 4096#u64 := UScalar.eq_of_val_eq (site.page.trans cmd.page)
  have first : ∃ g, (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)).slice.val[0]? = some g ∧
      g.flags.val.testBit 1 = false := by
    refine ⟨seg (DefaultCalls.back g),?_,bit⟩
    rw [HeaderHandover.slice_val,DefaultStage.vec_val,DefaultStage.vec_val]
    simp [f]
  exact ⟨v,n,o,⟨by rw [ro,xo,readable,page]; exact built,run,
    by rw [(arguments cmd site _ first).2]; exact opt,given⟩,len.trans (exactRuns h.ordered l),pos,le_trans few h.length⟩

variable {σ : Type} [bald_output_header_layout.Foreign σ]

/-- Use the number returned by mapped_load_count to size the table.
No LOAD count, first permission, agreement of writer totals, or
separation of pages is required of the caller. -/
theorem pass (cmd : Command p explicit ns) (site : Site i p)
    (ro : i.rosegment = true) (xo : i.control.xosegment = false) (readable : i.execute_only = false)
    (h : Batch xs i.order ss) (calls : Plan i p xs v n o)
    (run : bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given xs) i.order
      (DefaultCalls.vec DefaultCalls.back v) o = ok (.Ok a,over DefaultCalls.given ys))
    (low : a.memory.val < 2^47) (gap : a.file.val + 4096 ≤ i.base.val)
    (seed : BaldStage.Addresses) (file : a.file.val ≤ seed.finish) (headers : seed.headers = i.headers_size.val)
    (positive : 0 < i.headers_size.val) (still : Bool)
    (writes : alloc.vec.Vec (bald_layout_assign_addresses.bald_layout_script_types.ScriptWrite (σ := Unit))) :
    a.segments.val.length = n.val + i.headers_apart.toNat ∧
    n.val = runs ss ∧ 0 < n.val ∧ n.val ≤ xs.val.length ∧
    LayoutStage.Alone (addresses seed ys a) ∧
    (∃ r rest w, bald_layout_assign_addresses.ordinary.route (σ := Unit) i false
      (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)) writes =
      ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧ OrdinaryRoute.Carried i writes (answer a) r) ∧
    ∃ pair s last, Prepared p explicit ns xs ys i.order i.order i.base i.headers_size i.headers_apart
      (DefaultCalls.vec DefaultCalls.back v) o a pair s last ∧
      ∀ (x : HeaderHandover.Layout (σ := σ)) (protect : Bool),
      Stores x xs ys none pair s a.relro protect → Copies x last n i.headers_apart pair →
      x.sections.order.val = i.order.val → xs.val.length + x.image.spare_program_headers.val + 2 < 2^16 →
      i.headers_size.val = 64 + 56 * x.image.phnum.val →
      (∀ t ∈ xs.val, NameBytes.bytes t.name ≠ ".interp".toUTF8.data.toList.map (·.toNat)) →
      i.headers_size.val ≤ 64 + 56 * (xs.val.length + x.image.spare_program_headers.val + 2) ∧
      bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
      ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
        LayoutOrdinary.Passed (Setting.of p still) o a.relro xs ys i.order (writer x none) (addresses seed ys a)
          rows.val (image (addresses seed ys a) s rows.val) [] := by
  obtain ⟨v',group,l,built⟩ := build h.row h.ordered i.base i.section_start site.starts
  have page : i.page = 4096#u64 := UScalar.eq_of_val_eq (site.page.trans cmd.page)
  have b := calls.built
  rw [ro,xo,readable,page] at b
  obtain rfl := (Prod.mk.inj (DefaultStage.inj (b.symm.trans built))).1
  obtain ⟨n',mapped,len,pos,few,g,f,bit⟩ := count h.row h.ordered h.ne l i.headers_apart
  obtain rfl := DefaultStage.inj (calls.mapped.symm.trans mapped)
  have first : ∃ g, (DefaultCalls.vec DefaultCalls.back v).val[0]? = some g ∧ g.flags.val.testBit 1 = false :=
    ⟨DefaultCalls.back g,by rw [DefaultStage.vec_val]; simp [f],bit⟩
  have opt := calls.settings
  obtain ⟨size,flags,alone,safe_⟩ := placed (h.ready opt) h.ordered l (by rw [opt.headers]; exact positive)
    group run opt.load low (by rw [opt.base]; exact gap) seed file (by rw [opt.headers]; exact headers)
  have apart : o.apart = i.headers_apart := opt.apart
  rw [← len,apart] at size
  have isOpt := calls.options
  have start : ∃ g, (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)).slice.val[0]? = some g ∧
      g.flags.val.testBit 1 = false :=
    ⟨seg (DefaultCalls.back g),by rw [HeaderHandover.slice_val,DefaultStage.vec_val,DefaultStage.vec_val]; simp [f],bit⟩
  rw [(arguments cmd site _ start).2] at isOpt
  have input := h.input
  obtain ⟨pair,stacked,_⟩ := request cmd still
  obtain ⟨s,scan,_⟩ := scans input.simple input.row flags i.order
  obtain ⟨keep,filtered⟩ := input.filter_
  obtain ⟨moved,last,renumber,stated,_⟩ := LayoutHanded.segments_on keep a.segments.slice i.order i.order
    input.once filtered input.small 4096#u64 false (.inr rfl)
  have prepared : Prepared p explicit ns xs ys i.order i.order i.base i.headers_size i.headers_apart
      (DefaultCalls.vec DefaultCalls.back v) o a pair s last :=
    ⟨stacked,by rw [cmd.off]; exact isOpt,run,scan,moved,renumber,stated⟩
  have bound := le_trans few h.length
  refine ⟨size,len.trans (exactRuns h.ordered l),pos,bound,alone,routed cmd site prepared first writes,pair,s,last,prepared,?_⟩
  intro x protect store copy order room reserve names
  obtain ⟨has,_,_,nil⟩ := prepared.scan.emptyResults h.input flags
  have zero := (unprotected (show o.relro = false from opt.relro) run).2
  have lim := limits (a := a) store copy flags h.direct has nil zero (prepared.loads h.input) size safe_ bound room
  constructor
  · rw [reserve,copy.count]
    have one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have stack := one pair.1.isSome
    have extra := one i.headers_apart
    omega
  exact passed cmd h.input flags prepared store order copy.segs copy.page (by simp)
    (fun t m e => absurd e (names t m)) seed still
    (fun e => by rw [e,List.length_nil] at size; omega) (by rw [headers,reserve]) alone lim

#print axioms arrange
#print axioms Batch.ordered
#print axioms Batch.length
#print axioms Batch.input
#print axioms Batch.ready
#print axioms plan
#print axioms pass
end DriverRoutePages
