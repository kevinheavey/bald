import DriverPcRelroRoute
import DriverPcRelroRange
import DriverRoutePagesHeaders

/-! Address pass for the unchanged static command. The LOAD builder and
writer limits can be supplied independently of the section permissions. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
open SystemLink.Stages (Setting silent)
namespace DriverPcRelro
open LoadStage LayoutStage LayoutOrdinary LayoutFinished DriverAddressPass DriverAddressPass.Route
open bald_layout_assign_addresses (AddressInputs)
open LinkReference.Equivalence.DriverPositiveExample.PC (program)

variable {σ : Type} [bald_output_header_layout.Foreign σ]
    {xs ys : Slice Step.Section} {before after : Slice LoadBody.Id} {ss : List Step.Section}
    {v : alloc.vec.Vec Seg.Segment} {ns : List bald_elf_stack_policy.Note}
    {o : bald_layout_default_addresses.Options} {a : bald_layout_default_addresses.Addresses}
    {i : AddressInputs (σ := Unit)}

open Relr.Dynamic.Merge in
/-- The output need only inherit the name and flags of a selected input.
A merged output can contain several contributions. -/
theorem ordinaryOfAtom {s : Step.Section} (script : s.script_command = none)
    (source : ∃ a ∈ program.atoms.toList, NameTests.bytes s.name = str a.data.name ∧
      s.flags.val = a.data.flags) : Ordinary s := by
  obtain ⟨a,m,n,f⟩ := source
  have mem := List.mem_map_of_mem (f := fun b : SystemLink.Atom =>
    (b.data.name,b.data.flags,b.data.size)) m
  rw [atoms] at mem
  have both : s.flags.val &&& 1024 = 0 ∧ NameTests.bytes s.name ∈ [str ".text",str ".data",str ".bss"] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rw [n,f]
    rcases mem with h|h|h|h|h|h <;> rw [h.1,h.2.1] <;> decide
  exact ⟨script,both.1,both.2⟩

/-- The body of has_relro after script = None and lld = false.
The outer Rust iterator is not in the catalog. Both leaf tests are. -/
def candidate (s : Step.Section) (now : Bool) : Result Bool :=
  if s.flags &&& 2#u64 = 0#u64 ∨ s.size = 0#u64 then ok false
  else bald_layout_builtin_step.relro.in_relro_for s now false >>= fun protected_ =>
    if protected_ then ok true else bald_layout_builtin_step.relro.has_lazy_header s

theorem reservation (row : LoadBody.Ordered xs before ss) (names : ∀ s ∈ ss, Ordinary s) (now : Bool) :
    ∀ id ∈ before.val, ∃ s, xs.val[LoadBody.number id]? = some s ∧
      candidate s now = ok false ∧
      bald_layout_builtin_step.relro.in_relro_for s now false = ok false ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok false := by
  intro id m
  have mem := List.mem_map_of_mem (f := fun i => xs.val[LoadBody.number i]?) m
  rw [row.row] at mem
  obtain ⟨s,ms,e⟩ := List.mem_map.mp mem
  obtain ⟨a,b⟩ := tests (names s ms) now
  refine ⟨s,e.symm,?_,a,b⟩
  unfold candidate
  split <;> simp [a,b]

/-- The options call inside the ordinary branch, including the guard
page and the lazy GOT reservation. -/
theorem plan (site : Site i program) (h : Simple xs) (gs : Slice Segment)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false) :
    i.ld_relro = false ∧ i.relro_enabled = true ∧ OrdinaryRoute.Plain i gs ∧
    ∃ o, bald_layout_default_addresses.options (readLink (OrdinaryRoute.link i))
        (over DefaultCalls.given xs) = ok (some o) ∧
      OrdinaryOptions.Given (link i.base i.headers_size i.headers_apart false true) o ∧
      o.relro = true ∧ o.now = false ∧ o.lazy = 24#u64 := by
  obtain ⟨plain,e⟩ := arguments enabled site gs first
  obtain ⟨o,run,g,z⟩ := configured h i.base i.headers_size i.headers_apart
  rw [e]
  exact ⟨plain.relro,by rw [site.enabled,site.headers,enabled.on_]; rfl,plain,o,run,g,g.relro,g.now,z⟩

/-- Construct the existing Prepared interface without a disabled command.
The explicit noexecstack decision makes the input notes immaterial. -/
theorem prepare (site : Site i program) (h : Input xs i.order after ss)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags))
    (gs : alloc.vec.Vec DefaultCalls.Given.Segment)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false)
    (opt : bald_layout_default_addresses.options (readLink (OrdinaryRoute.link i))
      (over DefaultCalls.given xs) = ok (some o))
    (run : bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given xs) i.order gs o =
      ok (.Ok a,over DefaultCalls.given ys)) (notes : List bald_elf_stack_policy.Note) :
    ∃ s last, Prepared program (some false) notes xs ys i.order after i.base i.headers_size i.headers_apart
      gs o a (some 0#u64,false) s last := by
  have start : ∃ g, (DefaultCalls.vec seg gs).slice.val[0]? = some g ∧ g.flags.val.testBit 1 = false := by
    obtain ⟨g,e,f⟩ := first
    exact ⟨seg g,by rw [HeaderHandover.slice_val,DefaultStage.vec_val]; simp [e],f⟩
  rw [(arguments enabled site _ start).2] at opt
  obtain ⟨s,c,_⟩ := scans h.simple h.row flags after
  obtain ⟨keep,f⟩ := h.filter_
  obtain ⟨moved,last,e,r,_⟩ := LayoutHanded.segments_on keep a.segments.slice i.order after h.once f h.small 4096#u64 false (.inr rfl)
  exact ⟨s,last,rfl,by rw [enabled.later,enabled.on_]; exact opt,run,c,moved,e,r⟩

/-- Reconcile the Pages count after assignment without assuming that
the writer already counted zero RELRO rows. Only the mbind bit matters
here, independently of the LOAD permissions. -/
theorem limits {x : HeaderHandover.Layout (σ := σ)} {protect : Bool} {n : Std.Usize}
    {s : Scans} {last : Slice FinishPages.Segment}
    (store : Stores x xs ys none (some 0#u64,false) s a.relro protect)
    (copy : DriverRoutePages.Copies x last n i.headers_apart (some 0#u64,false))
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags))
    (clear : ∀ t ∈ xs.val, t.flags &&& bald_output_program_headers.bald_layout_mbind.FLAG = 0#u64)
    (has : s.has = false) (nil : s.groups.val = []) (zero : a.relro.size = 0#u64)
    (loads : last.val.map LayoutHanded.out = a.segments.val.map (fun g => final (DefaultCalls.mapped g)))
    (size : a.segments.val.length = n.val + i.headers_apart.toNat)
    (safe_ : ∀ g ∈ a.segments.val.map (fun g => final (DefaultCalls.mapped g)), DriverRoutePages.Safe g)
    (few : n.val ≤ xs.val.length) (room : xs.val.length + x.image.spare_program_headers.val + 2 < 2^16) :
    Limits (writer x none) := by
  have tls : x.synthetic.tls = none := by
    have eq := store.tls
    simp [has] at eq
    exact eq
  have notes : (writer x none).note_segments.val.length = 0 := by
    simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
      over,Slice.from_val,HeaderHandover.slice_val,List.length_map,store.notes,nil,List.length_nil]
  have seg : (writer x none).segments.val.map HeaderStage.segment =
      a.segments.val.map (fun g => final (DefaultCalls.mapped g)) := by
    rw [← loads]
    simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
      over,Slice.from_val,HeaderHandover.slice_val,copy.segs,List.map_map]
    rfl
  have len : (writer x none).segments.val.length = n.val + i.headers_apart.toNat := by
    have e := congrArg List.length seg
    simp only [List.length_map] at e
    exact e.trans size
  have rel : x.dynamic.relro_size = 0#u64 := by rw [store.size,zero,ite_self]
  have interp : x.synthetic.interp_phdr = none := store.interp
  have stack : x.image.gnu_stack = some 0#u64 := (Prod.mk.inj store.stack).1
  have eq : (writer x none).outsecs.val.map (·.flags) = xs.val.map (·.flags) := by
    simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
      over,Slice.from_val,HeaderHandover.slice_val,store.sections,List.map_map]
    exact flags
  have out : (writer x none).outsecs.val.length = xs.val.length := by simpa using congrArg List.length eq
  have nodes : HeaderRows.nodes (writer x none) = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro t m
    have h : t.flags ∈ xs.val.map (·.flags) := eq ▸ List.mem_map_of_mem m
    obtain ⟨u,mu,e⟩ := List.mem_map.mp h
    simp [HeaderRows.bound,← e,clear u mu]
  have total : HeaderKinds.total (writer x none) = n.val + i.headers_apart.toNat + 1 := by
    unfold HeaderKinds.total HeaderRows.count
    rw [len,notes,nodes]
    simp [HeaderRows.one,HeaderRows.markers,HeaderKinds.interpreter,HeaderKinds.dynamic,
      writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,HeaderSections.tables,
      store.info,interp,store.frame,store.sframe,rel,tls,stack,copy.phdr,copy.nobtcfi,copy.wx,
      Bool.toNat]
  have one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨⟨12,by decide,?_⟩,?_,?_,?_,?_⟩
  · change x.image.load_align.val = _
    rw [copy.page]; rfl
  · intro g m
    apply show DriverRoutePages.Safe (HeaderStage.segment g) → _ from fun e => e
    exact safe_ _ (seg ▸ List.mem_map_of_mem m)
  · rw [len,notes,out]
    have := one i.headers_apart
    omega
  · rw [total]
    change x.image.phnum.val = _ + x.image.spare_program_headers.val
    rw [copy.count]; simp only [Option.isSome_some,Bool.toNat_true]; omega
  · change x.image.phnum.val < _
    rw [copy.count]
    simp only [Option.isSome_some,Bool.toNat_true]
    have := one i.headers_apart
    omega

/-- From the actual assignment and the remaining stores and writer
bounds to the layout pass. In particular, either value of the outer
has_relro result stores exactly the computed (zero) size. -/
theorem pass (h : Input xs i.order after ss)
    (names : ∀ t ∈ ss, Ordinary t)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags))
    {policy : bald_layout_segments.Grouping}
    (ready : DefaultStage.Ready xs i.order ss o policy)
    (group : bald_layout_segments.default_segments (over grouped xs) i.order policy = ok v)
    {s : Scans} {last : Slice FinishPages.Segment}
    (run : Prepared program (some false) ns xs ys i.order after i.base i.headers_size i.headers_apart
      (DefaultCalls.vec DefaultCalls.back v) o a (some 0#u64,false) s last)
    (positive : 0 < i.headers_size.val) (low : a.memory.val < 2^47)
    {x : HeaderHandover.Layout (σ := σ)} {protect : Bool} {n : Std.Usize}
    (store : Stores x xs ys none (some 0#u64,false) s a.relro protect)
    (order : x.sections.order.val = after.val)
    (copy : DriverRoutePages.Copies x last n i.headers_apart (some 0#u64,false))
    (seed : BaldStage.Addresses) (still : Bool)
    (heads : 64 + 56 * x.image.phnum.val ≤ seed.headers)
    (alone : Alone (addresses seed ys a))
    (clear : ∀ t ∈ xs.val, t.flags &&& bald_output_program_headers.bald_layout_mbind.FLAG = 0#u64)
    (count : a.segments.val.length = n.val + i.headers_apart.toNat)
    (safe_ : ∀ g ∈ (addresses seed ys a).segments, DriverRoutePages.Safe g)
    (pos : 0 < n.val) (few : n.val ≤ xs.val.length)
    (room : xs.val.length + x.image.spare_program_headers.val + 2 < 2^16) :
    o.relro = true ∧ o.now = false ∧ o.lazy = 24#u64 ∧
    a.relro.address = 0#u64 ∧ a.relro.offset = 0#u64 ∧ a.relro.size = 0#u64 ∧
    (writer x none).relro = none ∧
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      Passed (Setting.of program still) o a.relro xs ys i.order (writer x none) (addresses seed ys a)
        rows.val (image (addresses seed ys a) s rows.val) [] := by
  have opt := run.options
  rw [enabled.later,enabled.on_] at opt
  obtain ⟨_,made,g,z⟩ := configured h.simple i.base i.headers_size i.headers_apart
  obtain rfl := Option.some.inj (DefaultStage.inj (opt.symm.trans made))
  have asked : (Setting.of program still).relro = o.relro := enabled.on_.trans g.relro.symm
  obtain ⟨addr,zero,off⟩ := range ready names (by rw [g.headers]; exact positive) group
    (DefaultStage.vec_val DefaultCalls.back v) run.assign low
  have interp : x.synthetic.interp_phdr = none := store.interp
  have size : x.dynamic.relro_size = 0#u64 := by rw [store.size,zero,ite_self]
  have no : (writer x none).relro = none := by
    simp [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,size]
  refine ⟨g.relro,g.now,z,addr,off,zero,no,?_⟩
  have asks (code : Bool) (e : (Setting.of program still).stack = some code) :
      x.image.gnu_stack.isSome ∧ x.image.stack_exec = code := by
    obtain ⟨a,b⟩ := Prod.mk.inj store.stack
    cases k : silent program <;> simp [Setting.of,enabled.stack,k] at e
    rw [a,b,e]
    exact ⟨rfl,rfl⟩
  obtain ⟨has,_,_,nil⟩ := run.scan.emptyResults h flags
  have tls : x.synthetic.tls = none := by
    have eq := store.tls
    simp [has] at eq
    exact eq
  have notes : x.image.note_segs.val = [] := List.length_eq_zero_iff.mp (by rw [store.notes,nil]; rfl)
  have whole : HeaderSections.Whole x := by
    refine ⟨store.script,?_,by simp [store.info]⟩
    intro id mem
    obtain ⟨keep,f⟩ := h.filter_
    rw [order,f] at mem
    have m := List.mem_map_of_mem (f := fun i => xs.val[LoadBody.number i]?) (List.mem_filter.mp mem).1
    rw [h.row.row] at m
    obtain ⟨_,_,e⟩ := List.mem_map.mp m
    have len := congrArg List.length flags
    simp only [List.length_map] at len
    rw [store.sections,List.length_map,len]
    exact (List.getElem?_eq_some_iff.mp e.symm).1
  obtain ⟨_,of_,none_,_⟩ := HeaderSections.all whole
  obtain rfl := none_ store.property
  have lim := limits (a := a) (i := i) store copy flags clear has nil zero (run.loads h) count safe_ few room
  have nonempty : a.segments.val ≠ [] := by intro e; rw [e,List.length_nil] at count; omega
  have bounds := fits xs ys store.info interp store.frame store.sframe size tls lim
  have paged : Paged (addresses seed ys a) 4096 := ⟨Nat.dvd_refl _,Nat.dvd_refl _,by change valid 4096 = true; decide⟩
  have build (rows : List HeaderRows.Phdr) : Carried (Setting.of program still) o a.relro xs ys i.order x
      (addresses seed ys a) (image (addresses seed ys a) s rows) := by
    refine {
      gnu := store.gnu, machine := store.arch, pgste := store.pgste
      asked := asked
      free := by simp [Setting.of,enabled.kind]
      stack := asks
      relro := ⟨store.addr,store.offset,size.trans zero.symm⟩
      outputs := ?_, segments := ?_, page := congrArg UScalar.val copy.page.symm
      loaded := by simp [addresses,nonempty]
      places := rfl, finish := rfl, heads := heads
      thread := ?_, block := ?_, notes := ?_
      told := by simp [interp] }
    · simp only [addresses,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
        over,Slice.from_val,HeaderHandover.slice_val,store.sections,List.map_map]
      rfl
    · simp only [addresses,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
        over,Slice.from_val,HeaderHandover.slice_val,copy.segs,List.map_map]
      rw [← run.loads h]
      rfl
    · refine ⟨over grouped ys,4096#u64,empty,(s.tls,s.pointer),s.has,?_,by simp [empty],
        run.scan.block,run.scan.reserve,?_,fun _ => rfl⟩
      · simp only [addresses,over,Slice.from_val,List.map_map]; rfl
      · simp [TlsStage.Kept,has,addresses,BaldStage.Addresses.block]
    · simp [addresses,BaldStage.Addresses.block,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,tls]
    · obtain ⟨v,e,n⟩ := noGroups h.simple h.row empty empty (by simp [empty])
      refine ⟨empty,empty,v,[],by simp [empty],e,?_,?_,?_⟩
      · rw [n]; exact .nil
      all_goals
        simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,over,
          Slice.from_val,HeaderHandover.slice_val,notes,List.map_nil]
        exact .nil
  have issue (rs : List HeaderRows.Phdr) : ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      (LayoutHeaders.Shows (image (addresses seed ys a) s rs) rows.val →
      Passed (Setting.of program still) o a.relro xs ys i.order (writer x none) (addresses seed ys a)
        rows.val (image (addresses seed ys a) s rs) []) := by
    obtain ⟨found,eq,_,write⟩ := carried whole (build rs) rfl alone paged
    have same := congrArg (fun l : HeaderHandover.From.Headers => l.gnu_property_sec) (DefaultStage.inj (eq.symm.trans of_))
    change found = none at same
    subst found
    exact write [] bounds
  obtain ⟨rows,write,_⟩ := issue []
  obtain ⟨_,write',pass⟩ := issue rows.val
  obtain rfl := core.result.Result.Ok.inj (DefaultStage.inj (write.symm.trans write'))
  exact ⟨of_,rows,write,pass rfl⟩

#print axioms ordinaryOfAtom
#print axioms reservation
#print axioms plan
#print axioms prepare
#print axioms limits
#print axioms pass
end DriverPcRelro
