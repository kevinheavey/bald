import DriverPcWritableAssign

/-! Instantiate the ordinary route with the same foreign functions as
DriverAddressPass.Route. Preserve the selection's protection setting. -/
open Aeneas Aeneas.Std Result
namespace DriverPcWritable
open LoadStage DriverAddressPass DriverAddressPass.Route
open SystemLink.Meaning
open bald_layout_assign_addresses
variable {p : Selection} {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}
  {i : AddressInputs (σ := Unit)}

theorem routed (page : p.options.pageSize = 4096) (site : Site i p)
    {xs ys : Slice Step.Section} {after : Slice LoadBody.Id} {gs : alloc.vec.Vec DefaultCalls.Given.Segment}
    {o : _root_.bald_layout_default_addresses.Options} {a : _root_.bald_layout_default_addresses.Addresses}
    {pair : Stack} {s : Scans} {last : Slice FinishPages.Segment}
    (run : Prepared p explicit ns xs ys i.order after i.base i.headers_size i.headers_apart gs o a pair s last)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    ∃ r rest w, ordinary.route (σ := Unit) i false (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg gs) writes =
      ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧ OrdinaryRoute.Carried i writes (answer a) r := by
  have start : ∃ g, (alloc.vec.Vec.deref (DefaultCalls.vec seg gs)).val[0]? = some g ∧ g.flags.val.testBit 1 = false := by
    obtain ⟨g,e,f⟩ := first
    exact ⟨seg g,by rw [HeaderHandover.deref,HeaderHandover.slice_val,DefaultStage.vec_val]; simp [e],f⟩
  have plain : OrdinaryRoute.Plain i (alloc.vec.Vec.deref (DefaultCalls.vec seg gs)) :=
    ⟨site.script,site.starts,site.rodata,site.ldata,site.gnu,site.headers,
      by obtain ⟨_,e⟩ := site.ld; simpa [site.headers] using e,site.normal,
      (by rw [site.separate]; intro e; cases e),start⟩
  have eq : i.page = 4096#u64 := UScalar.eq_of_val_eq (site.page.trans page)
  have same : readLink (OrdinaryRoute.link i) = link i.base i.headers_size i.headers_apart
      p.options.now p.options.relro := by
    simp [readLink,OrdinaryRoute.link,OrdinaryRoute.guard,site.maxPage,eq,site.separate,site.enabled,
      site.headers,site.now,link]
  have back : over unwrap (over wrap (over DefaultCalls.given xs)) = over DefaultCalls.given xs :=
    DefaultCalls.over_over (fun _ => rfl) _
  have options : bald_layout_assign_addresses.bald_layout_default_addresses.options (σ := Unit)
      (OrdinaryRoute.link i) (over wrap (over DefaultCalls.given xs)) = ok (some (give o)) := by
    have eq := run.options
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
  obtain ⟨r,go,carried⟩ := (OrdinaryRoute.addresses_route i _ _ _ _ writes assigned).1 _ rfl
    ⟨_,rfl⟩ ⟨_,rfl⟩ (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨rest,w,result⟩ := (OrdinaryRoute.link_route i false _ _ writes site.arch).2 rfl plain _ _ _ options go
  exact ⟨r,rest,w,result,carried⟩

variable {xs : Slice Step.Section} {ss : List Step.Section} {order : Slice LoadBody.Id}

theorem Batch.simple {now} (b : Batch xs order ss now) : Simple xs := by
  refine ⟨?_,?_,fun s m => b.page s (b.mem s m)⟩
  · intro s m
    rcases (b.rows s (b.mem s m)).flags with e|e <;> rw [e] <;> decide
  · intro s m
    rcases (b.rows s (b.mem s m)).kind with e|⟨e,_⟩ <;> rw [e] <;> decide

/-- The source-level fields of prepare not supplied by the translated calls.
The GNU header policy places headers off executable code, with one extra
stack row and no special rows or spares. -/
structure SiteFields (i : AddressInputs (σ := Unit)) (p : Selection) : Prop where
  site : Site i p
  page : p.options.pageSize = 4096
  base : i.base = 4194304#u64
  ro : i.rosegment = true
  xo : i.control.xosegment = false
  apart : i.headers_apart = true
  size : i.headers_size = 288#u64

theorem options (s : SiteFields i p) (b : Batch xs i.order ss p.options.now) :
    ∃ o, _root_.bald_layout_default_addresses.options
        (link i.base i.headers_size i.headers_apart p.options.now p.options.relro)
        (over DefaultCalls.given xs) = ok (some o) ∧
      Image o ∧ o.now = p.options.now ∧ o.relro = p.options.relro ∧ o.headers.val = 288 := by
  obtain ⟨r,run,yes,no⟩ := OrdinaryOptions.options_exact
    (link i.base i.headers_size i.headers_apart p.options.now p.options.relro) (over DefaultCalls.given xs)
  cases r with
  | none =>
    rcases no rfl with ⟨t,mem,wide⟩ | bad
    · simp only [over,Slice.from_val,List.mem_map] at mem
      obtain ⟨x,m,rfl⟩ := mem
      exact absurd wide.1 (Nat.not_lt.mpr (b.simple.page x m))
    · exact absurd ⟨⟨12,rfl⟩,⟨12,rfl⟩⟩ bad
  | some o =>
    have g := (yes o rfl).1
    have base : o.base = 4194304#u64 := g.base.trans s.base
    have head : o.headers = 288#u64 := g.headers.trans s.size
    have load : UScalar.val (ty := .U64) o.pages.load = 4096 := g.load
    have guard : UScalar.val (ty := .U64) o.pages.relro = 4096 := g.relroPage
    have word : o.word = 8#u64 := g.word
    refine ⟨o,run,⟨⟨?_,UScalar.eq_of_val_eq load,?_,g.apart.trans s.apart,rfl⟩,
      by rw [base]; decide,by rw [base]; decide,by rw [base,head]; decide,
      by rw [head]; decide,by rw [head]; decide⟩,g.now,g.relro,by rw [head]; rfl⟩
    · constructor
      · change Relr.Dynamic.Place.valid (UScalar.val (ty := .U64) o.pages.load) = true
        rw [load]; decide
      · change Relr.Dynamic.Place.valid (UScalar.val (ty := .U64) o.pages.relro) = true
        rw [guard]; decide
      · change Relr.Dynamic.Place.valid o.word.val = true
        rw [word]; decide
    · change DefaultCalls.separate o.separate = _
      rw [g.separate]; rfl

abbrev stackPair : Stack := (some 0#u64,false)

structure Pass (p : Selection) (i : AddressInputs (σ := Unit)) (xs ys : Slice Step.Section)
    (ss : List Step.Section) (after : Slice LoadBody.Id) (v : alloc.vec.Vec Seg.Segment)
    (n : Std.Usize) (o : _root_.bald_layout_default_addresses.Options)
    (a : _root_.bald_layout_default_addresses.Addresses) (scan : Scans) (last : Slice FinishPages.Segment) : Prop where
  batch : Batch xs i.order ss o.now
  input : Input xs i.order after ss
  built : bald_layout_segments.build_load_segments () (over grouped xs) i.order (.Normal,.X86_64,false)
    i.rosegment i.page i.section_start (false,false,i.control.xosegment) (false,none,true,i.base) = ok (v,false)
  first : ∃ g, (DefaultCalls.vec DefaultCalls.back v).val[0]? = some g ∧ g.flags.val.testBit 1 = false
  group : bald_layout_segments.default_segments (over grouped xs) i.order DriverRoutePages.policy = ok v
  groups : DriverRoutePages.Groups ss v
  mapped : bald_layout_segments.mapped_load_count v.slice (over grouped xs) i.order (!i.headers_apart) = ok n
  count : n.val = 2
  bound : n.val ≤ i.order.val.length
  apart : i.headers_apart = true
  reserve : o.headers.val = 64 + 56 * (n.val + 1 + i.headers_apart.toNat)
  image : Image o
  asked : o.relro = p.options.relro
  placed : Assigned xs ys i.order v o a
  shape : a.segments.val.map (fun g => span (DefaultCalls.mapped g)) = [(1,0,4),(0,0,5),(1,2,6)]
  flags : ys.val.map (·.flags) = xs.val.map (·.flags)
  calls : Prepared p (some false) [.Missing,.Missing] xs ys i.order after i.base i.headers_size
    i.headers_apart (DefaultCalls.vec DefaultCalls.back v) o a stackPair scan last

/-- Arbitrary storage order and arbitrary admitted sizes and alignments.
The last writable host may be empty NOBITS. -/
theorem pc_address_pass (s : SiteFields i p) {x y z : Step.Section}
    (b : Batch xs i.order [x,y,z] p.options.now) (rx : x.flags = 6#u64)
    (rw : y.flags = 3#u64) (tail : z.flags = 3#u64) (code : 0 < x.size.val)
    (data : 0 < y.size.val) (after : Slice LoadBody.Id)
    (filter_ : ∃ keep : LoadBody.Id → Bool, after.val = i.order.val.filter keep) :
    ∃ ys v n o a scan last, Pass p i xs ys [x,y,z] after v n o a scan last := by
  obtain ⟨v,group,l,built⟩ := build b.row b.rows i.base i.section_start s.site.starts
  have file : y.sh_type = 1#u32 := (b.rows y (by simp)).kind.resolve_right (fun e => (Nat.ne_of_gt data) e.2.2)
  have text : x.sh_type = 1#u32 := (b.rows x (by simp)).kind.resolve_right (fun e => (Nat.ne_of_gt code) e.2.2)
  obtain ⟨u,w,vs,a₀,a₁,fa,b₀,b₁,fb⟩ := pair b.rows l rx rw tail file
  have pay : ∀ g ∈ v.val, Payload [x,y,z] g := by
    rw [vs]
    refine List.forall_mem_cons.mpr ⟨⟨0,x,a₀.le,a₁.ge,rfl,text,code⟩,?_⟩
    exact List.forall_mem_singleton.mpr ⟨1,y,b₀.le,by omega,rfl,file,data⟩
  obtain ⟨n,mapped,len,few⟩ := count b.row l pay i.headers_apart
  have two : n.val = 2 := by rw [len,vs]; rfl
  obtain ⟨o,opt,img,now,asked,reserve⟩ := options s b
  have batch : Batch xs i.order [x,y,z] o.now := now.symm ▸ b
  obtain ⟨ys,a,placed⟩ := succeeds batch img l pay
  obtain ⟨_,_,_,_,site,_⟩ := placed.coverage batch img group (DefaultStage.alone [] 4096 0)
  have flags : ys.val.map (·.flags) = xs.val.map (·.flags) := placedFlags rfl site rfl
  have page : i.page = 4096#u64 := UScalar.eq_of_val_eq (s.site.page.trans s.page)
  have input : Input xs i.order after [x,y,z] := ⟨b.simple,b.row,filter_,by rw [b.row.length]; scalar_tac⟩
  obtain ⟨scan,scanned,_⟩ := scans b.simple b.row flags after
  obtain ⟨keep,filtered⟩ := filter_
  obtain ⟨moved,last,e,r,_⟩ := LayoutHanded.segments_on keep a.segments.slice i.order after
    input.once filtered input.small 4096#u64 false (.inr rfl)
  refine ⟨ys,v,n,o,a,scan,last,batch,input,by rw [s.ro,page,s.xo]; exact built,?_,group,l,mapped,two,few,s.apart,
    by rw [two,s.apart,reserve]; rfl,img,asked,placed,?_,flags,⟨rfl,opt,placed.run,scanned,moved,e,r⟩⟩
  · refine ⟨DefaultCalls.back u,by rw [DefaultStage.vec_val,vs]; rfl,?_⟩
    change u.flags.val.testBit 1 = false
    rw [fa]; decide
  rw [placed.shape,vs]
  simp [span,a₀,a₁,b₀,b₁,fa,fb]

theorem Pass.route {ys after v n o a scan last} (run : Pass p i xs ys ss after v n o a scan last)
    (s : SiteFields i p) (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    ∃ r rest w, ordinary.route (σ := Unit) i false (over wrap (over DefaultCalls.given xs))
      (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)) writes =
      ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧ OrdinaryRoute.Carried i writes (answer a) r :=
  routed s.page s.site run.calls run.first writes

#print axioms Pass.route
#print axioms routed
#print axioms Batch.simple
#print axioms options
#print axioms pc_address_pass
end DriverPcWritable
