import OrdinaryRoute
import DriverAddressPass

/-! Join the two translations at the call made by ordinary::options.
The copy of the callee inside the caller translation is foreign. State
its interpretation explicitly, using DefaultCalls.shipped for assignment. -/
open Aeneas Aeneas.Std Result
namespace DriverAddressPass.Route
open LoadStage
open bald_layout_assign_addresses
/-- Give the abstract section fields their callee types. The remaining
abstract types are script and diagnostic state unused on this path. -/
scoped instance model : Foreign Unit where
  type0 := Std.U64
  type1 := Std.U64
  type2 := Unit
  type3 := Std.U64
  type4 := Std.U32
  type5 := Unit
  type6 := Unit
  type7 := Std.U32
  type8 := Std.U8
  type9 := Std.U8
  type10 := Std.U8
  type11 := _root_.bald_layout_default_addresses.bald_layout_merge_types.SectionOrigin
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Unit

def readLink (l : bald_layout_assign_addresses.bald_layout_default_addresses.Link) :
    _root_.bald_layout_default_addresses.Link :=
  { base := l.base, headers := l.headers, page := l.page, relro_page := l.relro_page
    separate := match l.separate with | .Code => .Code | .Loadable => .Loadable | .Off => .Off
    relro := l.relro, now := l.now, reserved := l.reserved, word := l.word, apart := l.apart }

def give (o : _root_.bald_layout_default_addresses.Options) :
    bald_layout_assign_addresses.bald_layout_default_addresses.Options :=
  { base := o.base, headers := o.headers, pages := ⟨o.pages.load,o.pages.relro⟩
    separate := match o.separate with | .Code => .Code | .Loadable => .Loadable | .Off => .Off
    relro := o.relro, now := o.now, lazy := o.lazy, word := o.word, apart := o.apart }

/-- The fields read from AddressInputs and LayoutControl on this branch.
`headers_apart` is the result of load_headers, not a fixed default. -/
structure Site (i : AddressInputs (σ := Unit)) (p : SystemLink.Meaning.Selection) : Prop where
  script : i.script = none
  starts : i.section_start.val = []
  rodata : i.control.rodata_segment = none
  ldata : i.control.ldata_segment = none
  gnu : i.control.ld_lld = false
  normal : i.magic = .Normal
  headers : i.headerless = false
  arch : i.arch = .X86_64
  maxPage : i.control.max_page_size = none
  page : i.page.val = p.options.pageSize
  separate : i.separate = .Loadable
  now : i.now = p.options.now
  ld : ∃ has : Bool, i.ld_relro = (i.headerless && !i.control.ld_lld && p.options.relro && has)
  enabled : i.relro_enabled = (p.options.relro && !i.headerless)

variable {p : SystemLink.Meaning.Selection} {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}
  {i : AddressInputs (σ := Unit)}

theorem arguments (cmd : Command p explicit ns) (site : Site i p) (gs : Slice OrdinaryRoute.Segment)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false) :
    OrdinaryRoute.Plain i gs ∧
    readLink (OrdinaryRoute.link i) = link i.base i.headers_size i.headers_apart p.options.now false := by
  have page : i.page = 4096#u64 := UScalar.eq_of_val_eq (site.page.trans cmd.page)
  refine ⟨⟨site.script,site.starts,site.rodata,site.ldata,site.gnu,site.headers,
    by obtain ⟨_,e⟩ := site.ld; simpa [site.headers] using e,site.normal,(by rw [site.separate]; intro e; cases e),first⟩,?_⟩
  simp [readLink,OrdinaryRoute.link,OrdinaryRoute.guard,site.maxPage,page,site.separate,site.enabled,
    cmd.off,site.now,link]

abbrev Section := OrdinaryRoute.Section Unit
abbrev Segment := OrdinaryRoute.Segment

def wrap (s : DefaultCalls.Given.Section) : Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,s.rank,
    s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

def unwrap (s : Section) : DefaultCalls.Given.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,s.rank,
    s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

def seg (g : DefaultCalls.Given.Segment) : Segment :=
  ⟨g.flags,g.first,g.last,g.vaddr,g.paddr,g.offset,g.filesz,g.memsz,g.align⟩

def unseg (g : Segment) : DefaultCalls.Given.Segment :=
  ⟨g.flags,g.first,g.last,g.vaddr,g.paddr,g.offset,g.filesz,g.memsz,g.align⟩

def undo (o : bald_layout_assign_addresses.bald_layout_default_addresses.Options) :
    _root_.bald_layout_default_addresses.Options :=
  { base := o.base, headers := o.headers, pages := ⟨o.pages.load,o.pages.relro⟩
    separate := match o.separate with | .Code => .Code | .Loadable => .Loadable | .Off => .Off
    relro := o.relro, now := o.now, lazy := o.lazy, word := o.word, apart := o.apart }

def answer (a : _root_.bald_layout_default_addresses.Addresses) :
    bald_layout_assign_addresses.bald_layout_default_addresses.Addresses :=
  ⟨a.base,DefaultCalls.vec seg a.segments,a.memory,a.file,⟨a.relro.address,a.relro.offset,a.relro.size⟩⟩

def error : _root_.bald_layout_default_addresses.Overflow →
    bald_layout_assign_addresses.bald_layout_default_addresses.Overflow
  | .Headers => .Headers
  | .Memory .Load => .Memory .Load
  | .Memory (.Section i) => .Memory (.Section i)
  | .File i e => .File i e

def nil {α : Type} : alloc.vec.Vec α := ⟨empty⟩

/-- The two foreign functions handling data are the other translation.
The three defaults make empty tables. The error type is Unit here. -/
scoped instance calls : bald_layout_assign_addresses.Calls Unit where
  function0 _ _ _ _ := ok ⟨[]⟩
  function1 := ok ⟨nil,⟨[]⟩,none,nil,none,nil,none,none⟩
  function2 _ _ := ok ()
  function3 l xs := do
    let r ← _root_.bald_layout_default_addresses.options (readLink l) (over unwrap xs)
    ok (r.map give)
  function4 xs order gs o := do
    let (r,ys) ← _root_.bald_layout_default_addresses.assign (σ := Unit) (over unwrap xs) order
      (DefaultCalls.vec unseg gs) (undo o)
    ok ((match r with | .Ok a => .Ok (answer a) | .Err e => .Err (error e)),over wrap ys)
  function5 := ok ⟨none,nil,0#u64,nil⟩
  function6 _ _ := ok ()

theorem routed (cmd : Command p explicit ns) (site : Site i p)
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
  obtain ⟨plain,same⟩ := arguments cmd site _ start
  have back : over unwrap (over wrap (over DefaultCalls.given xs)) = over DefaultCalls.given xs :=
    DefaultCalls.over_over (fun _ => rfl) _
  have options : bald_layout_assign_addresses.bald_layout_default_addresses.options (σ := Unit)
      (OrdinaryRoute.link i) (over wrap (over DefaultCalls.given xs)) = ok (some (give o)) := by
    have eq := run.options
    rw [cmd.off] at eq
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

#print axioms arguments
#print axioms routed
end DriverAddressPass.Route
