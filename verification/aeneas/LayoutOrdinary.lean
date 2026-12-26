import LayoutLeads
import LayoutUse
import LoadBuild
import OrdinaryStage

/-! **The layout of an ordinary link in GNU mode:** what `bald_layout_default_order::arrange` and `bald_layout_default_addresses::assign` make of its sections, with
the program headers of `bald_output_program_headers`, satisfies every condition of the claim about places and headers. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
namespace LayoutOrdinary
open LoadStage LayoutStage LayoutImages OrdinaryStage
open LayoutPlaces (Use rooms Suits)
open LayoutHeaders (Loads leader)
open SystemLink.Stages (LayoutImage Setting)
variable {σ : Type} [bald_layout_builtin_order.Foreign σ]

/-- What an ordinary link has besides `Ready`: the tests that decide about RELRO agree with what the sections are for. -/
structure Uses (now : Bool) (o : bald_layout_default_addresses.Options) (uses : Nat → Use) (outs : Slice Step.Section) : Prop where
  known : ∀ (k : Nat) s, outs.val[k]? = some s → loaded s → LoadPlace.overlay s = false → ∃ lazy,
    bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok lazy ∧ LayoutUse.Known now lazy o.lazy.val s (uses k)
  suits : Suits uses (outs.val.map staged)
  /-- A `.bss` with bytes in the file would grow in the file too. -/
  bss : ∀ s ∈ outs.val, bytes s.name = str ".bss" → s.sh_type.val = 8

/-- A section in the translation of `note_groups`. -/
def grouped_ (s : Step.Section) : bald_layout_note_groups.bald_layout_merge_types.OutputSection := NoteStage.noted (staged s)

/-- What the drivers pass on: the writer of the headers gets the layout that `assign` made, and the rows of the special headers are those of the image. -/
structure Passed (q : Setting) (o : bald_layout_default_addresses.Options) (r : bald_layout_default_addresses.Relro)
    (outs' final_ : Slice Step.Section) (order : Slice LoadBody.Id) (l : bald_output_program_headers.ElfHeaderLayout)
    (a : BaldStage.Addresses) (rows : List HeaderRows.Phdr) (i : LayoutImage) (lead : List (Nat × Nat)) : Prop where
  written : Written l a rows i
  relro : l.relro = if r.size.val = 0 then none else some ⟨r.offset,r.address,r.size⟩
  asked : q.relro = o.relro
  heads : 64 + 56 * i.headers.length ≤ a.headers
  /-- The block and the thread pointer come from `tls_layout_in`. The block stays if `has_tls_sections_in` finds a section before the addresses are known. -/
  thread : ∃ (placed_ : Slice TlsStage.Seg) (page : Std.U64) (none_ : Slice Std.Usize) (t : Option bald_layout_segments.bald_layout_types.TlsInfo × Std.U64) (has : Bool),
    a.outputs = placed_.val.map TlsStage.out ∧ none_.val = [] ∧ bald_layout_segments.tls_layout_in placed_ .X86_64 page (false,none_) = ok t ∧
      bald_layout_segments.has_tls_sections_in (over grouped outs') false = ok has ∧ TlsStage.Kept a (t.1.filter fun _ => has) ∧ (q.shared = false → i.pointer = t.2.val)
  /-- The loader chooses the address of a PIE and of a library, which start at zero. -/
  free : q.moves = true → (l.pie = true ∨ l.lld = true) ∧ UScalar.val (ty := .U64) o.base = 0
  /-- The notes are in the groups of `note_groups`, with their places from `note_segment`. -/
  notes : ∃ (anchors : Slice Std.I64) (starts : Slice (String × Std.U64)) (v : alloc.vec.Vec NoteGroups.Group) (ns : List bald_layout_note_groups.bald_layout_records.NoteSegment),
    starts.val = [] ∧ bald_layout_note_groups.note_groups (over grouped_ outs') order (none,anchors) starts = ok v ∧
      List.Forall₂ (fun g n => bald_layout_note_groups.note_segment (over grouped_ final_) order g = ok n) v.val ns ∧
      List.Forall₂ LayoutNotes.Same ns l.note_segments.val ∧ List.Forall₂ (fun n m => m.align = n.align) ns l.note_segments.val
  /-- `lead` names the sections that the writer gets for its special headers. -/
  named : ∀ kind ∈ LayoutImage.leading, (lead.filter (·.1 == kind)).map (·.2) = (leader l kind).toList.map (·.val)
  /-- Those are sections of the loaded program. -/
  live : ∀ kind ∈ LayoutImage.leading, ∀ id, leader l kind = some id → ∃ s, final_.val[id.val]? = some s ∧ loaded s
  /-- The one with the processor features is a note, aligned to eight bytes. -/
  property : ∀ id, l.gnu_property_sec = some id → ∃ s, outs'.val[id.val]? = some s ∧ s.sh_type.val = 7 ∧ 0 < s.size.val ∧ s.align.val = 8
  /-- `has_phdr_header` asks for PT_PHDR if there is a loader. -/
  told : q.shared = false → HeaderKinds.interpreter l ≠ none → l.phdr = true
  stack : ∀ code, q.stack = some code → l.gnu_stack.isSome ∧ l.stack_exec = code
  loaded : a.segments ≠ []
  size : rows.length = l.phnum.val

/-- `has_tls_sections_in` finds a thread-local section of the finished layout before the addresses are known. -/
private theorem found_ {now : Bool} {outs outs' : Slice Step.Section} {order : Slice LoadBody.Id} {ss ss' : List Step.Section} {top : Nat}
    {a : BaldStage.Addresses} {has : Bool} (row : LoadBody.Ordered outs' order ss)
    (from_ : ∀ s ∈ ss, ∃ x ∈ outs.val, DefaultOrder.Kept now x s) (sited : Sited (outs.val.map staged) a)
    (keeps : ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' →
      s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val)
    (spots : DefaultStage.Covers order ss' a) (threaded : Threaded outs ss top)
    (asked_ : bald_layout_segments.has_tls_sections_in (over grouped outs') false = ok has) {u : Out.Section} (mu : u ∈ a.outputs)
    (able : LinkReference.Tls.Audit.Holds (TlsStage.view u)) : has = true := by
  -- It is a section of the order, which has its flags and inputs from the start.
  have thread_ : u.flags.val.testBit 10 = true := by
    by_contra no
    have h : u.flags.val &&& 2^10 ≠ 0 := able.1
    rw [Nat.and_two_pow,Bool.not_eq_true _ |>.mp no] at h
    exact h rfl
  have back {s : Step.Section} (h : s ∈ ss) : s ∈ outs'.val ∧ ∃ x ∈ outs.val, DefaultOrder.Kept now x s := by
    refine ⟨?_,from_ s h⟩
    have m : some s ∈ ss.map some := List.mem_map_of_mem h
    rw [← row.row] at m
    obtain ⟨id,-,e⟩ := List.mem_map.mp m
    exact List.mem_of_getElem? e
  obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mu
  obtain ⟨y,g⟩ : ∃ y, (outs.val.map staged)[k]? = some y := ⟨_,List.getElem?_eq_getElem (by rw [← sited.same.1]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
  have flags_ := (sited.same.2 k y u g f).1
  obtain ⟨z,g',rfl⟩ : ∃ z, outs.val[k]? = some z ∧ staged z = y := by simpa using g
  have flags_ : u.flags = z.flags := flags_
  have mapped := (threaded.kind z (List.mem_of_getElem? g') (by rw [← flags_]; exact thread_)).1
  obtain ⟨t',mt,-,e,-⟩ := spots.listed u mu (by rw [flags_]; exact mapped)
  obtain ⟨j,f'⟩ := List.mem_iff_getElem?.mp mt
  obtain ⟨s,f⟩ : ∃ s, ss[j]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← keeps.1]; exact (List.getElem?_eq_some_iff.mp f').1)⟩
  obtain ⟨flags₂,-,-⟩ := keeps.2 j s t' f f'
  obtain ⟨ms,x,mx',kept_⟩ := back (List.mem_of_getElem? f)
  have flags₃ : x.flags = u.flags := by
    have a : s.flags = x.flags := by rw [kept_.same]
    have b : u.flags = t'.flags := by rw [e]; rfl
    rw [b,flags₂,a]
  have thread₃ : x.flags.val.testBit 10 = true := by rw [flags₃]; exact thread_
  have view_ : (TlsStage.view (TlsStage.out (grouped s))).flags = x.flags.val ∧ (TlsStage.view (TlsStage.out (grouped s))).size = x.size.val ∧
      (TlsStage.view (TlsStage.out (grouped s))).inputs = (TlsStage.view (staged x)).inputs ∧ (grouped s).sh_type = x.sh_type := by
    rw [kept_.same]; exact ⟨rfl,rfl,rfl,rfl⟩
  have holds : LinkReference.Tls.Audit.Holds (TlsStage.view (TlsStage.out (grouped s))) :=
    ⟨by rw [view_.1,flags₃]; exact able.1,by rw [view_.2.1]; exact Nat.ne_of_gt (threaded.kind x mx' thread₃).2.2⟩
  have ms : grouped s ∈ (over grouped outs').val := by simpa [over] using ⟨s,ms,rfl⟩
  exact TlsStage.reserved asked_ ms holds (by rw [view_.2.2.1,view_.2.2.2]; exact threaded.filled x mx' thread₃)

theorem claimed (total : SectionKeys.Total σ)
    {now : Bool} {link : OrderCalls.Given.Rules} (native : RankLink.Native now (OrderCalls.rules link))
    {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    (tests : ∀ s, bald_layout_builtin_step.relro.in_relro_for s now false = ok (T s).relro ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    {outs : Slice Step.Section} {o : bald_layout_default_addresses.Options} {r : bald_layout_segments.Grouping} (R : Ready now outs o r)
    {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (inputs : F)
    (ranks : NotePlaces.Total (inst.call_once inputs ())) (shared : Bool) (own : 4096 ∣ UScalar.val (ty := .U64) o.pages.relro)
    {uses : Nat → Use} (U : Uses now o uses outs) :
    ∃ (order : alloc.vec.Vec OrderCalls.Given.Id) (outs' : Slice Step.Section),
      bald_layout_default_order.arrange (σ := Unit) inst (over OrderCalls.given outs) link 62#u16 shared inputs =
        ok (order,over OrderCalls.given outs') ∧
      ∀ (v : alloc.vec.Vec Seg.Segment) (g : alloc.vec.Vec DefaultCalls.Given.Segment) A outs₂,
        bald_layout_segments.default_segments (over grouped outs') order.slice r = ok v → g.val = v.val.map DefaultCalls.back →
        bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given outs') order.slice g o = ok (.Ok A,outs₂) →
        A.memory.val < 2^47 →
        ∃ (final_ : Slice Step.Section) (finish : Std.U64) (ss : List Step.Section),
          outs₂ = over DefaultCalls.given final_ ∧ (∀ s ∈ ss, ∃ x ∈ outs.val, DefaultOrder.Kept now x s) ∧
          -- The driver gets the same LOADs.
          (∀ diagnostics arch headerless page base starts, starts.val = [] → r.lld = false →
            bald_layout_segments.build_load_segments diagnostics (over grouped outs') order.slice (.Normal,arch,headerless) r.rosegment page starts (false,false,r.xosegment)
              (false,none,r.scriptless,base) = ok (v,false)) ∧
          (Plain o T ss → Threaded outs ss (A.memory.val + ((ss.map LoadCosts.hang).sum + o.word.val)) →
          ∀ (a : BaldStage.Addresses) l rows i q lead, a.outputs = final_.val.map staged →
            a.segments = A.segments.val.map (fun g => final (DefaultCalls.mapped g)) → a.finish = finish.val →
            Paged a (UScalar.val (ty := .U64) o.pages.load) → a.headers ≤ o.headers.val → Passed q o A.relro outs' final_ order.slice l a rows i lead →
            ∀ c ∈ i.parts q (rooms uses (outs.val.map staged)) lead, c.2 = true) := by
  obtain ⟨order,outs',run,spec⟩ := placed total native tests R inst inputs ranks shared
  refine ⟨order,outs',run,fun v g A outs₂ groups is go low => ?_⟩
  obtain ⟨loaded_,final_,finish,bss,ss,ss',out,row,from_,kinds,loads,none_,-,-,all_⟩ := spec v g A outs₂ groups is go low
  refine ⟨final_,finish,ss,out,from_,fun diagnostics arch headerless page base starts empty gnu => ?_,fun plain threaded a l rows i q lead outputs segments ends paged heads P => ?_⟩
  · obtain ⟨lld,scriptless,ro,xo,ins⟩ := r
    obtain ⟨rfl,rfl⟩ := R.grouping
    obtain rfl : lld = false := gnu
    have U := kinds.usual
    obtain ⟨w,made,-,built⟩ := LoadBuild.built (ss := ss.map grouped) {
      front := fun i j s t lt f f' al => by
        obtain ⟨x,g,rfl⟩ : ∃ x, ss[i]? = some x ∧ grouped x = s := by simpa using f
        obtain ⟨y,g',rfl⟩ : ∃ y, ss[j]? = some y ∧ grouped y = t := by simpa using f'
        exact U.front i j x y lt g g' al
      split := List.forall_mem_map.mpr U.split
      zeros := List.forall_mem_map.mpr U.zeros } (ordered row) diagnostics arch headerless xo scriptless page base starts empty
    obtain rfl : w = v := by simpa using made.symm.trans groups
    exact built
  obtain ⟨sited,alone,low_,⟨start,laid⟩,spots,sizes,threads,covers,lodged,-,-,fenced,-,-⟩ := all_ a outputs segments ends paged heads
  obtain ⟨t₁,t₂,t₃⟩ := threads threaded
  obtain ⟨placed_,page,no_,t,has,same,members,made,asked_,kept,pointed⟩ := P.thread
  obtain ⟨block,pointer⟩ := TlsStage.header same members made (fun h => by cases h) t₁.power fun s m h => t₁.low s m h s m h
  have own_ : a.block = Relr.Dynamic.TlsLayout.Mir.layout false (a.outputs.map TlsStage.view) := by
    cases has with
    | true => rw [← block,kept]; cases t.1 <;> rfl
    | false =>
      rw [(by rw [kept]; cases t.1 <;> rfl : a.block = none),eq_comm,Relr.Dynamic.TlsLayout.absent]
      intro x mx able
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mx
      cases found_ row from_ sited loads.keeps spots threaded asked_ mu ⟨able.1,by simpa using able.2⟩
  have some_ {x} (h : l.relro = some x) : A.relro.size.val ≠ 0 ∧ x = ⟨A.relro.offset,A.relro.address,A.relro.size⟩ ∧ o.relro = true := by
    rw [P.relro] at h
    split at h
    · cases h
    · rename_i z
      refine ⟨z,(Option.some.inj h).symm,?_⟩
      by_contra no
      exact z (none_ (by simpa using no))
  obtain ⟨anchors,starts,v',ns,empty,run',made,same',aligns⟩ := P.notes
  have placed₀ : NoteStage.Placed (over grouped_ outs') order.slice (ss.map staged) := by
    have e := congrArg (List.map (Option.map grouped_)) row.row
    simp only [List.map_map] at e
    unfold NoteStage.Placed
    rw [List.map_map]
    exact (List.map_congr_left fun id _ => by simp [over]; rfl).trans e
  have placed₁ : ∀ (k : Nat) x, (ss'.map staged)[k]? = some x → Lives x → NoteGroups.At (over grouped_ final_) order.slice k (NoteStage.noted x) := fun k x f live => by
    obtain ⟨t,g,rfl⟩ : ∃ t, ss'[k]? = some t ∧ staged t = x := by simpa using f
    obtain ⟨id,h⟩ : ∃ id, order.slice.val[k]? = some id := by
      have := congrArg List.length loads.row.row
      simp only [List.length_map] at this
      exact ⟨_,List.getElem?_eq_getElem (by rw [this]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
    obtain ⟨y,q,whole⟩ := spots.spot k id t h g
    refine ⟨id,h,?_⟩
    rw [outputs,List.getElem?_map,Option.map_eq_some_iff] at q
    obtain ⟨z,q,e⟩ := q
    have q : final_.val[NoteGroups.number id]? = some z := q
    have there : (over grouped_ final_).val = final_.val.map grouped_ := by simp [over]
    rw [there,List.getElem?_map,q]
    show some (NoteStage.noted (staged z)) = _
    rw [e,whole live]
  -- The section of a special header is in the order, before and after the addresses are known.
  have there {id : Std.U32} {s : Step.Section} {x} (f : final_.val[id.val]? = some s) (on : loaded s) (g : l.outsecs.val[id.val]? = some x) :
      x.flags.val.testBit 1 ∧ ∃ (k : Nat) (t : Step.Section), ss[k]? = outs'.val[id.val]? ∧ ss'[k]? = some t ∧ loaded t ∧ x.addr = t.addr ∧ x.size = t.size := by
    have f₁ : a.outputs[id.val]? = some (staged s) := by rw [outputs,List.getElem?_map,f]; rfl
    have f₂ : a.outputs[id.val]? = some (LayoutRows.out x) := by rw [P.written.outputs,List.getElem?_map,g]; rfl
    have same := Option.some.inj (f₁.symm.trans f₂)
    have bit := (allocated_bit s).mp on
    obtain ⟨k,id',t,h,number,h',live,e⟩ := spots.at_ _ _ f₁ bit
    have e := same.symm.trans e
    have fl : s.flags = x.flags := congrArg (·.flags) same
    refine ⟨fl ▸ bit,k,t,?_,h',live,congrArg (·.addr) e,congrArg (·.size) e⟩
    have r := congrArg (·[k]?) row.row
    simp only [List.getElem?_map,h,Option.map_some] at r
    have r : some outs'.val[LoadBody.number id']? = ss[k]?.map some := r
    rw [number] at r
    cases q : ss[k]? with
    | none => rw [q] at r; cases r
    | some y => rw [q] at r; exact (Option.some.inj r).symm
  have leads := LayoutLeads.leads P.written P.named (fun kind mem id is x g => by
      obtain ⟨s,f,on⟩ := P.live kind mem id is
      exact (there f on g).1) fun id is x g => by
    obtain ⟨s,f,on⟩ := P.live 0x6474e553 (by decide) id (by simpa [leader] using is)
    obtain ⟨-,k,t,h,h',live,addr,size⟩ := there f on g
    obtain ⟨s,f,ty,some_,al⟩ := P.property id is
    rw [f] at h
    obtain ⟨-,ty',-⟩ := loads.keeps.2 k s t h h'
    obtain ⟨j,n,m,fn,fm,lo,hi,eight⟩ := LayoutNotes.near laid placed₀ placed₁ anchors starts empty run' made same' h h'
      ((allocated_bit t).mp live) (by rw [ty']; exact ty) some_
    refine ⟨j,n,m,fm,?_,by rw [addr]; exact lo,by rw [addr,size]; exact hi,by rw [eight,(UScalar.eq_of_val_eq al : s.align = 8#u64)]⟩
    obtain ⟨hn,en⟩ := List.getElem?_eq_some_iff.mp fn
    obtain ⟨hm,em⟩ := List.getElem?_eq_some_iff.mp fm
    rw [← en,← em]
    exact (List.forall₂_iff_get.mp aligns).2 j hn hm
  have notes := LayoutNotes.passed P.written laid spots (fun k s s' f f' ty => by
      refine loads.padded k s s' f f' fun grows => ?_
      obtain ⟨x,mx,kept⟩ := from_ s (List.mem_of_getElem? f)
      have name_ := PaddedBss.named row loads.chosen grows f
      have z := U.bss x mx (by rw [kept.same] at name_; exact name_)
      have t := (loads.keeps.2 k s s' f f').2.1
      rw [t,kept.same,z] at ty
      exact absurd ty (by decide))
    placed₀ placed₁
    anchors starts empty run' made same'
  refine good P.written (q := q) (uses := uses) (before := outs.val.map staged) (lead := lead) {
    sited, alone, threads := t₁, leading := t₂, discrete := t₃, heads := P.heads, suits := U.suits, own := own_, pointer := fun no x is => (pointed no).trans (pointer x (own_ ▸ is))
    free := fun m => ⟨(P.free m).1,fun g mg z => by
      have := low_ (by have := P.heads; omega) g mg z
      have := (P.free m).2
      omega⟩, notes := notes.1, leads, told := P.told, stack := P.stack, stored := notes.2, size := P.size
    table := fun _ => ?table
    sizes := fun k x y f f' on z => ?_
    fence := fun x h => ?_
    off := fun no => ?_
    covers := fun yes => ?_
    lodged := fun x h => ?_ }
  case table =>
    -- The headers are in the first LOAD.
    obtain ⟨g,mg,z,big⟩ := alone.front P.loaded
    rw [P.written.segments] at mg
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
    have z : s.offset.val = 0 := z
    have big : a.headers ≤ s.filesz.val := big
    have fits := P.heads
    have rows_ : i.headers = rows.map LayoutHeaders.shown := P.written.shows_
    rw [rows_,List.length_map,P.size] at fits
    exact ⟨s,ms,by omega,by omega⟩
  · obtain ⟨s,h,rfl⟩ : ∃ s, outs.val[k]? = some s ∧ staged s = x := by simpa using f
    exact sizes k s y h f' on fun n => z (U.bss s (List.mem_of_getElem? h) n)
  · obtain ⟨z,rfl,yes⟩ := some_ h
    exact fenced yes z
  · cases e : l.relro with
    | none => rfl
    | some x => have := (some_ e).2.2; rw [← P.asked,no] at this; cases this
  · have yes : o.relro = true := by rw [← P.asked]; exact yes
    have same : range l = LayoutRelro.range A.relro := by
      unfold range LayoutRelro.range
      rw [P.relro]
      split <;> rfl
    rw [same]
    refine covers yes own plain uses fun k s s' f kept l' own' => ?_
    have fl : s'.flags = s.flags := by rw [kept.same]
    have ty : s'.sh_type = s.sh_type := by rw [kept.same]
    have nm : s'.name = s.name := by rw [kept.same]
    have inp : s'.inputs = s.inputs := by rw [kept.same]
    have cmd : s'.script_command = s.script_command := by rw [kept.same]
    obtain ⟨lazy,slots,known⟩ := U.known k s f (by rw [allocated_bit,← fl,← allocated_bit]; exact l') (by
      unfold LoadPlace.overlay LoadPlace.zero at own' ⊢; rw [← fl,← ty]; exact own')
    have script : s.script_command = none := by
      have p := (R.sections.plain s (List.mem_of_getElem? f) s'.rank kept.rank).linker
      exact p
    refine LayoutUse.fits (now := now) (lazy := lazy) (tests s') (by rw [inp]; exact slots) (cmd.trans script) own' ?_
    cases known with
    | still h => exact .still h
    | early h w settled is => exact .early h (by rw [fl]; exact w) settled (by rw [fl,nm]; exact is)
    | data h t no => exact .data h (by rw [fl]; exact t) (by rw [nm]; exact no)
    | slots h n z le => exact .slots h n z le
  · obtain ⟨z,rfl,yes⟩ := some_ h
    exact lodged yes plain z

#print axioms claimed
end LayoutOrdinary
