import DriverPcWritableRoute
import DriverRoutePagesHeaders

/-! Derive the writer bounds and the actual PHDR calls, keeping the
field copies outside translation explicit. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
open SystemLink.Meaning
open SystemLink.Stages (Setting silent)
namespace DriverPcWritable
open DriverRoutePages (Copies Safe)
open LoadStage DriverAddressPass DriverAddressPass.Route LayoutFinished LayoutOrdinary LayoutStage
open HeaderHandover (Layout)
open bald_layout_assign_addresses (AddressInputs)

variable {σ : Type} [bald_output_header_layout.Foreign σ]
  {x : Layout (σ := σ)} {xs ys : Slice Step.Section} {pair : Stack} {s : Scans}
  {a : bald_layout_default_addresses.Addresses} {protect : Bool}
  {last : Slice FinishPages.Segment} {n : Std.Usize} {apart : Bool}

theorem sections (store : Stores x xs ys none pair s a.relro protect)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags)) (direct : ∀ t ∈ xs.val, Row t) :
    (writer x none).outsecs.val.length = xs.val.length ∧ HeaderRows.nodes (writer x none) = 0 := by
  have eq : (writer x none).outsecs.val.map (·.flags) = xs.val.map (·.flags) := by
    simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
      over,Slice.from_val,HeaderHandover.slice_val,store.sections,List.map_map]
    exact flags
  refine ⟨by simpa using congrArg List.length eq,?_⟩
  unfold HeaderRows.nodes
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro t m
  have h : t.flags ∈ xs.val.map (·.flags) := eq ▸ List.mem_map_of_mem m
  obtain ⟨u,mu,e⟩ := List.mem_map.mp h
  have clear : t.flags &&& bald_output_program_headers.bald_layout_mbind.FLAG = 0#u64 := by
    rw [← e,bald_output_program_headers.bald_layout_mbind.FLAG]
    rcases (direct u mu).flags with f|f <;> rw [f] <;> decide
  simp [HeaderRows.bound,clear]

theorem limits (store : Stores x xs ys none pair s a.relro protect)
    (copy : Copies x last n apart pair)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags)) (direct : ∀ t ∈ xs.val, Row t)
    (none_ : s.has = false) (nil : s.groups.val = []) (zero : a.relro.size = 0#u64)
    (loads : last.val.map LayoutHanded.out = a.segments.val.map (fun g => final (DefaultCalls.mapped g)))
    (size : a.segments.val.length = n.val + apart.toNat)
    (safe_ : ∀ g ∈ a.segments.val.map (fun g => final (DefaultCalls.mapped g)), Safe g)
    (few : n.val ≤ xs.val.length) (room : xs.val.length + x.image.spare_program_headers.val + 2 < 2^16) :
    Limits (writer x none) := by
  have tls : x.synthetic.tls = none := by
    have eq := store.tls
    simp [none_] at eq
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
  have len : (writer x none).segments.val.length = n.val + apart.toNat := by
    have e := congrArg List.length seg
    simp only [List.length_map] at e
    exact e.trans size
  have rel : x.dynamic.relro_size = 0#u64 := by rw [store.size,zero,ite_self]
  have interp : x.synthetic.interp_phdr = none := store.interp
  have stack := congrArg Prod.fst store.stack
  change x.image.gnu_stack = pair.1 at stack
  obtain ⟨out,nodes⟩ := sections (a := a) store flags direct
  have total : HeaderKinds.total (writer x none) = n.val + apart.toNat + pair.1.isSome.toNat := by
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
    apply show Safe (HeaderStage.segment g) → _ from fun e => e
    exact safe_ _ (seg ▸ List.mem_map_of_mem m)
  · rw [len,notes,out]
    have := one apart
    omega
  · rw [total]
    change x.image.phnum.val = _ + x.image.spare_program_headers.val
    rw [copy.count]; omega
  · change x.image.phnum.val < _
    rw [copy.count]
    have := one apart
    have := one pair.1.isSome
    omega


variable {p : Selection} {i : AddressInputs (σ := Unit)} {ss : List Step.Section}
  {v : alloc.vec.Vec Seg.Segment} {after : Slice LoadBody.Id} {o : bald_layout_default_addresses.Options}

set_option maxHeartbeats 1600000 in
theorem Pass.headers (pass : Pass p i xs ys ss after v n o a s last)
    (kind : p.options.kind = .exec) (perm : p.options.execStack = false)
    (store : Stores x xs ys none stackPair s a.relro protect)
    (copy : Copies x last n i.headers_apart stackPair) (order : x.sections.order.val = after.val)
    (spare : x.image.spare_program_headers.val = 0)
    (seed₀ : BaldStage.Addresses) (still : Bool) :
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ finish ≤ a.file.val, ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      Passed (Setting.of p still) o a.relro xs ys i.order (writer x none) (placedAt seed₀ o ys a finish)
        rows.val (DriverAddressPass.image (placedAt seed₀ o ys a finish) s rows.val) [] := by
  have h := pass.input
  have flags := pass.flags
  have run := pass.calls
  have zero := pass.placed.empty
  have interp : x.synthetic.interp_phdr = none := store.interp
  have size : x.dynamic.relro_size = 0#u64 := by rw [store.size,zero,ite_self]
  have asks : ∀ code, (Setting.of p still).stack = some code → stackPair.1.isSome ∧ stackPair.2 = code := by
    intro code e
    cases k : silent p <;> simp [Setting.of,perm,k] at e ⊢; assumption
  obtain ⟨finish,le,_,_,_,alone,_,_,safe⟩ := pass.placed.coverage pass.batch pass.image pass.group seed₀
  let seed : BaldStage.Addresses := {seed₀ with finish, headers := o.headers.val}
  have heads : 64 + 56 * x.image.phnum.val ≤ seed.headers := by
    change _ ≤ o.headers.val
    rw [copy.count,spare,pass.reserve]
    exact le_rfl
  have three : a.segments.val.length = 3 := by simpa using congrArg List.length pass.shape
  have nonempty : a.segments.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have page := copy.page
  have segs := copy.segs
  have apart := pass.apart
  have few : i.order.val.length ≤ xs.val.length := by
    simpa using (List.Nodup.subperm h.row.once (l₂ := List.range xs.val.length) (fun k m => by
        obtain ⟨id,mem,rfl⟩ := List.mem_map.mp m
        have e := List.mem_map_of_mem (f := fun i => xs.val[LoadBody.number i]?) mem
        rw [h.row.row] at e
        obtain ⟨_,_,f⟩ := List.mem_map.mp e
        exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp f.symm).1)).length_le
  have room : xs.val.length + 2 < 2^16 := by
    have cap : xs.val.length ≤ i.order.val.length := by
      simpa using (List.Nodup.subperm (List.nodup_range (n := xs.val.length))
        (l₂ := i.order.val.map LoadBody.number) (fun k m =>
          pass.batch.whole k _ (List.getElem?_eq_getElem (List.mem_range.mp m)))).length_le
    rw [h.row.length] at cap
    have := pass.batch.few
    omega
  obtain ⟨has,_,_,nil⟩ := run.scan.emptyResults h flags
  have lim := limits (a := a) store copy flags (fun t m => pass.batch.rows t (pass.batch.mem t m))
    has nil zero (run.loads h) (by rw [three,pass.count,apart]; rfl) safe
    (le_trans pass.bound few) (by rw [spare,Nat.add_zero]; exact room)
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
  have bounds := fits xs ys store.info interp store.frame store.sframe size tls lim
  have paged : Paged (addresses seed ys a) 4096 := ⟨Nat.dvd_refl _,Nat.dvd_refl _,by change valid 4096 = true; decide⟩
  have build (rows : List HeaderRows.Phdr) : Carried (Setting.of p still) o a.relro xs ys i.order x
      (addresses seed ys a) (DriverAddressPass.image (addresses seed ys a) s rows) := by
    refine {
      gnu := store.gnu, machine := store.arch, pgste := store.pgste
      asked := pass.asked.symm
      free := by simp [Setting.of,kind]
      stack := fun code e => by have := asks code e; rw [← store.stack] at this; exact this
      relro := ⟨store.addr,store.offset,size.trans zero.symm⟩
      outputs := ?_, segments := ?_, page := congrArg UScalar.val page.symm
      loaded := by simp [addresses,nonempty]
      places := rfl, finish := rfl, heads := heads
      thread := ?_, block := ?_, notes := ?_
      told := by simp [interp] }
    · simp only [addresses,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
        over,Slice.from_val,HeaderHandover.slice_val,store.sections,List.map_map]
      rfl
    · simp only [addresses,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
        over,Slice.from_val,HeaderHandover.slice_val,segs,List.map_map]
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
      (LayoutHeaders.Shows (DriverAddressPass.image (addresses seed ys a) s rs) rows.val →
      Passed (Setting.of p still) o a.relro xs ys i.order (writer x none) (addresses seed ys a)
        rows.val (DriverAddressPass.image (addresses seed ys a) s rs) []) := by
    obtain ⟨found,eq,_,write⟩ := carried whole (build rs) rfl alone paged
    have same := congrArg (fun l : HeaderHandover.From.Headers => l.gnu_property_sec) (DefaultStage.inj (eq.symm.trans of_))
    change found = none at same
    subst found
    exact write [] bounds
  obtain ⟨rows,write,_⟩ := issue []
  obtain ⟨_,write',pass⟩ := issue rows.val
  obtain rfl := core.result.Result.Ok.inj (DefaultStage.inj (write.symm.trans write'))
  exact ⟨of_,finish,le,rows,write,pass rfl⟩

#print axioms sections
#print axioms limits
#print axioms Pass.headers
end DriverPcWritable
