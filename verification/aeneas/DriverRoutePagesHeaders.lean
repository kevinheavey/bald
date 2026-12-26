import DriverRoutePagesAssign

/-! Reconcile the driver's reservation, made before assignment, with
the kinds and number of rows seen after assignment and renumbering. -/
open Aeneas Aeneas.Std Result
namespace DriverRoutePages
open LoadStage DriverAddressPass LayoutFinished
open HeaderHandover (Layout)

variable {σ : Type} [bald_output_header_layout.Foreign σ]
  {x : Layout (σ := σ)} {xs ys : Slice Step.Section} {pair : Stack} {s : Scans}
  {a : bald_layout_default_addresses.Addresses} {protect : Bool}
  {last : Slice FinishPages.Segment} {n : Std.Usize} {apart : Bool}

/-- Copies in prepare outside the translated calls. Here n is the return
of mapped_load_count, before the optional header LOAD is inserted.
The static extras are the stack and any spare slots. -/
structure Copies (x : Layout (σ := σ)) (last : Slice FinishPages.Segment)
    (n : Std.Usize) (apart : Bool) (pair : Stack) : Prop where
  segs : x.image.segments.val = last.val.map exportSegment
  page : x.image.load_align = 4096#u64
  phdr : x.image.phdr = false
  nobtcfi : x.image.openbsd_nobtcfi = false
  wx : x.image.openbsd_wxneeded = false
  count : x.image.phnum.val = n.val + (pair.1.isSome.toNat + x.image.spare_program_headers.val) + apart.toNat

theorem sections (store : Stores x xs ys none pair s a.relro protect)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags)) (direct : ∀ t ∈ xs.val, Direct t) :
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
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags)) (direct : ∀ t ∈ xs.val, Direct t)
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

#print axioms sections
#print axioms limits
end DriverRoutePages
