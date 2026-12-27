import DriverHeaderRowsEmitted
import DriverPcWritableHeaders

/-! Connect the two consumers of assignment. The finish used for
file bounds is the one from coverage. The existential finish in
Pass.headers cannot be identified by uniqueness, and is not needed:
the header operands depend only on the other projections. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderRows
open LoadStage DriverAddressPass DriverAddressPass.Route LayoutFinished DriverPcWritable
open DriverRoutePages (Copies)
open HeaderStage (Work)
open HeaderHandover (Layout)
open bald_layout_assign_addresses (AddressInputs)
open SystemLink.Meaning
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {σ : Type} [bald_output_header_layout.Foreign σ]
  {x : Layout (σ := σ)} {xs ys : Slice Step.Section} {s : Scans}
  {a : bald_layout_default_addresses.Addresses} {protect : Bool}
  {last : Slice FinishPages.Segment} {n : Std.Usize}
  {p : Selection} {i : AddressInputs (σ := Unit)} {ss : List Step.Section}
  {v : alloc.vec.Vec Seg.Segment} {after : Slice LoadBody.Id} {o : bald_layout_default_addresses.Options}

theorem plain (pass : Pass p i xs ys ss after v n o a s last)
    (store : Stores x xs ys none stackPair s a.relro protect) :
    Plain (writer x none) := by
  obtain ⟨has,_,_,nil⟩ := pass.calls.scan.emptyResults pass.input pass.flags
  have tls : x.synthetic.tls = none := by
    have eq := store.tls
    simp [has] at eq
    exact eq
  have size : x.dynamic.relro_size = 0#u64 := by rw [store.size,pass.placed.empty,ite_self]
  have notes : x.image.note_segs.val = [] := List.length_eq_zero_iff.mp (by rw [store.notes,nil]; rfl)
  refine ⟨rfl,store.frame,?_,(DriverPcWritable.sections (a := a) store pass.flags
    (fun t m => pass.batch.rows t (pass.batch.mem t m))).2,?_,?_,?_⟩
  all_goals simp [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
    over,HeaderHandover.slice_val,store.sframe,notes,tls,size]

theorem four (pass : Pass p i xs ys ss after v n o a s last)
    (store : Stores x xs ys none stackPair s a.relro protect)
    (copy : Copies x last n i.headers_apart stackPair) (spare : x.image.spare_program_headers.val = 0) :
    (writer x none).phnum.val = 4 ∧
    (writer x none).phnum.val = HeaderRows.count (writer x none) +
      (writer x none).spare_program_headers.val := by
  have num : x.image.phnum.val = 4 := by
    rw [copy.count,pass.count,pass.apart,spare]; rfl
  have three : a.segments.val.length = 3 := by simpa using congrArg List.length pass.shape
  have seg : last.val.length = 3 := by
    simpa only [List.length_map,three] using congrArg List.length (pass.calls.loads pass.input)
  have len : (writer x none).segments.val.length = 3 := by
    simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
      over,Slice.from_val,HeaderHandover.slice_val,copy.segs,List.length_map,seg]
  have h := plain pass store
  have stack := congrArg Prod.fst store.stack
  change x.image.gnu_stack = some 0#u64 at stack
  refine ⟨num,?_⟩
  unfold HeaderRows.count
  rw [len,h.notes,h.tls,h.property,h.frame,h.sframe,h.unbound,h.relro]
  simp [HeaderRows.one,HeaderRows.markers,writer,HeaderHandover.given,HeaderSections.passed,
    HeaderHandover.written,num,spare,copy.phdr,copy.nobtcfi,copy.wx,stack]

theorem extent (pass : Pass p i xs ys ss after v n o a s last)
    (seed : BaldStage.Addresses) (finish : Nat)
    (alone : LayoutStage.Alone (placedAt seed o ys a finish)) :
    ∀ h ∈ (placedAt seed o ys a finish).loads, h.segment.offset + h.segment.filesz ≤ finish := by
  intro h m
  apply alone.extent h m
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp m
  change g ∈ a.segments.val.map (fun t => LoadStage.final (DefaultCalls.mapped t)) at mem
  obtain ⟨t,m',rfl⟩ := List.mem_map.mp mem
  exact Nat.ne_of_gt (pass.placed.each t m').1

theorem permissions (pass : Pass p i xs ys ss after v n o a s last)
    (seed : BaldStage.Addresses) (finish : Nat) :
    (placedAt seed o ys a finish).loads.map (·.flags) = [4,5,6] := by
  have spans := congrArg (List.map (fun z : Nat × Nat × Nat => z.2.2)) pass.shape
  simp only [placedAt,addresses,BaldStage.Addresses.loads,List.map_map]
  rw [List.map_map] at spans
  exact spans

theorem emitted (pass : Pass p i xs ys ss after v n o a s last)
    (kind : p.options.kind = .exec) (perm : p.options.execStack = false)
    (store : Stores x xs ys none stackPair s a.relro protect)
    (copy : Copies x last n i.headers_apart stackPair) (order : x.sections.order.val = after.val)
    (spare : x.image.spare_program_headers.val = 0)
    (fixed : x.image.pie = false) (machine : x.target.output_machine.val = 62)
    (seed : BaldStage.Addresses) (entry : seed.entry = x.image.entry_addr.val) :
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ finish ≤ a.file.val, ∃ rs,
      LayoutStage.Sited (xs.val.map staged) (placedAt seed o ys a finish) ∧
      LayoutStage.Alone (placedAt seed o ys a finish) ∧
      Emitted (writer x none) (placedAt seed o ys a finish) rs := by
  obtain ⟨finish,le,_,_,sites,alone,_⟩ := pass.placed.coverage pass.batch pass.image pass.group seed
  obtain ⟨of_,_,_,rs,run,passed⟩ := pass.headers kind perm store copy order spare seed false
  have wr := passed.written
  obtain ⟨num,planned⟩ := four pass store copy spare
  have h := plain pass store
  have interp : x.synthetic.interp_phdr = none := store.interp
  have static : HeaderRows.Static (writer x none) := by
    refine ⟨wr.usual,⟨fixed,?_⟩,?_,congrArg Prod.snd store.stack⟩
    all_goals simp [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
      fixed,HeaderSections.tables,store.info,interp]
  have d : HeaderStage.Described (writer x none) (placedAt seed o ys a finish) := by
    refine ⟨static,store.gnu,machine,wr.segments,wr.page,wr.block,.inl ⟨h.frame,rfl⟩,
      entry,planned,by rw [num]; decide,?_⟩
    change 64 + 56 * x.image.phnum.val ≤ o.headers.val
    rw [copy.count,spare,pass.reserve]; exact le_rfl
  obtain ⟨found,call,table,len⟩ := HeaderRows.headers static (by rw [num]; decide) planned
  obtain rfl : found = rs := by simpa using call.symm.trans run
  exact ⟨of_,finish,le,_,sites,alone,run,h,wr.outputs,d,table,len,ordered d wr.kinds,num,
    permissions pass seed finish,extent pass seed finish alone⟩

#print axioms plain
#print axioms four
#print axioms extent
#print axioms permissions
#print axioms emitted
end DriverHeaderRows
