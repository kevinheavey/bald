import DriverPcHosts
import DriverPcRetentionPolicy
import DriverPcRetentionLayout

/-! Retention at the serial PC32 address pass. The successful and
counterfactual calls share the output vector, placed sizes, order and
lazy feed query. Only the counterfactual supplies a mark at ID 2. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open Relr.Dynamic Relr.Dynamic.Place
open SystemLink.Stages (Setting)
namespace DriverPcRetention
open DriverPcHosts DriverPcWritable LoadStage DriverAddressPass DriverAddressPass.Route
open LayoutFinished LayoutOrdinary LayoutStage

/-- At the untranslated PreparedLayout field copies, require the
post-drop order, but keep the original sections, including .bss. -/
def Written {σ : Type} [bald_output_header_layout.Foreign σ] (x : HeaderHandover.Layout (σ := σ))
    (seed : BaldStage.Addresses) (xs ys : Slice Step.Section) (ids : Slice LoadBody.Id)
    (o : bald_layout_default_addresses.Options) (a : bald_layout_default_addresses.Addresses)
    (scan : Scans) (still : Bool) : Prop :=
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ finish ≤ a.file.val, ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      Passed (Setting.of PC.program still) o a.relro xs ys ids (writer x none) (placedAt seed o ys a finish)
        rows.val (DriverAddressPass.image (placedAt seed o ys a finish) scan rows.val) []

def Headers (seed : BaldStage.Addresses) (xs ys : Slice Step.Section) (ids after : Slice LoadBody.Id)
    (n : Std.Usize) (o : bald_layout_default_addresses.Options) (a : bald_layout_default_addresses.Addresses)
    (scan : Scans) (last : Slice FinishPages.Segment) : Prop :=
  ∀ {σ : Type} [bald_output_header_layout.Foreign σ] (x : HeaderHandover.Layout (σ := σ))
    (protect still : Bool), Stores x xs ys none stackPair scan a.relro protect →
    DriverRoutePages.Copies x last n (site ids).headers_apart stackPair →
    x.sections.order.val = after.val → x.image.spare_program_headers.val = 0 →
    Written x seed xs ys ids o a scan still

/-- Construct one concrete set of field copies as well. -/
def Realized (seed : BaldStage.Addresses) (xs ys : Slice Step.Section) (ids after : Slice LoadBody.Id)
    (n : Std.Usize) (o : bald_layout_default_addresses.Options) (a : bald_layout_default_addresses.Addresses)
    (scan : Scans) (last : Slice FinishPages.Segment) : Prop :=
  ∃ σ : Type, ∃ _inst : bald_output_header_layout.Foreign σ, ∃ x : HeaderHandover.Layout (σ := σ),
    Stores x xs ys none stackPair scan a.relro true ∧ DriverRoutePages.Copies x last n true stackPair ∧
    x.sections.order.val = after.val ∧ x.image.spare_program_headers.val = 0 ∧
    ∀ still, Written x seed xs ys ids o a scan still

def marked := Mir.callback false false [false,false,true]

/-- The lookup at the third slot succeeds. The sizes, including that
zero, are the ones tested by the caller's early return. -/
def Trace (seed : BaldStage.Addresses) (out : bald_layout_bin_serial.bald_layout_script_types.OutSecs)
    (dynamic frame : Option LoadBody.Id) (feed : Feed) : Prop :=
  ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a,
    bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given (vector out))
      (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
    (site ids.slice).script.isSome = PC.program.options.script.isSome ∧
    (site ids.slice).control.ld_lld = PC.program.options.lazy ∧
    ids.val[2]? = some 2#u32 ∧
    (∃ s, ys.val[LoadBody.number 2#u32]? = some s ∧ s.size = 0#u64 ∧
      OutputNames.bytes s.name = LinkReserved.ascii ".bss") ∧
    (let sz := ids.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size))
     sz = [some 9#u64,some 2#u64,some 0#u64] ∧ Mir.enters (sz.filterMap id |>.map (·.val)) = true) ∧
    (closure ys (caller dynamic frame)).call feed 2#u32 = ok false ∧
    (closure ys marked).call feed 2#u32 = ok true ∧
    (∃ other, bald_layout_segment_numbers.drop_empty (closure ys marked)
        (over numberedSection ys) ids feed = ok other ∧ other.val = ids.val ∧ other.val.length = 3 ∧
        2#u32 ∈ other.val) ∧
    n.val = 2 ∧
    ∃ after scan last, bald_layout_segment_numbers.drop_empty (closure ys (caller dynamic frame))
        (over numberedSection ys) ids feed = ok after ∧ after.val = ids.val.take 2 ∧ after.val.length = 2 ∧
      2#u32 ∉ after.val ∧
      Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a scan last ∧
      Headers seed xs ys ids.slice after.slice n o a scan last ∧
      Realized seed xs ys ids.slice after.slice n o a scan last

theorem trace {out rows dynamic frame} (run : Run PC.program out rows)
    (shape : Shape (vector out) dynamic frame) (seed : BaldStage.Addresses) (feed : Feed) :
    Trace seed out dynamic frame feed := by
  obtain ⟨ids,xs,ys,v,n,o,a,sorted,sz,dropAll,⟨_,_,_,_,_,_,placed⟩,count,_⟩ := run.pc_coverage seed
  have length : ids.val.length = 3 := by simpa using congrArg List.length sz
  have get := List.getElem?_eq_getElem (show 2 < ids.val.length by omega)
  have third : ids.val[2]? = some 2#u32 :=
    get.trans (congrArg some (DriverPcRetentionFed.third run sorted placed _ get))
  obtain ⟨s,here,zero,title⟩ := DriverPcRetentionHost.bss placed 2#u32
    (by simpa only [site,HeaderHandover.slice_val] using third)
  have tested := call (id := 2#u32) here title (caller dynamic frame) feed (decision run shape _ _).2
  have changed := call (id := 2#u32) here title marked feed (b := true) (by rfl)
  obtain ⟨other,_,_,keep,full,_⟩ := dropAll (closure ys marked) feed true (by
    intro i e
    have eq := Option.some.inj (e.symm.trans third)
    subst i
    exact changed)
  obtain ⟨after,scan,last,drop,short,pass⟩ := dropAll (closure ys (caller dynamic frame)) feed false (by
    intro i e
    have eq := Option.some.inj (e.symm.trans third)
    subst i
    exact tested)
  change other.val = ids.val at full
  change after.val = ids.val.take 2 at short
  have gone : 2#u32 ∉ after.val := by
    have once : ids.val.Nodup := by simpa only [site,HeaderHandover.slice_val] using pass.input.once
    rw [short]
    intro mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.length_take] at lt
    rw [List.getElem?_take_of_lt (show j < 2 by omega)] at hit
    have := once.eq_of_getElem?_eq (show 2 < ids.val.length by omega) (third.trans hit.symm)
    omega
  have headers : Headers seed xs ys ids.slice after.slice n o a scan last := by
    intro σ inst x protect still store copy order spare
    exact pass.headers request.2.2.2.2.2.2.1 request.2.2.2.2.2.2.2 store copy order spare seed still
  refine ⟨ids,xs,ys,v,n,o,a,sorted,?_,flags.2.2.2.1.symm,third,⟨s,here,zero,title⟩,⟨sz,?_⟩,
    tested,changed,⟨other,keep,full,by rw [full,length],by rw [full]; exact List.mem_of_getElem? third⟩,count,after,scan,last,drop,short,
    by rw [short,List.length_take,length]; rfl,gone,pass,headers,?_⟩
  · rw [flags.2.2.1]; rfl
  · rw [sz]; rfl
  · obtain ⟨σ,inst,x,store,copy,order,spare⟩ := DriverPcRetentionLayout.witness pass
    exact ⟨σ,inst,x,store,copy,order,spare,fun still =>
      @headers σ inst x true still store copy order spare⟩

/-- No bitmap value, keep result or successful drop premise. The plain
shape is inhabited, and any compatible indices give the same outcome. -/
theorem pc (seed : BaldStage.Addresses) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    ∃ out rows, Run PC.program out rows ∧ DriverPcRetentionFed.Fed rows ∧
      Shape (vector out) none none ∧
      ∀ dynamic frame, Shape (vector out) dynamic frame →
        Mir.named j1.finish.emitRelocs dynamic.isSome frame.isSome = some [] ∧
        (Mir.named j1.finish.emitRelocs dynamic.isSome frame.isSome).map
          (fun bits => (bits[2]?).getD false) = some false ∧
        ∀ feed, Trace seed out dynamic frame feed := by
  obtain ⟨out,rows,run,_⟩ := serial
  exact ⟨request.1,request.2.1,request.2.2.1,out,rows,run,DriverPcRetentionFed.feeds run,
    plain _,fun _ _ shape => ⟨(unnamed run shape).2,
      by rw [(unnamed run shape).2]; rfl,trace run shape seed⟩⟩

#print axioms trace
#print axioms pc
end DriverPcRetention
