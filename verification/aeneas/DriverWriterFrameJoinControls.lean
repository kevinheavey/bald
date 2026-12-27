import DriverWriterFrameJoin
import DriverProductionFramesControls
import FrameSectionsCases
import FrameRoomCases

/-! Start the PC test with a present frame in the surrounding record
and with both IDs set in the separate EhLayout. The reached calls must
overwrite those fields. The inactive parsed fields in the foreign calls
are arbitrary, as they are in the proof. -/
open Aeneas Aeneas.Std Result HeaderHandover
namespace LinkReference.Equivalence.DriverWriterFrameJoin.Controls
open DriverWriterAbsent DriverProductionObserve.WriterShortcut
open FrameSectionsCases (slice)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def input (data : Slice Std.U8) : Input Unit :=
  { (by blank : Input Unit) with data, e_machine := 62#u16 }

def env : Environment FrameWitness.Modeled Unit :=
  ⟨default,(),slice [{FrameWitness.object with data := Sample.aBytes},
    {FrameWitness.object with data := Sample.bBytes}],FrameWitness.names,(),false,
    slice [input Sample.aBytes,input Sample.bBytes],FrameSectionsCases.layout⟩

def callback (result : Except Nat Unit) (post : ByteArray) : CallsAt bald_par.Par ByteArray Nat Nat :=
  ⟨id,fun _ _ => (result,post),fun _ => 17⟩

def before := slice [9#u8,8#u8,7#u8]

/-- The frame scan, attachment and writer guard all refer to these same
two inputs and three outputs. Include both collector choices, both
scheduling choices, and a post-write error with a distinct default. -/
theorem pc (collect wide : Bool) :
    ∃ out ps,
      letI := Sample.readers (Sample.stage out ps)
      let p := Sample.program Sample.settings
      let x := Sample.template Sample.seed out ps (some 2#u32)
      classified out ps ∧ out.secs.val.length = 3 ∧
      bald_eh_frame.input_sections (σ := FrameWitness.Modeled) env.par (table ps) = ok (.new _) ∧
      ∃ eh ids y, collected env ps eh ∧
        attach p out (prepareFrame collect wide eh) = ok (ids,out,prepareFrame collect wide eh) ∧
        deliver x ps [[0,1,2,3,4,5,6,7],[0,1,2,3,4,5]] ids = some (put x ids) ∧
        Reached p (Sample.job (Sample.secFlags out)) Sample.flags Sample.files IfuncSlots.Example.led
          out Sample.options (put x ids) y ∧
        write env (image before) (idsOf y) = ok (.Ok (),image before) ∧
        Absent (fields y) ∧
        ∀ serial post,
          (∀ result, execute (fields y) serial (callback result post) env.par (BaldStage.bytesOf before) =
            some (shortcut,.returned ((result,.ok 17),post))) ∧
          let v := invoke p (Sample.stage out ps) y serial env.par (fun _ _ _ => callback (.error 41) post)
          (v.pair (BaldStage.bytesOf before)).map status = some (.error 41) ∧
          v.skipped (BaldStage.bytesOf before) = some [] := by
  obtain ⟨out,ps,run⟩ := DriverNoInterpreter.Pair.serial
  let _ := Sample.readers (Sample.stage out ps)
  have site := Sample.site Sample.settings Sample.seed (some 2#u32) run
  obtain ⟨_,scan,eh,ran,_,next⟩ := original site (fun _ _ _ => rfl) IfuncSlots.Example.led Sample.options env
    ⟨rfl,rfl⟩ DriverProductionFramesControls.links before
  obtain ⟨ids,y,call,sent,go,_,_,_,_,noOp,_,absent,direct⟩ := next collect wide
  refine ⟨out,ps,run,(Sample.indices run).1,scan,eh,ids,y,ran,call,sent _,go,noOp,absent,?_⟩
  intro serial post
  refine ⟨fun result => ?_,?_⟩
  · exact DriverProductionObserve.WriterShortcut.write_sections _ _ _ _ _ absent.info absent.ifunc
      absent.interp absent.eh
  · have h := direct serial (fun _ _ _ => callback (.error 41) post)
    exact ⟨(h.2.2.2 41 rfl).1,h.2.1⟩

/-- Exercise a real CIE and FDE. This scan cannot take the early
continue for candidate section 2. -/
theorem hit (par : bald_par.Par) :
    SystemLink.Frames.records FrameWitness.reads = .ok FrameWitness.found ∧
    bald_eh_frame.input_sections (σ := FrameWitness.Modeled) par FrameWitness.placements ≠ ok (.new _) ∧
    Flow.referenced bald_eh_frame.bald_layout_placement.EH_FRAME_SEC [[2]]
      (FrameWitness.placements.val.map fun vs => vs.val.map (·.out_sec)) = none := by
  obtain ⟨v,run,one⟩ := FrameWitness.inputs par
  refine ⟨FrameWitness.records,?_,?_⟩
  · rw [run]
    intro eq
    rw [ParseRun.same eq] at one
    contradiction
  · rw [Flow.referenced,Flow.checked.1,Flow.checked.2.1]
    kernel_rfl

/-- A nonzero attachment allocates a real section, using the section
allocator of FrameRoomCases. Its ID survives even with no observation
of referenced. It forces the join independently of the other guards. -/
def realSize : W.Frames :=
  {FrameRoomCases.frames .All false with
    size := UScalar.ofNatCore FrameWitness.data.val.length (by decide +kernel),
    fde_count := 1#usize}

private theorem allocates : @bald_layout_unwind.attach_eh_frame _ FrameRoomCases.instForeignUnit_frameRoomCases
      FrameRoomCases.instCallsUnit_frameRoomCases [8,1,1] realSize false false () none =
      ok ((some 0#u32,none),[8,1,1,48],realSize) := by
  have s : realSize.size = 48#u64 := by kernel_rfl
  simp [bald_layout_unwind.attach_eh_frame,bald_layout_unwind.settle,s,
    show realSize.input_type = 1#u32 from rfl,show realSize.input_align_power = 3#u8 from rfl,
    show realSize.generated = none from rfl]
  have sh : 1#u64 <<< 3#u8 = ok 8#u64 := by rfl
  have wrap : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 3#u8) = 8#u64 := by kernel_rfl
  simp only [*,bind_ok,lift,core.option.Option.map_or]
  have step : @bald_layout_unwind.bald_layout_script_types.own_sections.frames _ FrameRoomCases.instForeignUnit_frameRoomCases
      FrameRoomCases.instCallsUnit_frameRoomCases [8,1,1] 1#u32 48#u64
        (core.cmp.impls.OrdU64.max 8#u64 1#u64) = ok ((0#u32,true),[8,1,1,48]) := by
    kernel_rfl
  rw [step]; simp [bind_ok]

theorem nonzero (serial : Bool) (post : ByteArray) :
    let eh := realSize
    let ids := (some 0#u32,none)
    let y := put Sample.seed ids
    @bald_layout_unwind.attach_eh_frame _ FrameRoomCases.instForeignUnit_frameRoomCases
      FrameRoomCases.instCallsUnit_frameRoomCases [8,1,1] eh false false () none =
      ok (ids,[8,1,1,48],eh) ∧
    through ids none = some ids ∧ ¬ Absent (fields y) ∧
    (execute (fields y) serial (callback (.ok ()) post) env.par (BaldStage.bytesOf before)).map Prod.snd =
      some (if serial then .serialWith else .parJoin) := by
  intro eh ids y
  exact ⟨allocates,presentPath _ _ _,frameJoin y 0#u32 rfl serial env.par
    (callback (.ok ()) post) (BaldStage.bytesOf before)⟩

#print axioms pc
#print axioms hit
#print axioms nonzero
end LinkReference.Equivalence.DriverWriterFrameJoin.Controls
