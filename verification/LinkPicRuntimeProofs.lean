import LinkPicRuntime
import LinkPicMachineProofs

/-! Readback and runtime contracts for the joint PIC and TLS planner. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf LinkReference.Runtime

/-- A verified startup trace depends on the action manifest and
resident code. There is no dependency on the section directory. -/
theorem Output.verified_machine {b : ByteArray} {out : Output} {fs : Manifest}
    (valid : out.verified b) (spec : out.relative = some fs) :
    ∃ e, Relr.Elf.parse b = .ok e ∧ X86.Correct b e fs out.plan.userEntry := by
  simp only [Output.verified,spec,Option.all_some,Bool.and_eq_true] at valid
  cases parsed : Relr.Elf.parse b with
  | error => simp [verifyRelative,parsed] at valid
  | ok e => exact ⟨e,rfl,X86.correct valid.1 parsed valid.2⟩

namespace Combined

theorem link_correct {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) : check opts r b = true := by
  obtain ⟨x,ready,rest⟩ := bind_read ok
  split at rest
  · rename_i out encoded
    obtain ⟨_,valid,same⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at same
    subst out
    simp only [check,ready,Bool.and_eq_true]
    exact ⟨(check_iff ..).mpr (write_correct encoded),checked valid⟩
  · contradiction

theorem equivalent : LinkDelta.Equivalent repair fresh := by
  intro s e
  unfold repair fresh link
  cases prepare e.1 e.2 with
  | error => rfl
  | ok x => exact LinkDelta.finish_exact s _ _ _ _ x.image.plan.write (Pic.Repair.pending_exact ..)

def Views (s : Stage) (b : ByteArray) :=
  let os := Scripted.outputs s.job s.plan
  (∀ h ∈ (Scripted.header os).toList, Scripted.tlsProgram h ∈ loads b) ∧
  (∀ t ∈ (ScriptFrames.index os).toList, ScriptFrames.program t ∈ loads b)

/-- Both the TLS template used to compute TPOFF and the unwind index
are present at their planned addresses in the emitted program table. -/
theorem runtime_headers {opts : Options} {s : Stage} {x : Extra} {dir : Directory} {b : ByteArray}
    (made : directory opts s x = .ok dir) (file : dir.RuntimeHeader b) :
    Views s b ∧ s.noteOffset x = 64+56*(loads b).length ∧
      (opts.pie → Aligned s.job (Scripted.layout s.job s.plan) (loads b) ∧ DynamicMapped (loads b)) := by
  obtain ⟨_,bounds,more⟩ := bind_read made
  obtain ⟨_,aligned,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst dir
  let t := s.tables opts x
  have read : loads b = s.programs opts x :=
    read_resident_programs_as (kind := if opts.pie then 3 else 2) (machine := 62) (flags := 0)
      (osabi := t.osabi) (entryPoint := x.start) (off := t.shoff) (count := t.count)
      fun c m => file c (List.mem_append_left _ m)
  have ok := checked bounds
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  unfold Views
  rw [read]
  refine ⟨⟨?_,?_⟩,ok.1.1.1.2,?_⟩
  · intro h mem
    simp only [Stage.programs,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem mem)))))
  · intro t mem
    simp only [Stage.programs,List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map_of_mem mem))))
  · intro pie
    simpa [pie] using checked aligned

theorem header_views {opts : Options} {s : Stage} {x : Extra} {dir : Directory} {b : ByteArray}
    (made : directory opts s x = .ok dir) (file : dir.Present b) :
    Views s b ∧ s.noteOffset x = 64+56*(loads b).length ∧
      (opts.pie → Aligned s.job (Scripted.layout s.job s.plan) (loads b) ∧ DynamicMapped (loads b)) :=
  runtime_headers made file.runtimeHeader

theorem fields_included {opts : Options} {src : ScriptFrames.Input} {x : Image}
    (ok : build opts src = .ok x) :
    ∃ s data extra, place opts src.job = .ok s ∧
      let l := Scripted.layout s.job s.plan
      let os := Scripted.outputs s.job s.plan
      Scripted.Valid s.job s.plan ∧ ScriptFrames.render os l src.records = .ok data ∧
      fields (lower src.job os data) l (atId l (freshId src.job)) opts.relax ⊆ x.image.plan.fields ∧
      relocate opts (lower src.job os data) l (freshId src.job) s.sizes os = .ok extra ∧
      directory opts s extra = .ok x.image.plan.dir ∧
      (opts.pie → PieScript.Replayed src.job.options.script s.job l (Scripted.size s.job s.plan + 56)) ∧
      x.image.relative = extra.relative ∧ x.image.plan.userEntry = target l src.job.start ∧
      x.ranges = data.ranges := by
  obtain ⟨s,placed,more⟩ := bind_read ok
  obtain ⟨_,valid,more⟩ := bind_read more
  obtain ⟨data,rendered,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,replayed,more⟩ := bind_read more
  obtain ⟨extra,moved,more⟩ := bind_read more
  obtain ⟨_,written,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst x
  refine ⟨s,data,extra,placed,of_decide_eq_true (checked valid),rendered,
    fun _ m => List.mem_append_left _ m,moved,written,?_,rfl,rfl,rfl⟩
  intro pie
  simpa [pie] using checked replayed

/-- A TPOFF row uses the same integer width as a GOT offset. It has
no GOT relocation at its own site, even in a block containing both. -/
private theorem ordinary_field {j : Job} {p : Part} {a : Site} {l : Layout}
    {g : Base} {relax : Bool} (live : p ∈ j.parts) (site : a ∈ p.block.sites)
    (plain : p.got.lookup a.offset = none) (kind : (a.kind == .literal) = false) :
    LinkPlan.place l (lookup j.source.input) a ∈ fields j l g relax := by
  have skip : keeps (uses j relax p) a = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    obtain ⟨u,_,got⟩ := List.mem_filterMap.mp ((keeps_iff ..).mp kept)
    cases row : p.got.lookup u.offset with
    | none => simp [row] at got
    | some code =>
      cases base : slotless code with
      | true => simp [row,base,guard,failure] at got
      | false =>
        simp [row,base,guard] at got
        have same : u = a := got.1
        rw [same,plain] at row
        contradiction
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨p,live,List.mem_map.mpr ⟨a,site,?_⟩⟩
  simp [lowerSite,skip,kind,plain,viaBase,gotBaseRef,fromGot]

/-- Supply the field membership for local_exec from a live input
relocation and the inclusion obtained by fields_included. -/
theorem tpoff_field {x : Image} {j : Job} {p : Part} {a : Site}
    {os : List Packing.OutputSection} {data : ScriptFrames.Data}
    {l : Layout} {g : Base} {relax : Bool}
    (body : fields (lower j os data) l g relax ⊆ x.image.plan.fields)
    (live : p ∈ j.parts) (ordinary : p.block.unwind = false)
    (site : a ∈ p.block.sites) (plain : p.got.lookup a.offset = none)
    (kind : a.kind = .signed32 ∨ a.kind = .abs64) :
    let tp := ((Scripted.header os).map Relr.Dynamic.TlsLayout.Mir.threadPointer).getD 0
    LinkPlan.place l (lookup j.source.input) (Tls.lower (lookup j.source.input) tp a)
      ∈ x.image.plan.fields := by
  intro tp
  let start := ((Scripted.header os).map Relr.Dynamic.TlsLayout.Mir.Header.vaddr).getD 0
  let f := lookup j.source.input
  let q := {p with block := {p.block with sites := p.block.sites.map (lowerTls f tp start p)}}
  have mem : q ∈ (lower j os data).parts := by
    unfold lower
    refine List.mem_map.mpr ⟨p,live,?_⟩
    simp [q,f,tp,start,ordinary]
  have here : Tls.lower f tp a ∈ q.block.sites := by
    refine List.mem_map.mpr ⟨a,site,?_⟩
    simp only [lowerTls,plain,tlsBase]
  apply body
  apply ordinary_field mem here
  · unfold Tls.lower
    split <;> exact plain
  · unfold Tls.lower
    rcases kind with k | k <;> split <;> simp only [k] <;> rfl

/-- TPOFF addresses the same byte of either thread's TLS copy. This
also covers nonzero addends and a thread pointer below the template.
The caller can use a different TP on each invocation. -/
theorem local_exec {x : Image} {b : ByteArray} (valid : x.image.plan.ValidFile b)
    {j : Job} {l : Layout} {a : Site} {d : Defn} {tp : Nat}
    (winner : a.key.bind (lookup j.source.input) = some d) (tls : d.kind = 6)
    (address : a.kind.isSize = false)
    (live : LinkPlan.place l (lookup j.source.input) (Tls.lower (lookup j.source.input) tp a)
      ∈ x.image.plan.fields) (actual : Nat) :
    let f := LinkPlan.place l (lookup j.source.input) (Tls.lower (lookup j.source.input) tp a)
    (LinkLayout.loaded (x.image.plan.image b) f + actual) % modulus =
      ((target l d : Int) + a.addend + actual - tp) % modulus := by
  intro f
  rw [LinkLayout.loaded_ok valid.2 live]
  simp [Tls.lower,winner,tls,address,LinkPlan.place,targetFor,signed64,modulus]
  split <;> omega

/-- An initial-exec slot holds the same offset that a relaxed access
encodes. Adding either thread's pointer gives that thread's copy. -/
theorem tls_slot {j : Job} {l : Layout} {k : Key} {d : Defn} {tp : Nat}
    (winner : k.bind (lookup j.source.input) = some d) (tls : d.kind = 6)
    (placed : j.threadPointer = some tp) (actual : Nat) :
    ((slotValue j l k : Int) + actual) % modulus = ((target l d : Int) + actual - tp) % modulus := by
  simp only [slotValue,winner,placed,tls,beq_self_eq_true,ite_true]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  unfold modulus
  omega

/-- The bootstrap never adjusts a thread-pointer offset. -/
theorem tls_fixed {j : Job} {k : Key} {d : Defn}
    (winner : k.bind (lookup j.source.input) = some d) (tls : d.kind = 6)
    (regular : d.sectionId ≠ 0) : moving j k = false := by
  simp [moving,relaxable,winner,tls,regular]

variable {opts : Options} {r : Request} {b : ByteArray} {x : Image}

/-- Program-header decoding and the bootstrap store theorem apply
even when the relocated word belongs to the initial TLS template. -/
theorem bootstrap (ready : prepare opts r = .ok x) (made : link opts r = .ok b)
    {fs : Manifest} (spec : x.image.relative = some fs) :
    ∃ e, Relr.Elf.parse b = .ok e ∧ ∀ bias initial, Bootstrap.Outcome b e fs bias initial := by
  have valid := link_correct made
  simp only [check,ready,Image.verified,Output.verified,spec,Option.all_some,Bool.and_eq_true] at valid
  have verified := valid.2.1.1
  cases parsed : Relr.Elf.parse b with
  | error => simp [verifyRelative,parsed] at verified
  | ok e => exact ⟨e,rfl,Bootstrap.result verified parsed⟩

theorem machine (ready : prepare opts r = .ok x) (made : link opts r = .ok b)
    {fs : Manifest} (spec : x.image.relative = some fs) :
    ∃ e, Relr.Elf.parse b = .ok e ∧ X86.Correct b e fs x.image.plan.userEntry := by
  have valid := link_correct made
  simp only [check,ready,Image.verified,Bool.and_eq_true] at valid
  exact Output.verified_machine valid.2.1 spec

theorem selected {opts : Options} {r : Request} {out : Image}
    (ready : prepare opts r = .ok out) :
    ∃ src relax, input r = .ok src ∧ (relax = opts.relax ∨ relax = false) ∧
      build {opts with relax} src = .ok out := by
  obtain ⟨src,inputs,more⟩ := bind_read ready
  obtain ⟨first,built,choice⟩ := bind_read more
  dsimp only at choice
  split at choice
  · exact ⟨src,false,inputs,.inr rfl,choice⟩
  · simp only [pure,Except.pure,Except.ok.injEq] at choice
    subst first
    exact ⟨src,opts.relax,inputs,.inl rfl,built⟩

/-- The placement, startup and dynamic mapping can be recovered
from the resident image. Tie the caller's PC ranges to the actual
compacted frames produced by this particular placement. -/
def Placed (opts : Options) (r : Request) (b : ByteArray) (ranges : List Unwind.Span) :=
  ∃ src relax s data fs e, input r = .ok src ∧ (relax = opts.relax ∨ relax = false) ∧
    place {opts with relax} src.job = .ok s ∧
    let l := Scripted.layout s.job s.plan
    let os := Scripted.outputs s.job s.plan
    Scripted.Valid s.job s.plan ∧ ScriptFrames.render os l src.records = .ok data ∧
    Views s b ∧ Aligned s.job l (loads b) ∧
    PieScript.Replayed src.job.options.script s.job l (64+56*(loads b).length) ∧
    manifest (lower src.job os data) l (atId l (freshId src.job)) relax opts.pack = .ok fs ∧
    Relr.Elf.parse b = .ok e ∧ X86.Correct b e fs (target l src.job.start) ∧
    DynamicMapped (loads b) ∧ ranges = data.ranges

theorem verified_placement (pie : opts.pie) (ready : prepare opts r = .ok x)
    (file : x.image.plan.dir.RuntimeHeader b) (verified : x.image.verified b) :
    Placed opts r b x.ranges := by
  obtain ⟨src,relax,inputs,mode,actual⟩ := selected ready
  obtain ⟨s,data,extra,placed,valid,rendered,_,moved,dir,replay,relative,entry,ranges⟩ := fields_included actual
  obtain ⟨views,off,align⟩ := runtime_headers dir file
  simp only [relocate,pie,ite_true] at moved
  obtain ⟨fs,spec,more⟩ := bind_read moved
  obtain ⟨_,_,done⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst extra
  obtain ⟨e,parsed,trace⟩ := Output.verified_machine verified (fs := fs) relative
  rw [entry] at trace
  refine ⟨src,relax,s,data,fs,e,inputs,mode,placed,valid,rendered,views,
    (align pie).1,?_,spec,parsed,trace,(align pie).2,ranges⟩
  rw [← off]
  exact replay pie

/-- Recover the actual post-GC frame reservation and the selected
user entry from a successful combined link. The manifest here is
computed after TPOFF lowering, including on a range retry. -/
theorem linked (pie : opts.pie) (made : link opts r = .ok b) :
    ∃ src relax s data fs e, input r = .ok src ∧ (relax = opts.relax ∨ relax = false) ∧
      place {opts with relax} src.job = .ok s ∧
      let l := Scripted.layout s.job s.plan
      let os := Scripted.outputs s.job s.plan
      Scripted.Valid s.job s.plan ∧ ScriptFrames.render os l src.records = .ok data ∧
      Views s b ∧ Aligned s.job l (loads b) ∧
      PieScript.Replayed src.job.options.script s.job l (64+56*(loads b).length) ∧
      manifest (lower src.job os data) l (atId l (freshId src.job)) relax opts.pack = .ok fs ∧
      Relr.Elf.parse b = .ok e ∧ X86.Correct b e fs (target l src.job.start) ∧
      DynamicMapped (loads b) := by
  obtain ⟨out,ready,_⟩ := bind_read made
  have cert := link_correct made
  simp only [check,ready,Image.verified,Bool.and_eq_true] at cert
  have file := ((check_iff ..).mp cert.1).1.runtimeHeader
  obtain ⟨src,relax,s,data,fs,e,inputs,mode,placed,valid,rendered,views,alignment,
    replay,spec,parsed,trace,dynamic,_⟩ := verified_placement pie ready file cert.2.1
  exact ⟨src,relax,s,data,fs,e,inputs,mode,placed,valid,rendered,views,alignment,
    replay,spec,parsed,trace,dynamic⟩

open LinkObjects.Unwind in
theorem lookup_frames (ready : prepare opts r = .ok x) (made : link opts r = .ok b)
    (present : x.ranges ≠ []) :
    ∃ t, output b true x.image.relative.isSome = .ok t ∧ Consistent x.ranges t ∧
      ∀ pc s, (∃ row, search t.index pc = some row ∧ row.span = s) ↔
        s ∈ x.ranges ∧ Contains s pc := by
  have valid := link_correct made
  simp only [check,ready,Image.verified,Bool.and_eq_true] at valid
  have frames := valid.2.2
  cases read : output b true x.image.relative.isSome with
  | error e => simp [Frames.check,read,present] at frames
  | ok t =>
    have cert : Consistent x.ranges t := by simpa [Frames.check,read,present] using frames
    exact ⟨t,rfl,cert,cert.coverage⟩

end Combined
end LinkReference.Pic
