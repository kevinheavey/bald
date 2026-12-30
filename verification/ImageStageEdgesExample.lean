import ImageStageEdges
import ImageStageMapped

/-! Two files for which all assumptions of `edges` hold at once, both with code, data and `.bss`: a static program with a table of resolvers, whose code
uses every name of the linker there, and a library with a dynamic section and slots. -/
namespace SystemLink.Stages.EdgesExample
open Std SystemLink SystemLink.Meaning SystemLink.Stages

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1000
set_option cbv.maxSteps 12000000

def text : Contribution :=
  {index := 1,name := ".text",kind := 1,flags := 6,align := 1,size := 2,stride := 0,link := 0,data := ⟨#[0xeb,0xfe]⟩,relocs := #[]}
def data : Contribution := {text with index := 2,name := ".data",flags := 3,align := 8,size := 8,data := ⟨#[7,0,0,0,0,0,0,0]⟩}
def bss : Contribution := {data with index := 3,name := ".bss",kind := 8,data := .empty}

def object : ObjectFile :=
  {(default : ObjectFile) with
    path := "names.o",machine := .x86,sections := #[default,text,data,bss]
    symbols := #[default,{name := "_start",binding := 1,kind := 2,visibility := 0,location := .inside 1,value := 0,size := 2}]}

def program (options : Options) : Selection :=
  {options,atoms := #[⟨0,text⟩,⟨0,data⟩,⟨0,bss⟩],named := {0}
   link := {bases := #[2],source := {
     files := #[object],dropped := #[{}],names := #[#[none,some 0]]
     globals := #[{name := "_start",owner := .regular 0 1,regular := true,strong := true}],index := {("_start",0)}}}}

def kept : Section → Bool := fun _ => true

def places (p : Selection) (l : LayoutResult) (startup : Option (Nat × Nat)) : Places :=
  {base := bases p (l.rows p kept ++ []),edge := .ofList l.names,startup}

/-- What `Edged` asks of rooms and sections, as a computation. -/
def sorted (c : Case) (l : LayoutResult) : Bool :=
  (l.pairs c.program kept).all (fun z => (l.rooms[z.2.room]?).all fun r => [".bss",".ldata"].all fun n => (r.name == n) == (outputName z.2.name == n)) &&
  (List.range c.program.atoms.size).all fun i => (!lasting (c.data i) || outputName (c.data i).name != ".bss" && outputName (c.data i).name != ".ldata") &&
    (!(c.data i).code || !((c.data i).zero && (c.data i).tls))

theorem sorted_called {c : Case} {l : LayoutResult} (h : sorted c l = true) : ∀ z ∈ l.pairs c.program kept, ∀ r, l.rooms[z.2.room]? = some r →
    ∀ n ∈ [".bss",".ldata"], (r.name = n ↔ outputName z.2.name = n) := by
  intro z mz r is n mn
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 z mz
  rw [is,Option.all_some] at this
  have := beq_iff_eq.mp (List.all_eq_true.mp this n mn)
  rw [← beq_iff_eq,this,beq_iff_eq]

theorem sorted_inputs {c : Case} {l : LayoutResult} (h : sorted c l = true) : ∀ i < c.program.atoms.size,
    (lasting (c.data i) = true → outputName (c.data i).name ≠ ".bss" ∧ outputName (c.data i).name ≠ ".ldata") ∧
    ((c.data i).code = true → ((c.data i).zero && (c.data i).tls) = false) := by
  intro i lt
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr lt)
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at this
  exact ⟨fun yes => this.1.resolve_left (by simp [yes]),fun yes => this.2.resolve_left (by simp [yes])⟩

/-- What the headers and tags of a file have to say. -/
def heads (b : ByteArray) (startup : Option (Nat × Nat)) : Option (List Header × List Relr.Mapping.Segment × List (Nat × Nat) × Option (List Nat) × Nat) :=
  (View.read b .x86 startup).toOption.map fun v => (v.access,v.segments,v.tags,v.interp,v.entries.length)

theorem opens {b : ByteArray} {startup : Option (Nat × Nat)} {want} (h : heads b startup = some want) :
    ∃ f, File.open b startup = .ok f ∧ f.bytes = b ∧ (f.view.access,f.view.segments,f.view.tags,f.view.interp,f.view.entries.length) = want := by
  unfold heads at h
  unfold File.open
  split
  · next v e => rw [e] at h; exact ⟨_,rfl,rfl,Option.some.inj h⟩
  · next e => rw [e] at h; cases h

/-! ## A static program -/

private def static : Selection := program {fixed := true}

private def extras : List Extra := [⟨.startupRelocations,24,8⟩,⟨.frameIndex,4,4⟩,⟨.resolverWords,8,8⟩]

private def names : List (String × Nat) := [("_etext",0x4000ea),("etext",0x4000ea),("__etext",0x4000ea),("_edata",0x401120),("edata",0x401120),("__bss_start",0x401120),
  ("_end",0x401128),("end",0x401128),("_DYNAMIC",0),("__ehdr_start",0x400000),("__executable_start",0x400000),("__GNU_EH_FRAME_HDR",0x400108),
  ("__rela_iplt_start",0x4000f0),("__rela_iplt_end",0x400108)]

private def input : LayoutInput := .of static kept false extras (names.map (·.1))

private def result : LayoutResult :=
  {rooms := #[{name := ".text",size := 2,align := 1,code := true},{name := ".rela.dyn",size := 24,align := 8},{name := ".eh_frame_hdr",size := 4,align := 4},
     {name := ".got",size := 8,align := 8,change := .free},{name := ".data",size := 8,align := 8,change := .always},
     {name := ".bss",size := 8,align := 8,zero := true,change := .always}]
   pieces := [⟨.of static 0,0,0⟩,⟨.of static 1,4,0⟩,⟨.of static 2,5,0⟩],seats := [(1,0),(2,0),(3,0)],names
   image := {
     places := #[⟨0x4000e8,232,2⟩,⟨0x4000f0,240,24⟩,⟨0x400108,264,4⟩,⟨0x401110,272,8⟩,⟨0x401118,280,8⟩,⟨0x401120,288,8⟩]
     headers := [(⟨1,0,0x400000,268,268⟩,5,4096),(⟨1,272,0x401110,16,24⟩,6,4096),(⟨0x6474e550,264,0x400108,4,4⟩,4,4)]
     finish := 288,pointer := 0}}

private def bytes : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,232,0,64,0,0,0,0,0,64,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,64,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
  0,0,64,0,0,0,0,0,0,0,64,0,0,0,0,0,12,1,0,0,0,0,0,0,12,1,0,0,0,0,0,0,0,16,0,0,0,0,0,0,
  1,0,0,0,6,0,0,0,16,1,0,0,0,0,0,0,16,17,64,0,0,0,0,0,16,17,64,0,0,0,0,0,16,0,0,0,0,0,0,0,
  24,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,80,229,116,100,4,0,0,0,8,1,0,0,0,0,0,0,8,1,64,0,0,0,0,0,
  8,1,64,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,235,254,0,0,0,0,0,0,
  16,17,64,0,0,0,0,0,37,0,0,0,0,0,0,0,232,0,64,0,0,0,0,0,1,255,255,255,0,0,0,0,0,0,0,0,0,0,0,0,
  7,0,0,0,0,0,0,0]⟩

private theorem laid (f : File) : Laid ⟨static,places static result (some (0x4000f0,0x400108)),f⟩ kept input result [] := by
  refine ⟨?_,rfl,rfl,by simp,rfl,?_⟩
  · unfold LayoutResult.Serves
    decide_cbv
  · dsimp only
    decide +kernel

private theorem facts : heads bytes (some (0x4000f0,0x400108)) = some (result.image.headers,result.image.headers.map (·.1),[],none,1) := by decide +kernel

/-- The names of a static program whose startup code calls one resolver. -/
theorem static_edges : ∃ f, File.open bytes (some (0x4000f0,0x400108)) = .ok f ∧
    Shown ⟨static,places static result (some (0x4000f0,0x400108)),f⟩ input.setting result.image ∧
    Case.edges ⟨static,places static result (some (0x4000f0,0x400108)),f⟩ = true := by
  obtain ⟨f,opened,same,has⟩ := opens facts
  simp only [Prod.mk.injEq] at has
  obtain ⟨access,segments,tags,interp,-⟩ := has
  have shown : Shown ⟨static,places static result (some (0x4000f0,0x400108)),f⟩ input.setting result.image :=
    {heads := access,segments
     table := by show Relr.Elf.number f.bytes 32 8 = 64 ∧ Relr.Elf.number f.bytes 56 2 = _; rw [same]; decide +kernel
     size := by show _ ≤ f.bytes.size; rw [same]; decide +kernel
     shared := rfl
     stack := by decide_cbv
     loader := .inl interp}
  refine ⟨f,opened,shown,edges (laid f) shown ?_⟩
  have check : sorted ⟨static,places static result (some (0x4000f0,0x400108)),f⟩ result = true := by decide_cbv
  refine {once := by decide +kernel,called := fun z mz _ _ _ => sorted_called check z mz,usual := fun i lt => (sorted_inputs check i lt).1
          still := fun i lt => (sorted_inputs check i lt).2,full := by decide +kernel,slots := ?_,tags := ?_,heads := ?_,both := by decide +kernel,startup := ?_,quiet := ?_}
  · intro v is
    change f.view.tags.lookup 3 = some v at is
    rw [tags] at is; cases is
  · change f.view.tags.isEmpty = _
    rw [tags]; decide +kernel
  · decide +kernel
  · intro p is
    have : result.seat input [.startupRelocations] = some ⟨0x4000f0,240,24⟩ := by rfl
    rw [this] at is; cases is; rfl
  · intro none_
    have : result.seat input [.startupRelocations] = some ⟨0x4000f0,240,24⟩ := by rfl
    rw [this] at none_; cases none_

/-- The table of resolvers is in the file as a whole. -/
theorem startup_mapped : Relr.Mapping.mapRange (result.image.headers.map (·.1)) bytes.size 0x4000f0 24 = some 240 :=
  room_mapped (q := input.setting) (rooms := result.rooms) (i := result.image) (lead := [(0x6474e550,2)]) (r := {name := ".rela.dyn",size := 24,align := 8}) (p := ⟨0x4000f0,240,24⟩)
    (by decide_cbv) (by decide +kernel) (by decide +kernel) (by decide +kernel) (List.mem_of_getElem? (i := 1) rfl) rfl (by decide)

#print axioms startup_mapped

/-! ## A library -/

private def shared : Selection := program {kind := .shared,relro := false}

private def sharedExtras : List Extra := [⟨.dynamic,32,8⟩,⟨.reserved,24,8⟩]

private def sharedNames : List (String × Nat) := [("_etext",0xea),("_edata",0x1130),("__bss_start",0x1130),("_end",0x1138),("_DYNAMIC",0x10f0),
  ("_GLOBAL_OFFSET_TABLE_",0x1110),("__ehdr_start",0)]

private def sharedInput : LayoutInput := .of shared kept false sharedExtras (sharedNames.map (·.1))

private def sharedResult : LayoutResult :=
  {rooms := #[{name := ".text",size := 2,align := 1,code := true},{name := ".dynamic",size := 32,align := 8,change := .early},
     {name := ".got.plt",size := 24,align := 8,change := .free},{name := ".data",size := 8,align := 8,change := .always},
     {name := ".bss",size := 8,align := 8,zero := true,change := .always}]
   pieces := [⟨.of shared 0,0,0⟩,⟨.of shared 1,3,0⟩,⟨.of shared 2,4,0⟩],seats := [(1,0),(2,0)],names := sharedNames
   image := {
     places := #[⟨0xe8,232,2⟩,⟨0x10f0,240,32⟩,⟨0x1110,272,24⟩,⟨0x1128,296,8⟩,⟨0x1130,304,8⟩]
     headers := [(⟨1,0,0,234,234⟩,5,4096),(⟨1,240,0x10f0,64,72⟩,6,4096),(⟨2,240,0x10f0,32,32⟩,6,8)]
     finish := 304,pointer := 0}}

private def sharedBytes : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,64,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,234,0,0,0,0,0,0,0,234,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,
  1,0,0,0,6,0,0,0,240,0,0,0,0,0,0,0,240,16,0,0,0,0,0,0,240,16,0,0,0,0,0,0,64,0,0,0,0,0,0,0,
  72,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,240,0,0,0,0,0,0,0,240,16,0,0,0,0,0,0,
  240,16,0,0,0,0,0,0,32,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,235,254,0,0,0,0,0,0,
  3,0,0,0,0,0,0,0,16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,16,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0]⟩

private theorem sharedLaid (f : File) : Laid ⟨shared,places shared sharedResult none,f⟩ kept sharedInput sharedResult [] := by
  refine ⟨?_,rfl,rfl,by simp,rfl,?_⟩
  · unfold LayoutResult.Serves
    decide_cbv
  · dsimp only
    decide +kernel

private theorem sharedFacts : heads sharedBytes none = some (sharedResult.image.headers,sharedResult.image.headers.map (·.1),[(3,0x1110)],none,0) := by decide +kernel

/-- The names of a library. -/
theorem shared_edges : ∃ f, File.open sharedBytes none = .ok f ∧ Shown ⟨shared,places shared sharedResult none,f⟩ sharedInput.setting sharedResult.image ∧
    Case.edges ⟨shared,places shared sharedResult none,f⟩ = true := by
  obtain ⟨f,opened,same,has⟩ := opens sharedFacts
  simp only [Prod.mk.injEq] at has
  obtain ⟨access,segments,tags,interp,-⟩ := has
  have shown : Shown ⟨shared,places shared sharedResult none,f⟩ sharedInput.setting sharedResult.image :=
    {heads := access,segments
     table := by show Relr.Elf.number f.bytes 32 8 = 64 ∧ Relr.Elf.number f.bytes 56 2 = _; rw [same]; decide +kernel
     size := by show _ ≤ f.bytes.size; rw [same]; decide +kernel
     shared := rfl
     stack := by decide_cbv
     loader := .inl interp}
  refine ⟨f,opened,shown,edges (sharedLaid f) shown ?_⟩
  have check : sorted ⟨shared,places shared sharedResult none,f⟩ sharedResult = true := by decide_cbv
  refine {once := by decide +kernel,called := fun z mz _ _ _ => sorted_called check z mz,usual := fun i lt => (sorted_inputs check i lt).1
          still := fun i lt => (sorted_inputs check i lt).2,full := by decide +kernel,slots := ?_,tags := ?_,heads := ?_,both := by decide +kernel,startup := ?_
          quiet := fun _ => .inl rfl}
  · intro v is
    change f.view.tags.lookup 3 = some v at is
    rw [tags] at is; cases is
    exact ⟨⟨0x1110,272,24⟩,rfl,rfl⟩
  · change f.view.tags.isEmpty = _
    rw [tags]; decide +kernel
  · decide +kernel
  · intro p is
    have : sharedResult.seat sharedInput [.startupRelocations] = none := by rfl
    rw [this] at is; cases is

#print axioms static_edges
#print axioms shared_edges
end SystemLink.Stages.EdgesExample
