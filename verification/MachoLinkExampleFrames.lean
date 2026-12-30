import MachoLinkExampleUnwind
import MachoLinkFramed

/-! What the unwinder reads in `__eh_frame` of the small link comes from the records of its objects. That of `work.o` has a personality function and an
exception table. -/
open MachoLink CoreLink MachoLink.Meaning MachoLink.Frames
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
deriving instance Lean.ToExpr for Runtime.Frames.Common
namespace MachoLink.Small

theorem mainRead : ∃ y ps, Frames.Read mainFile mainOut 2 y ps :=
  explicit_read mainMore (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem workRead : ∃ y ps, Frames.Read workFile workOut 3 y ps :=
  explicit_read workMore (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Bald keeps all records. -/
def mainItems : List Item := [⟨0,24,1232,0⟩,⟨24,64,1256,0⟩,⟨64,96,1296,0⟩]
def workItems : List Item := [⟨0,32,1328,0⟩,⟨32,80,1360,0⟩]
/-- Where the symbols of the records are in the image, which the Lean linker added for the most part. -/
def mainPlaces : Places := ⟨fun i => if i = 6 then 4294968488 else 4294968504,fun _ => 0⟩
def workPlaces : Places := ⟨fun i => if i = 4 then 4294968507 else 4294968704,fun _ => 4294971400⟩

noncomputable def mainEh : ByteArray := (mainFile.sections[2]!).data
noncomputable def workEh : ByteArray := (workFile.sections[3]!).data
run_code mainCie : Runtime.Frames.Common := value (do Runtime.Frames.common ((← ObjectFile.parse "main.o" mainBytes).sections[2]!).data ⟨0,0,96⟩ 8 24)
run_code workCie : Runtime.Frames.Common := value (do Runtime.Frames.common ((← ObjectFile.parse "work.o" workBytes).sections[3]!).data ⟨0,0,80⟩ 8 32)
theorem mainCie_ : Runtime.Frames.common mainEh ⟨0,0,mainEh.size⟩ 8 24 = .ok mainCie := by by_kernel
theorem workCie_ : Runtime.Frames.common workEh ⟨0,0,workEh.size⟩ 8 32 = .ok workCie := by by_kernel
theorem workPersonAt : Runtime.Frames.personAt workEh 8 32 = some 19 := by by_kernel

theorem workStandsCie {c : Frames.Common} (cie : Cie workFile 3 (fixupsAt workFile.sections[3]!) 0 32 c) : StandsCie workEh image ehTable workPlaces ⟨0,32,1328,0⟩ c := by
  have person := cie.person
  have contents : c.contents = workCie := by have := cie.contents; exact Except.ok.inj (this.symm.trans workCie_)
  rw [contents] at person
  have some_ : c.personality.isSome = true := by
    cases h : c.personality with
    | none => rw [h] at person; exact absurd person.1 (by decide +kernel)
    | some _ => rfl
  refine ⟨rfl,by decide +kernel,⟨by decide +kernel,by rw [image_size]; decide,fun i low high out => ?_⟩,fun i h => ⟨19,1351,workPersonAt,?_⟩⟩
  · have : i < 19 ∨ 23 ≤ i := by
      rcases Nat.lt_or_ge i 19 with h | h
      · exact .inl h
      · rcases Nat.lt_or_ge i 23 with h' | h'
        · exact absurd ⟨some_,19,workPersonAt,4,by by_kernel,h,h'⟩ out
        · exact .inr h'
    have all : ∀ i < 32, 8 ≤ i → (i < 19 ∨ 23 ≤ i) → Relr.Elf.bytes image (1336+(i-8)) = Relr.Elf.bytes workEh i := by decide +kernel
    exact all i high low this
  · exact (by by_kernel : Runtime.Frames.value image (workEh.get! 18).toNat (1328+8+(19-8)) (ehTable.address+(1328+8+(19-8)-ehTable.offset)) image.size = .ok (4294971400,1351))

theorem distance_plain {f : ObjectFile} {s : Section} {p : Nat} {d : Int} (none_ : ∀ q ∈ s.fixups.toList, q.offset ≠ p)
    (stored : (do return Reloc.implicit f.arch 0 (.number 4) (← field s.data p 4) : CoreLink.Result Int) = .ok d) {back : Int} (far : distance f s (fixupsAt s) p 4 = .ok back) : back = d := by
  unfold distance at far
  obtain ⟨n,read,far⟩ := bind_ok.mp far
  rw [fixupsAt_none fun q h => none_ q (by simpa using h)] at far
  cases far
  rw [read] at stored; exact Except.ok.inj stored

theorem frames_main : ∀ z ∈ mainOut.frames.toList, (z.start = 24 ∧ z.function = 6 ∧ z.length = 16 ∨ z.start = 64 ∧ z.function = 9 ∧ z.length = 3) ∧ z.lsda = none ∧ z.personality = none := by decide +kernel
theorem frames_work : ∀ z ∈ workOut.frames.toList, z.start = 32 ∧ z.function = 4 ∧ z.length = 6 ∧ z.lsda = some 6 ∧ z.personality = some 1 := by decide +kernel

theorem workStandsFrame {c : Frames.Common} {r : FrameRecord} (contents : c.contents = workCie) (mem : r ∈ workOut.frames) :
    StandsFrame workEh image ehTable workPlaces ⟨32,80,1360,0⟩ c r 1328 := by
  obtain ⟨-,function,length,table,-⟩ := frames_work r (by simpa using mem)
  have data : Runtime.Frames.leb workEh 80 56 = .ok (8,57) := by by_kernel
  have wide : Runtime.Frames.width (c.contents.pointer%16) = .ok 8 := by rw [contents]; by_kernel
  have wide' : Runtime.Frames.width (c.contents.lsda%16) = .ok 8 := by rw [contents]; by_kernel
  refine ⟨by decide +kernel,⟨by decide +kernel,by rw [image_size]; decide,fun i low high out => ?_⟩,fun i low high => by simp [Item.after] at low high; omega,
    ⟨1376,?_⟩,by omega,by rw [length,function]; decide +kernel,fun _ _ w n q w' e d e' => ?_,fun i some_ w n q e d => ?_⟩
  · have : 48 ≤ i ∧ i < 57 ∨ 65 ≤ i := by
      rcases Nat.lt_or_ge i 48 with h | h
      · exact absurd ⟨8,wide,.inl ⟨low,h⟩⟩ out
      · rcases Nat.lt_or_ge i 57 with h' | h'
        · exact .inl ⟨h,h'⟩
        · rcases Nat.lt_or_ge i 65 with h'' | h''
          · exact absurd ⟨8,wide,.inr ⟨by rw [table]; rfl,8,57,8,data,wide',h',h''⟩⟩ out
          · exact .inr h''
    have all : ∀ i < 80, (48 ≤ i ∧ i < 57 ∨ 65 ≤ i) → Relr.Elf.bytes image (1368+(i-40)) = Relr.Elf.bytes workEh i := by decide +kernel
    exact all i high this
  · rw [contents,function]; by_kernel
  · rw [wide] at e; cases e
    rw [data] at d; cases d
    rw [wide'] at e'; cases e'; decide
  · rw [wide] at e; cases e
    rw [data] at d; cases d
    rw [table] at some_; cases some_
    refine ⟨⟨1393,?_⟩,by decide +kernel⟩
    rw [contents]; by_kernel

theorem not_cie {P : Prop} (mark : field (workFile.sections[3]!).data 36 4 = .ok 0) : P := by
  have is : field (workFile.sections[3]!).data 36 4 = .ok 36 := by by_kernel
  rw [is] at mark; cases mark

/-- **What the unwinder reads of `work.o`** is what the Lean linker takes from that object. -/
theorem workReads (C : Runtime.Frames.Commons) : ∃ rs D, Runtime.Frames.Run image ehTable 1328 C rs 1408 D ∧
    (∀ r ∈ rs, ∀ h, r.frame = some h → ∃ v ∈ workOut.frames, ∃ pad, (∃ e ∈ workItems, v.start = e.p) ∧ h = workPlaces.frame v pad) ∧
    ∀ v ∈ workOut.frames, (∃ e ∈ workItems, v.start = e.p) → ∃ r ∈ rs, ∃ pad, r.frame = some (workPlaces.frame v pad) := by
  obtain ⟨y,ps,read⟩ := workRead
  have has : (workOut.frames.toList.map (·.start)) = [32] := by decide +kernel
  obtain ⟨r₀,m₀,start₀⟩ : ∃ r ∈ workOut.frames.toList, r.start = 32 := List.mem_map.mp (by rw [has]; exact List.mem_cons_self)
  have two := read.at_ (r := r₀) (n := 44) (by simpa using m₀) (by rw [start₀]; by_kernel)
  rw [start₀] at two
  have far {back : Int} (h : distance workFile workFile.sections[3]! (fixupsAt workFile.sections[3]!) 36 4 = .ok back) : back = 36 := distance_plain (by decide +kernel) (by by_kernel) h
  have own {c : Frames.Common} (here : y.commons[0]? = some c) : (0,32) ∈ ps ∧ Cie workFile 3 (fixupsAt workFile.sections[3]!) 0 32 c := read.cie_at (n := 28) here (by by_kernel)
  have cie_ : ∃ c, y.commons[0]? = some c := by
    rcases (read.known _ two).2.2.2.2 with ⟨_,_,cie⟩ | ⟨back,c,_,_,d,_,_,h,_⟩
    · exact not_cie cie.mark
    · obtain rfl := far d; exact ⟨c,h⟩
  obtain ⟨c,here⟩ := cie_
  refine read.reads (a := workPlaces) (items := workItems) (by decide) (fun e m => ?_) (fun e m => ?_) (.cons (e := ⟨0,32,1328,0⟩) (.cons (e := ⟨32,80,1360,0⟩) .nil)) C
  · simp only [workItems,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact (own here).1
    · exact two
  · simp only [workItems,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · refine ⟨by rw [image_size]; decide,by decide +kernel,by decide,fun c _ cie => workStandsCie cie,fun back c r _ _ mr told => ?_⟩
      have := (frames_work r (by rw [read.records]; simpa using mr)).1
      exact absurd (told.here.2.1.symm.trans this) (by decide)
    · refine ⟨by rw [image_size]; decide,by decide +kernel,by decide,fun c _ cie => not_cie cie.mark,fun back c r d h mr _ => ?_⟩
      obtain rfl := far d
      have contents : c.contents = workCie := Except.ok.inj ((own h).2.contents.symm.trans workCie_)
      exact ⟨⟨0,32,1328,0⟩,by simp [workItems],rfl,workStandsFrame contents (by rw [read.records]; exact mr)⟩

/-! ## Both objects -/
def bothPlaces (file : Nat) : Places := if file = 0 then mainPlaces else workPlaces

theorem file_of {file : Nat} {f : ObjectFile} (there : link.job.resolved.files[file]? = some f) : file = 0 ∧ f = mainOut ∨ file = 1 ∧ f = workOut := by
  match file with
  | 0 => exact .inl ⟨rfl,Option.some.inj (there.symm.trans mainThere)⟩
  | 1 => exact .inr ⟨rfl,Option.some.inj (there.symm.trans workThere)⟩
  | n+2 =>
    have size : link.job.resolved.files.size = 2 := by by_kernel
    rw [Array.getElem?_eq_none (by omega)] at there; cases there

/-- Where a symbol of a file is in the image. -/
noncomputable def spotAt (file : Nat) (f : ObjectFile) (i : Nat) : Option Nat := (pieces.of job.resolved (Resolved.symbolHome file f.symbols[i]!)).bind found.spot
theorem spots_main : (spotAt 0 mainOut 6,spotAt 0 mainOut 9) = (some 4294968488,some 4294968504) := by cbv
theorem spots_work : (spotAt 1 workOut 4,spotAt 1 workOut 6) = (some 4294968507,some 4294968704) := by cbv

theorem both_only : ∀ r ∈ tables.frames, ∀ g ∈ r.frame, (∃ z ∈ mainOut.frames.toList, g = mainPlaces.frame z 0) ∨ ∃ z ∈ workOut.frames.toList, g = workPlaces.frame z 0 := by decide +kernel
theorem main_kept : ∀ z ∈ mainOut.frames.toList, ∃ r ∈ tables.frames, r.frame = some (mainPlaces.frame z 0) := by decide +kernel
theorem work_kept : ∀ z ∈ workOut.frames.toList, ∃ r ∈ tables.frames, r.frame = some (workPlaces.frame z 0) := by decide +kernel

theorem spot_place {file : Nat} {f : ObjectFile} {i a : Nat} {p : Nat × Nat} (at_ : spotAt file f i = some a) (is : pieces.of job.resolved (Resolved.symbolHome file f.symbols[i]!) = some p) :
    found.spot p = some a := by unfold spotAt at at_; rw [is] at at_; exact at_

theorem bothKeep : Bald.Keeps link x found tables.frames (fun _ _ => True) bothPlaces where
  only r mr g is := by
    rcases both_only r mr g is with ⟨z,mz,e⟩ | ⟨z,mz,e⟩
    · exact ⟨0,mainOut,z,0,mainThere,by simpa using mz,trivial,e⟩
    · exact ⟨1,workOut,z,0,workThere,by simpa using mz,trivial,e⟩
  reads file f z there mz _ := by
    rcases file_of there with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨r,mr,is⟩ := main_kept z (by simpa using mz); exact ⟨r,mr,0,is⟩
    · obtain ⟨r,mr,is⟩ := work_kept z (by simpa using mz); exact ⟨r,mr,0,is⟩
  there file f z g there mz _ says := by
    rcases file_of there with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨which,lsda,person⟩ := frames_main z (by simpa using mz)
      have spots := Prod.ext_iff.mp spots_main
      refine ⟨by omega,?_,fun i _ h => (nomatch lsda.symm.trans h),fun i h => (nomatch person.symm.trans h)⟩
      rcases which with ⟨_,h,_⟩ | ⟨_,h,_⟩
      · exact spot_place (by rw [h]; exact spots.1) says.place
      · exact spot_place (by rw [h]; exact spots.2) says.place
    · obtain ⟨_,function,length,lsda,person⟩ := frames_work z (by simpa using mz)
      have spots := Prod.ext_iff.mp spots_work
      refine ⟨by omega,spot_place (by rw [function]; exact spots.1) says.place,fun i p h home => ?_,fun i h => ?_⟩
      · rw [lsda] at h; cases h
        exact spot_place spots.2 home
      · rw [person] at h; cases h
        have := person_cell
        rw [← named_person] at this; exact this
  alive file f z g there mz says _ start at_ := ⟨file,f,z,g,there,mz,trivial,says,at_⟩

theorem apart_ : ∀ f ∈ link.pieces.functions.toList, ∀ g ∈ link.pieces.functions.toList, found.spot f.place = found.spot g.place → f = g := by decide +kernel
theorem lengths : ∀ y ∈ link.pieces.functions.toList, (∀ z ∈ mainOut.frames.toList, spotAt 0 mainOut z.function = found.spot y.place → y.length = z.length) ∧
    ∀ z ∈ workOut.frames.toList, spotAt 1 workOut z.function = found.spot y.place → y.length = z.length := by decide +kernel

theorem bothTwins : Bald.Twins link x found where
  alike f mf _ start at_ g mg _ at' := by
    obtain rfl := apart_ f (by simpa using mf) g (by simpa using mg) (at_.trans at'.symm)
    refine ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl,?_⟩⟩
    cases f.personality with
    | none => trivial
    | some _ => exact fun _ h => h
  agree file f z g there mz says y my _ same := by
    have here : spotAt file f z.function = found.spot y.place := by
      unfold spotAt
      rw [show pieces.of job.resolved _ = _ from says.place,same]; rfl
    rw [says.length]
    have all := lengths y (by simpa using my)
    rcases file_of there with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact all.1 z (by simpa using mz) here
    · exact all.2 z (by simpa using mz) here

/-- **The records of the small link say what the claim asks**, by what the Lean linker takes from the objects. -/
theorem bothFramed : Bald.Framed link x found tables.frames := Bald.framed made bothKeep bothTwins

#print axioms workReads
#print axioms bothFramed
end MachoLink.Small
