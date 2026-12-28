import LinkArchiveCommand

/-! The reference finds the archive and its member, and keeps this link in its freestanding stages. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach objects odd unnamed framed wanting unsupported general from LinkReferenceSystem in LinkReference.System

def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}
computed src : ScriptSource.State := st ((j1.read : Snapshot _).run files)
theorem go_sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
open Archive in
theorem steps_next {thin : Bool} {b : ByteArray} {names p out s} (h : step thin b names p = .ok s) (here : p < b.size) (on : p < s.next) :
    steps thin b names p out = steps thin b s.names s.next (s.entry.toList ++ out) := by
  rw [steps,ite_eq_left here,h]; exact ite_eq_left on
open Archive in
theorem steps_stop {thin : Bool} {b : ByteArray} {names p out} (h : b.size ≤ p) : steps thin b names p out = .ok out := by
  rw [steps,ite_eq_right (Nat.not_lt.mpr h)]
theorem cut_ok {b x : ByteArray} {p n : Nat} (fits : p+n ≤ b.size) (h : b.extract p (p+n) = x) : CoreLink.slice b p n = .ok x := by
  unfold CoreLink.slice; simp [h,fits]
@[cbv_eval] theorem index_field : CoreLink.slice lib 8 16 = .ok ⟨#[47,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]⟩ := cut_ok (by rw [lib_size]; decide) index_name
@[cbv_eval] theorem index_size : CoreLink.slice lib 56 10 = .ok ⟨#[49,48,32,32,32,32,32,32,32,32]⟩ := cut_ok (by rw [lib_size]; decide) (by rw [lib_is]; exact Literal.file_extract (by decide +kernel))
@[cbv_eval] theorem member_field : CoreLink.slice lib 78 16 = .ok ⟨#[102,46,111,47,32,32,32,32,32,32,32,32,32,32,32,32]⟩ := cut_ok (by rw [lib_size]; decide) (by rw [lib_is]; exact Literal.file_extract (by decide +kernel))
@[cbv_eval] theorem member_size : CoreLink.slice lib 126 10 = .ok ⟨#[52,48,49,32,32,32,32,32,32,32]⟩ := cut_ok (by rw [lib_size]; decide) (by rw [lib_is]; exact Literal.file_extract (by decide +kernel))
theorem index_step : CoreLink.Archive.step false lib none 8 = .ok ⟨none,none,78⟩ := by cbv
@[cbv_eval] theorem member_data : CoreLink.slice lib 138 401 = .ok memb := cut_ok (by rw [lib_size]; decide) inside
theorem member_step : CoreLink.Archive.step false lib none 78 = .ok ⟨some ⟨"f.o",78,some memb,none⟩,none,540⟩ := by cbv
theorem lib_read : Archive.read lib = .ok [⟨"f.o",78,some memb,none⟩] := by
  have thin : Archive.isThin lib = false := by
    show (lib.extract 0 8 == _) = false
    rw [magic]; decide +kernel
  have known : CoreLink.require (Archive.recognizes lib) "not an archive" = .ok () := by
    show CoreLink.require (lib.extract 0 8 == _ || _) _ = _
    rw [magic,show ((⟨#[33,60,97,114,99,104,62,10]⟩ : ByteArray) == "!<arch>\n".toUTF8) = true by decide +kernel]
    rfl
  unfold Archive.read
  rw [known,thin,steps_next index_step (by rw [lib_size]; decide) (by decide),steps_next member_step (by rw [lib_size]; decide) (by decide),steps_stop (by rw [lib_size]; decide)]
  rfl
theorem file_first : go (Disk.read "c.o") files = .ok caller := by rw [go_is]; kernel_rfl
theorem file_second : go (Disk.read "lib.a") files = .ok library := by rw [go_is]; kernel_rfl
theorem objects_first : go (objects "c.o") files = .ok [caller] := by
  obtain ⟨r,t⟩ : Archive.isRegular caller = false ∧ Archive.recognizes caller = false := by decide +kernel
  have e : SystemLink.isElf caller = true := by rw [← obj_is]; cbv
  unfold objects
  simp only [go_bind,file_first,ok_bind,r,t,e,Bool.false_eq_true,ite_false,ite_true,go_pure]
theorem objects_second : go (objects "lib.a") files = .ok [member] := by
  have r : Archive.isRegular library = true := by unfold Archive.isRegular; rw [← lib_is,magic]; decide +kernel
  have e : SystemLink.isElf member = true := by rw [← memb_is]; cbv
  have l := lib_read
  rw [lib_is,memb_is] at l
  unfold objects
  simp only [go_bind,file_second,ok_bind,r,ite_true,l,go_lift]
  show Except.ok (List.filter SystemLink.isElf [member]) = _
  simp [e]

noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem paths : ScriptSource.filesOf src.files = [("c.o",flag 0),("lib.a",flag 1)] := by kernel_rfl
abbrev native (b : ByteArray) : Bool := SystemLink.Machine.ofFile b == some .x86
theorem parted {b : ByteArray} (h : native b = true) : List.partition (fun b => SystemLink.Machine.ofFile b == some SystemLink.Machine.x86) [b] = ([b],[]) := by
  unfold native at h; simp [List.partition_eq_filter_filter,h]
/- Reuse both file headers in the stage checks and the proof of plain sections. -/
evaluated first : ResultOf Objects.FileInfo := Objects.readInfoAs 8 1 obj
evaluated second : ResultOf Objects.FileInfo := Objects.readInfoAs 8 1 memb

attribute [local cbv_eval] first_is second_is

/- The array pattern #[st] in Format.readInfo has no usable cbv equations.
Match on the underlying list instead, including the empty and multiple-table cases. -/
private def tableCase (motive : Array Objects.Section → Sort u) (a : Array Objects.Section)
    (yes : (t : Objects.Section) → motive #[t]) (no : (a : Array Objects.Section) → motive a) : motive a :=
  match a with
  | ⟨[s]⟩ => yes s
  | a => no a
private theorem tableCase_eq : @Format.readInfo.match_6.{u} = @tableCase.{u} := by
  funext motive ⟨l⟩ yes no
  match l with
  | [] | [_] | _::_::_ => rfl

theorem go_suits : go (System.suits j1) files = .ok false := by
  have a1 : (j1.finish.relocatable || (j1.refuse unsupported).toOption.isNone) = false := by kernel_rfl
  have a3 : ((j1.refuse Command.loaderSettings).toOption.isNone || j1.loading.definitions.any (·.target.isSome)) = false := by kernel_rfl
  have a4 : (j1.finish.buildId.any (·.size % 4 != 0) || j1.gc && j1.loading.keepExported) = false := by kernel_rfl
  have a2 : j1.options.orphanPolicy.any (· != .place) = false := by kernel_rfl
  have m1 : (SystemLink.Machine.ofFile caller == some .x86) = true := by rw [← obj_is]; cbv
  have m2 : (SystemLink.Machine.ofFile member == some .x86) = true := by rw [← memb_is]; cbv
  have u1 : (Pic.usesGot caller || StaticLower.needed [caller] true) = false := by rw [← obj_is]; cbv
  have u2 : (Pic.usesGot member || StaticLower.needed [member] true) = false := by rw [← memb_is]; cbv
  have g : (j1.options.flavor == some .lld) = false := by kernel_rfl
  have n : unnamed [caller,member] = false := by rw [← obj_is,← memb_is]; delta unnamed; simp only [Std.HashSet.contains_ofList]; cbv
  have o : odd false [caller,member] = false := by delta odd; simp only [n]; rw [← obj_is,← memb_is]; cbv
  obtain ⟨f1,f2⟩ : framed caller = false ∧ framed member = false := by
    rw [← obj_is,← memb_is]
    delta framed SystemLink.ObjectFile.read SystemLink.ObjectFile.decode SystemLink.readSection
    simp only [tables_plain]
    delta Format.readInfo
    rw [tableCase_eq]
    decide_cbv
  have w : wanting [caller,member] = false := by rw [← obj_is,← memb_is]; delta wanting; simp only [Std.HashSet.contains_ofList]; cbv
  unfold System.suits
  simp only [a1,a2,a3,a4,g,file_first,file_second,Bool.and_false,Bool.false_and,go_bind,go_sources,ok_bind,paths,Bool.false_eq_true,ite_false,Option.isNone_none,Option.any_none,Bool.true_and,Bool.false_or,
    List.forIn_cons,List.forIn_nil,objects_first,objects_second,parted m1,parted m2,List.any_cons,List.any_nil,Bool.or_false,u1,u2,go_pure,List.nil_append,List.cons_append,o,f1,f2,w]

end LinkArchive
