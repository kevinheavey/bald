import LinkArchiveCommand

/-! The reference finds the archive and its member, and keeps this link in its freestanding stages. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach objects odd framed wanting unsupported general from LinkReferenceSystem in LinkReference.System

def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}
computed src : ScriptSource.State := st ((j1.read : Snapshot _).run files)
/-- The answer of a step, hidden from the unifier. -/
@[irreducible] def go {α : Type} (x : Snapshot α) (s : Files) : ResultOf α := x.run s
theorem go_is {α : Type} (x : Snapshot α) (s : Files) : go x s = x.run s := by unfold go; rfl
theorem go_bind {α β : Type} (x : Snapshot α) (f : α → Snapshot β) (s : Files) : go (x >>= f) s = (go x s).bind fun v => go (f v) s := by simp only [go_is]; rfl
theorem go_pure {α : Type} (x : α) (s : Files) : go (pure x) s = .ok x := by rw [go_is]; rfl
theorem go_lift {α : Type} (x : ResultOf α) (s : Files) : go (Disk.lift x) s = x := by rw [go_is]; cases x <;> rfl
theorem ok_bind {α β : Type} (x : α) (f : α → ResultOf β) : (Except.ok x : ResultOf α).bind f = f x := (rfl)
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
@[cbv_eval] theorem index_field : CoreLink.slice lib 8 16 = .ok ⟨#[47,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]⟩ := cut_ok (by rw [lib_size]; decide) (by rw [lib_is]; exact Literal.file_extract (by decide +kernel))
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
  have r : Archive.isRegular caller = false := by kernel_rfl
  have t : Archive.recognizes caller = false := by kernel_rfl
  have e : SystemLink.isElf caller = true := by kernel_rfl
  unfold objects
  simp only [go_bind,file_first,ok_bind,r,t,e,Bool.false_eq_true,ite_false,ite_true,go_pure]
theorem objects_second : go (objects "lib.a") files = .ok [member] := by
  have r : Archive.isRegular library = true := by kernel_rfl
  have e : SystemLink.isElf member = true := by kernel_rfl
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
theorem go_suits : go (System.suits j1) files = .ok false := by
  have a1 : (j1.finish.relocatable || (j1.refuse unsupported).toOption.isNone) = false := by kernel_rfl
  have a3 : ((j1.refuse Command.loaderSettings).toOption.isNone || j1.loading.definitions.any (·.target.isSome)) = false := by kernel_rfl
  have a4 : (j1.finish.buildId.any (·.size % 4 != 0) || j1.gc && j1.loading.keepExported) = false := by kernel_rfl
  have a2 : j1.options.orphanPolicy.any (· != .place) = false := by kernel_rfl
  have m1 : (SystemLink.Machine.ofFile caller == some .x86) = true := by kernel_rfl
  have m2 : (SystemLink.Machine.ofFile member == some .x86) = true := by kernel_rfl
  have u1 : (Pic.usesGot caller || StaticLower.needed [caller] true) = false := by kernel_rfl
  have u2 : (Pic.usesGot member || StaticLower.needed [member] true) = false := by kernel_rfl
  have g : (j1.options.flavor == some .lld) = false := by kernel_rfl
  have o : odd false [caller,member] = false := by kernel_rfl
  have f1 : framed caller = false := by delta framed; reads_object
  have f2 : framed member = false := by delta framed; reads_object
  have w : wanting [caller,member] = false := by delta wanting; simp only [Std.HashSet.contains_ofList]; decide +kernel
  unfold System.suits
  simp only [a1,a2,a3,a4,g,file_first,file_second,Bool.and_false,Bool.false_and,go_bind,go_sources,ok_bind,paths,Bool.false_eq_true,ite_false,Option.isNone_none,Option.any_none,Bool.true_and,Bool.false_or,
    List.forIn_cons,List.forIn_nil,objects_first,objects_second,parted m1,parted m2,List.any_cons,List.any_nil,Bool.or_false,u1,u2,go_pure,List.nil_append,List.cons_append,o,f1,f2,w]

end LinkArchive
