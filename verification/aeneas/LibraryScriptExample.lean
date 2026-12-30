import ScriptReader

/-! What the theorems about library scripts say of the script `/x/libs.so`, which adds a directory, includes `more` and names a group. `more` names `b.o`. -/
open Aeneas Aeneas.Std Result
open bald_library_script hiding gather
open LinkReference.ScriptSource hiding Item
open LinkReference ScriptLists ScriptWords ScriptGather ScriptWalk ScriptReader
open LinkReference.LibraryScript (Token Name Command commands)
open CoreLink (Files Snapshot Disk)
namespace LibraryScriptExample
set_option maxRecDepth 100000

/-! ## A caller of the reader -/

/-- The bytes of a file as a vector, if it fits into memory. -/
def bytes_ (b : ByteArray) : alloc.vec.Vec Std.U8 :=
  if h : (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8)).length ≤ Usize.max then alloc.vec.Vec.from _ h else alloc.vec.Vec.new _

private theorem bytes_exact {b : ByteArray} (h : b.size ≤ Usize.max) : raw (bytes_ b).val = b.data.toList := by
  have : (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8)).length ≤ Usize.max := by
    rw [List.length_map,Array.length_toList]; exact h
  unfold bytes_ raw
  rw [dite_eq_left this,alloc.vec.Vec.from_val,List.map_map]
  exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)

/-- The directories that scripts added, and how many more it takes. It opens files as the reference finds them. -/
def disk (files : Files) (base : String) (closed : Bool) (start : List String) : parts.Files (List String × Nat) where
  add f s := do
    let p ← alloc.string.String.Insts.CoreConvertFromShared0Str.from s
    ok (f.1 ++ (if closed then [] else [rooted base p]),f.2-1)
  «open» f s := do
    let n ← alloc.string.String.Insts.CoreConvertFromShared0Str.from s
    ok (((locate (fun _ => pure true) (start ++ f.1) n false : Snapshot _).run files).toOption.bind fun q => (files.read q).map bytes_,(f.1,f.2-1))

theorem serves (files : Files) (base : String) (closed : Bool) (start : List String) (most : Nat) :
    Serves files base closed start (disk files base closed start) Prod.fst Prod.snd most where
  fresh more _ := ⟨(more,most),rfl,Nat.le_refl _⟩
  adds f s p name_ _ := ⟨(f.1 ++ (if closed then [] else [rooted base p]),f.2-1),by simp only [disk,name_,bind_ok],rfl,by show f.2 ≤ f.2-1+1; omega⟩
  opens f s n q b name_ _ found read size :=
    ⟨(f.1,f.2-1),bytes_ b,by simp only [disk,name_,bind_ok,found,read,Except.toOption,Option.bind_some,Option.map_some],bytes_exact size,rfl,by show f.2 ≤ f.2-1+1; omega⟩

/-! ## The files -/

def script : String := "SEARCH_DIR(\"d\") INCLUDE more GROUP(a.o)"
def more : String := "INPUT(b.o)"
def files : Files where
  read p := if p = "/x/libs.so" then some script.toByteArray else if p = "more" then some more.toByteArray else
    if p = "/x/a.o" ∨ p = "/x/b.o" then some ⟨#[0x7f,69,76,70]⟩ else none

private theorem small {p : String} {b : ByteArray} (h : files.read p = some b) : b.size ≤ 100 := by
  simp only [files] at h
  split at h
  · cases h; decide +kernel
  split at h
  · cases h; decide +kernel
  split at h
  · cases h; decide +kernel
  · cases h

private theorem room (n : Nat) (h : n ≤ 100000) : n ≤ Usize.max := by scalar_tac

private theorem short : Short files 100 := by
  intro q src h _
  exact small h

def before : ScriptSource.State := {dirs := ["/x"], scripts := #["/x/libs.so"]}
def said : List Command := [.dir "d",.include "more",.files true [⟨"a.o",false,false⟩]]
def left : List Command := [.files false [⟨"b.o",false,false⟩],.files true [⟨"a.o",false,false⟩]]

/-- The reference does not find a name with a zero byte. The kernel can't run that test. -/
private theorem plain : "more".contains '\x00' = false := by simp
private theorem found (dirs : List String) : (locate (fun _ => pure true) dirs "more" false : Snapshot _).run files = .ok "more" := by
  unfold locate
  simp only [plain]
  rfl

private theorem bind_run {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {v : α} (h : x.run files = .ok v) : (x >>= f).run files = (f v).run files := by
  show (x.run files >>= fun v => (f v).run files) = _
  rw [h]; rfl
private theorem assoc_run {α β γ : Type} {x : Snapshot α} {f : α → Snapshot β} {g : β → Snapshot γ} : ((x >>= f) >>= g).run files = (x >>= fun v => f v >>= g).run files := by
  show ((x.run files >>= fun v => (f v).run files) >>= fun v => (g v).run files) = (x.run files >>= fun v => (f v).run files >>= fun v => (g v).run files)
  cases x.run files <;> rfl

/-- The commands of the script. -/
private theorem parsed : ∃ ts, libraryWords script = some ts ∧ commands ts.length ts = some said :=
  Option.bind_eq_some_iff.mp (show ((libraryWords script).bind fun ts => commands ts.length ts) = some said by decide +kernel)
private theorem words2 : ∃ ts, libraryWords more = some ts ∧ commands ts.length ts = some [.files false [⟨"b.o",false,false⟩]] :=
  Option.bind_eq_some_iff.mp (show ((libraryWords more).bind fun ts => commands ts.length ts) = some _ by decide +kernel)
private theorem text2 : (Disk.text "more" : Snapshot _).run files = .ok more := by
  have : ((Disk.text "more" : Snapshot _).run files).toOption = some more := by decide +kernel
  cases h : (Disk.text "more" : Snapshot _).run files with
  | error e => rw [h] at this; cases this
  | ok r => rw [h] at this; rw [Option.some.inj this]
private theorem root : rooted "" "d" = "d" := by decide +kernel

def end_ : ScriptSource.State := {dirs := ["/x","d"], scripts := #["/x/libs.so","more"]}

/-- The reference reads both. -/
private theorem read_ : (LinkReference.ScriptSource.gather 64 before said : Snapshot _).run files = .ok (end_,left) := by
  obtain ⟨ts,a,b⟩ := words2
  unfold LinkReference.ScriptSource.gather said
  simp only [List.foldlM_cons,List.foldlM_nil]
  rw [bind_run rfl]
  dsimp only
  rw [ite_eq_right (by decide)]
  rw [assoc_run,bind_run (found _)]
  rw [show below before.chroot "more" = "more" from ScriptResolve.below_empty _,assoc_run,bind_run text2]
  simp only [a,b]
  show Except.ok _ = _
  simp only [before,root]
  rfl

/-- `gathers` of this script: the reference reads the script and the one that it includes. -/
theorem walked : ∃ after n, n = 1 ∧ Gathers files "" false ["/x"] 64 n [] said after left := by
  obtain ⟨after,n,_,size,_,all⟩ := gathers (base := "") (closed := false) (start := ["/x"]) (more := []) said ⟨rfl,rfl,rfl,rfl⟩ read_
  have one : before.scripts.size = 1 := rfl
  have two : end_.scripts.size = 2 := rfl
  exact ⟨after,n,by omega,all⟩

/-- `few_dirs` of it. -/
theorem directories : ∃ after n, Gathers files "" false ["/x"] 64 n [] said after left ∧ after.length ≤ ([] : List String).length + (said.flatMap saying).length + n * (100+1) := by
  obtain ⟨after,n,_,all⟩ := walked
  exact ⟨after,n,all,few_dirs (fun p b h => room _ ((small h).trans (by decide))) short all (by decide)⟩

/-- **Bald's reader takes the same from it**: `keeps`, `gather_run` and `source_run` together. -/
theorem taken : ∃ text items g after, raw text.val = script.toByteArray.data.toList ∧ bald_library_script.read text = ok (some items) ∧
    bald_library_script.gather (parts.Reader.Insts.Bald_library_scriptGatherUsize (disk files "" false ["/x"])) g text = ok (some (),after) ∧
      (made after.parts).1 = marks 0 (left.flatMap saying) := by
  obtain ⟨ts,words_,commands_⟩ := parsed
  obtain ⟨text,items,bytes_,reads,count_,views⟩ := source_run (room _ (by decide +kernel)) words_ commands_ (by decide)
  obtain ⟨last,n,one,all_⟩ := walked
  obtain ⟨g,_,has,much⟩ := begins (inst := disk files "" false ["/x"]) (dirs := Prod.fst) (room := Prod.snd) ([],1000000)
  have keeps_ := keeps (serves files "" false ["/x"] 1000000) (by scalar_tac)
  obtain ⟨after,run,is⟩ := gather_run keeps_ (fun p b h => room _ ((small h).trans (by decide))) short all_ (by omega) (by decide) reads
    (count_.trans (by decide +kernel)) views has (by
      refine Nat.le_trans ?_ much
      simp only; scalar_tac)
  refine ⟨text,items,g,after,bytes_,reads,run,?_⟩
  have : made after.parts = ScriptWalk.all join (left.flatMap saying) ([],0) := congrArg Prod.snd is
  rw [this,all_marks]; rfl

private theorem text : (libraryScript "/x/libs.so" : Snapshot _).run files = .ok (some script) := by
  have : ((libraryScript "/x/libs.so" : Snapshot _).run files).toOption = some (some script) := by decide +kernel
  cases k : (libraryScript "/x/libs.so" : Snapshot _).run files with
  | error e => rw [k] at this; cases this
  | ok r => rw [k] at this; rw [Option.some.inj this]

/-- `resolved` of it, down to the files that it names. -/
theorem opened : ∃ s xs, (ScriptSource.resolve 3 {dirs := ["/x"]} {} "/x/libs.so" : Snapshot _).run files = .ok (s,xs) ∧
    ScriptResolve.Opened files 2 {} "/x/libs.so" end_ (ScriptResolve.lists left) s xs := by
  have good : ((ScriptSource.resolve 3 {dirs := ["/x"]} {} "/x/libs.so" : Snapshot _).run files).toOption.isSome = true := by
    obtain ⟨ts,a,b⟩ := parsed
    unfold ScriptSource.resolve
    dsimp only
    rw [show below "" "/x/libs.so" = "/x/libs.so" from ScriptResolve.below_empty _,bind_run text]
    dsimp only
    simp only [a,b]
    rw [ite_eq_right (by decide),show ({dirs := ["/x"], scripts := #[].push "/x/libs.so"} : ScriptSource.State) = before from rfl,bind_run read_]
    decide +kernel
  cases h : (ScriptSource.resolve 3 {dirs := ["/x"]} {} "/x/libs.so" : Snapshot _).run files with
  | error e => rw [h] at good; cases good
  | ok r =>
    obtain ⟨s,xs⟩ := r
    obtain ⟨_,ts,cs,m,out,words_,commands_,run,_,all⟩ := ScriptResolve.resolved h rfl rfl text
    obtain ⟨ts',words',commands'⟩ := parsed
    cases words_.symm.trans words'
    cases commands_.symm.trans commands'
    cases run.symm.trans read_
    exact ⟨s,xs,rfl,all⟩

#print axioms walked
#print axioms directories
#print axioms taken
#print axioms opened
end LibraryScriptExample
