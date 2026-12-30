import DriverNoLibraries
import LinkReferenceSystemOrigin

/-! Carry the object classification through the ordinary direct path of the
reference driver, including its search for indirect dependencies. -/
namespace DriverNoLibraries
open CoreLink (Files Snapshot)
open LinkReference LinkReference.System
open SystemLink (Input ObjectFile Resolved)

variable {disk : Files} {args : List ScriptSource.Argument} {xs : List Input}

/-- The successful reads are all objects, one for each argument. This holds
even when a file's mode would allow a shared library. -/
theorem Regular.objects (reg : Regular disk args) {r : Reader}
    (ok : (openInputs r args : Snapshot _).run disk = .ok xs) :
    ∃ fs : List ObjectFile, xs = fs.map Input.object ∧ fs.length = args.length := by
  induction args generalizing xs with
  | nil =>
    unfold openInputs at ok
    cases Except.ok.inj ok
    exact ⟨[],rfl,rfl⟩
  | cons a args ih =>
    obtain ⟨path,mode,_,_,rfl,_⟩ := reg a (by simp)
    unfold openInputs at ok
    obtain ⟨x,one,ok⟩ := snap_ok.mp ok
    obtain ⟨ys,rest,ok⟩ := snap_ok.mp ok
    cases Except.ok.inj ok
    obtain ⟨fs,rfl,len⟩ := ih (fun y hy => reg y (List.mem_cons_of_mem _ hy)) rest
    unfold openInput at one
    obtain ⟨b,read,one⟩ := snap_ok.mp one
    obtain ⟨_,_,one⟩ := snap_ok.mp one
    obtain ⟨elf,kind⟩ := reg.header (path := path) ⟨⟨mode,by simp⟩,read_ok read⟩
    simp only [elf,kind,ite_true,show (1 == (3 : Nat)) = false from rfl,Bool.false_eq_true,ite_false] at one
    obtain ⟨f,_,one⟩ := snap_ok.mp one
    cases Except.ok.inj one
    exact ⟨f::fs,rfl,by simp [len]⟩

theorem noShared (fs : List ObjectFile) : Resolved.shareds (fs.map Input.object) = [] := by
  induction fs with
  | nil => simp [Resolved.shareds]
  | cons _ _ ih => simpa only [List.map_cons,Resolved.shareds] using ih

private theorem noLazy (fs : List ObjectFile) :
    (fs.map Input.object).any SystemLink.Lazy.libraries = false := by
  induction fs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,List.any_cons,ih]
    rfl

private theorem numbered (fs : List ObjectFile) :
    Input.placeAll 0 (fs.map Input.object) = (0,fs.map Input.object) := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,Input.placeAll,Input.place,Input.rows,List.append_nil,ih]

variable {j : Command.Job} {src : ScriptSource.State} {o : SystemLink.Options}

/-- With neither wrapping nor interspersed requests, the ordinary gather
keeps the entire object list. The lazy library branch cannot fire. -/
theorem Regular.gather (reg : Regular disk src.files) (wrap : j.finish.wrap = [])
    (asks : j.loading.asks = []) (ok : (gathered j src o : Snapshot _).run disk = .ok xs) :
    ∃ fs : List ObjectFile, xs = fs.map Input.object ∧ fs.length = src.files.length := by
  unfold gathered at ok
  simp only [wrap,List.isEmpty_nil,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false] at ok
  obtain ⟨ys,opened,ok⟩ := snap_ok.mp ok
  obtain ⟨fs,rfl,len⟩ := reg.objects opened
  have none := noLazy fs
  simp only [none,Bool.and_false,Bool.false_eq_true,ite_false,asking,asks,List.isEmpty_nil,
    Bool.or_true,Bool.true_or,ite_true] at ok
  cases Except.ok.inj ok
  exact ⟨fs,rfl,len⟩

/-- There is no seed for DT_NEEDED traversal, even when the options request it. -/
theorem behind_objects (disk : Files) (j : Command.Job) (src : ScriptSource.State)
    (o : SystemLink.Options) (fs : List ObjectFile) :
    (behind j src o (fs.map Input.object) : Snapshot _).run disk = .ok [] := by
  unfold behind
  rw [noShared]
  split <;> rfl

private theorem copied_empty {paths : List String} {more : List Input}
    (ok : copied paths o xs [] = .ok more) : more = [] := by
  unfold copied at ok
  split at ok
  · cases ok; rfl
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok; rfl

/-- The actual inputs returned by the driver contain neither direct nor
indirect libraries. A package note can add one more regular object. -/
theorem Regular.opened (reg : Regular disk src.files) (wrap : j.finish.wrap = [])
    (asks : j.loading.asks = [])
    (ok : (System.opened j : Snapshot _).run disk = .ok (src,o,xs)) :
    Resolved.shareds xs = [] ∧ src.files.length ≤ xs.length := by
  unfold System.opened at ok
  obtain ⟨⟨state,text⟩,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨opts,_,ok⟩ := snap_ok.mp ok
  obtain ⟨ys,got,ok⟩ := snap_ok.mp ok
  split at ok
  · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  obtain ⟨libs,more,ok⟩ := snap_ok.mp ok
  obtain ⟨extra,copy,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  obtain ⟨fs,rfl,len⟩ := reg.gather wrap asks got
  rw [behind_objects] at more
  cases more
  cases copied_empty (lift_ok.mp copy)
  rw [List.append_nil,numbered]
  cases j.finish.package with
  | none => simp [noShared,len]
  | some bytes =>
    constructor
    · change Resolved.shareds (fs.map Input.object ++ [System.package opts.machine bytes]) = []
      generalize fs = objects
      induction objects with
      | nil => simp [System.package,Resolved.shareds]
      | cons _ _ ih => simpa only [List.map_cons,List.cons_append,Resolved.shareds] using ih
    · simp [len]

end DriverNoLibraries
