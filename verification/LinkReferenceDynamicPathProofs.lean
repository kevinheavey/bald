import LinkReferenceDynamicProofs

/-! Reopening a file can change its load bias and fallback name.
Prove that the chosen search tag still determines both directory
precedence and the path list inherited by children. -/
namespace LinkReference.Dynamic.Path
open Relr.Dynamic Relr.Dynamic.Search Relr.Elf

private theorem terminated {ts : Tags} {z : Nat} {rest : Tags}
    (valid : ∀ t ∈ ts, t.1 ≠ 0) :
    (ts ++ (0,z)::rest).takeWhile (·.1 != 0) = ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hn := valid a (by simp)
    have tail := ih (fun t h => valid t (by simp [h]))
    simp [hn,tail]

private theorem sameTags {a b : Source} {name other} {d v : DynDir}
    (x : HeaderSound a name d) (y : HeaderSound b other v) (file : a.bytes = b.bytes) :
    d.ts = v.ts ∧ d.strs = v.strs := by
  have ss := x.headers.trans ((congrArg Dir.headers file).trans y.headers.symm)
  have row := x.dynamic
  rw [ss,y.dynamic] at row
  have dyn := (List.cons.inj row).1
  obtain ⟨_,_,left,nz⟩ := x.pairs
  obtain ⟨_,_,right,valid⟩ := y.pairs
  rw [file,← dyn,right] at left
  have ts : d.ts = v.ts := by
    rw [← terminated (z := _) (rest := _) nz,← left,terminated valid]
  obtain ⟨addr,size,off⟩ := x.strings
  rw [ts,y.strings.1] at addr
  rw [ts,y.strings.2.1] at size
  have eqA := (Option.some.inj addr).symm
  have eqN := (Option.some.inj size).symm
  rw [ss,file,eqA,eqN,y.strings.2.2] at off
  have eqO := (Option.some.inj off).symm
  exact ⟨ts,by cases ed : d.strs; cases ev : v.strs; simp_all⟩

variable {e : Entry} {s : Space} {file : Name} {parents : Paths} {o : Opened}

/-- RUNPATH is local to the requesting object and comes after the
environment. RPATH precedes the environment and extends the inherited
chain. Slash-containing dependency names bypass this directory search. -/
theorem searched {d : Dso} {path : Name} {newDtags : Bool} (same : e.src.bytes = d.src.bytes)
    (missing : d.dir.ts.lookup (if newDtags then 15 else 29) = none)
    (found : rawTag e d.dir (if newDtags then 29 else 15) = .ok (some path)) (opened : openFile s e file parents = .ok o) :
    ∃ ds, expandDirs s file path = .ok ds ∧
      o.chain = (if newDtags then parents else ds ++ parents) ∧
      ∀ n : Name, 47 ∉ n →
        Search.candidates s o n =
          filesIn s n (if newDtags then s.environment ++ ds
            else ds ++ parents ++ s.environment) ++
          (s.cache.lookup n).toList ++ filesIn s n s.defaults := by
  obtain ⟨_,_,inheritance,h,old,new⟩ := open_sound opened
  obtain ⟨ts,strs⟩ := sameTags h (header_sound d.directoryRead) same
  have change (k : Nat) : rawTag e o.dir k = rawTag e d.dir k := by
    unfold rawTag
    rw [ts,strs]
  have absent : rawTag e d.dir (if newDtags then 15 else 29) = .ok none := by
    unfold rawTag
    rw [missing]
    rfl
  unfold tagged at old new
  rw [change] at old new
  cases mode : newDtags <;> simp only [mode,Bool.false_eq_true,ite_false,ite_true] at found absent
  · rw [found] at old
    rw [absent] at new
    obtain ⟨ds,dirs,rpath⟩ := Dir.bound (p := expandDirs s file path) old
    have run : o.runpath = none := (Except.ok.inj new).symm
    have r : o.rpath = some ds := (Except.ok.inj rpath).symm
    refine ⟨ds,dirs,by simp [Opened.chain,run,r,inheritance],?_⟩
    intro n hn
    simp [Search.candidates,hn,Opened.chain,run,r,inheritance]
  · rw [found] at new
    rw [absent] at old
    obtain ⟨ds,dirs,runpath⟩ := Dir.bound (p := expandDirs s file path) new
    have run : o.runpath = some ds := (Except.ok.inj runpath).symm
    refine ⟨ds,dirs,by simp [Opened.chain,run,inheritance],?_⟩
    intro n hn
    simp [Search.candidates,hn,run]

theorem directories {j : Job} {b : ByteArray} (c : Certificate j b) {path : Name} (specified : j.runpath = some path)
    (same : e.src.bytes = b) (opened : openFile s e file parents = .ok o) :
    ∃ ds, expandDirs s file path = .ok ds ∧
      o.chain = (if j.output.newDtags then parents else ds ++ parents) ∧
      ∀ n : Name, 47 ∉ n →
        Search.candidates s o n =
          filesIn s n (if j.output.newDtags then s.environment ++ ds
            else ds ++ parents ++ s.environment) ++
          (s.cache.lookup n).toList ++ filesIn s n s.defaults := by
  have src : c.obj.src.bytes = b := congrArg Source.bytes c.group.rootRead
  obtain ⟨missing,tag,_⟩ := searchPath c e same
  rw [specified] at tag
  refine searched (d := c.obj) (same.trans src.symm) ?_ ?_ opened <;>
    cases mode : j.output.newDtags <;> simp only [Job.searchTag,Job.otherTag,mode] at missing tag <;>
      first | exact missing | exact tag

end LinkReference.Dynamic.Path
