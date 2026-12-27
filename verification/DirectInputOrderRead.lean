import LinkReferenceSystemOrigin

/-! Follow an occurrence through Job.read, including implicit script detection,
and through System.openInputs down to ObjectFile.read. -/
namespace DirectInputOrder
open LinkReference LinkReference.ScriptSource LinkReference.System
open CoreLink (Disk Snapshot Files)
open SystemLink (Input ObjectFile)

def arg (p : String) : Argument := .file p {}

/-- Restrictions on the spelling and the snapshot, independent of either linker's result. -/
structure Direct (disk : Files) (p : String) : Prop where
  word : p.startsWith "-" = false
  literal : p.startsWith "@" = false
  object : ∃ b, disk.read p = some b ∧ scriptText b = none ∧ SystemLink.isElf b = true ∧
    (Relr.Elf.Format.of b).number b 16 2 = 1

variable {disk : Files} {ps : List String} {p : String}

theorem noSearch (d : Direct disk p) : p.startsWith "-l" = false := by
  have h := d.word
  simp only [String.startsWith_string_eq_false_iff] at h ⊢
  exact fun pre => h (.trans (by decide) pre)

private theorem added (d : Direct disk p) {s t : State} (root : s.chroot = "")
    (ok : (s.add (arg p) false : Snapshot _).run disk = .ok t) :
    t = {s with inputs := s.inputs.push (arg p)} := by
  unfold State.add at ok
  obtain ⟨⟨u,xs⟩,one,last⟩ := snap_ok.mp ok
  cases last
  simp only [arg,State.expand,inputPath,noSearch d,Bool.false_and,Bool.false_eq_true,↓reduceIte] at one
  obtain ⟨path,pathOk,one⟩ := snap_ok.mp one
  cases pathOk
  rw [show scriptDepth = 63+1 from rfl,resolve] at one
  have same : below s.chroot p = p := by simp [below,root]
  rw [same] at one
  obtain ⟨text,read,one⟩ := snap_ok.mp one
  unfold libraryScript at read
  obtain ⟨b,found,read⟩ := snap_ok.mp read
  cases read
  obtain ⟨_,exists_,plain,_⟩ := d.object
  cases (read_ok found).symm.trans exists_
  rw [plain] at one
  cases one
  simp [arg,searched,noSearch d]

theorem source (direct : ∀ p ∈ ps, Direct disk p) {j : Command.Job}
    (items : j.inputs = ps.map (Item.input ∘ arg)) (root : j.chroot = "")
    {src text} (ok : (j.read : Snapshot _).run disk = .ok (src,text)) :
    src.files = ps.map arg := by
  unfold Command.Job.read at ok
  obtain ⟨⟨t,script⟩,first,rest⟩ := snap_ok.mp ok
  have same : src.files = t.files := by
    dsimp only at rest
    split at rest
    · split at rest
      · cases rest; rfl
      · obtain ⟨_,bad,_⟩ := snap_ok.mp rest
        cases bad
    · cases rest; rfl
  rw [same]
  rw [items,root] at first
  unfold ScriptSource.read at first
  obtain ⟨⟨s,words⟩,loop,last⟩ := snap_ok.mp first
  cases last
  clear first rest ok same items
  generalize h : ({dirs := j.searchDirs,sysroot := j.sysroot,wanted := j.wanted,closed := !j.systemDirs,chroot := ""} : State) = start at loop
  have empty : start.chroot = "" := h ▸ rfl
  suffices s.files = start.files ++ ps.map arg by simpa [← h,State.files] using this
  clear h
  induction ps generalizing start with
  | nil => cases loop; simp
  | cons p ps ih =>
    rw [List.map_cons,List.forIn_cons] at loop
    obtain ⟨x,one,more⟩ := snap_ok.mp loop
    obtain ⟨m,step,made⟩ := snap_ok.mp one
    cases made
    have eq := added (direct p (by simp)) empty step
    subst m
    rw [ih (fun q hq => direct q (by simp [hq])) _ more empty]
    simp [State.files]

private theorem edited {finish : LinkFinish.Options} {o : SystemLink.Options} {b f}
    (ok : SystemLink.Finish.edit finish o p false b = .ok f) : f.path = p := by
  obtain ⟨c,g,_,read,rfl⟩ := Opened.edited ok
  unfold ObjectFile.read at read
  cases h : ObjectFile.decode c with
  | error => rw [h] at read; cases read
  | ok file =>
    rw [h] at read
    cases Except.ok.inj read
    unfold SystemLink.Finish.slim SystemLink.Finish.bound SystemLink.Resolved.plain
    split <;> split <;> split <;> rfl

private theorem single {r : Reader} {x : Input} (d : Direct disk p)
    (ok : (openInput r (arg p) : Snapshot _).run disk = .ok x) :
    ∃ f, x = .object f ∧ f.path = p := by
  unfold arg openInput at ok
  obtain ⟨b,read,ok⟩ := snap_ok.mp ok
  obtain ⟨_,found,_,elf,kind⟩ := d.object
  cases (read_ok read).symm.trans found
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  simp only [elf,kind,↓reduceIte,show (1 == (3 : Nat)) = false by decide,Bool.false_eq_true] at ok
  obtain ⟨f,made,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  exact ⟨f,rfl,edited (lift_ok.mp made)⟩

theorem openedPaths {r : Reader} {xs : List Input} (direct : ∀ p ∈ ps, Direct disk p)
    (ok : (openInputs r (ps.map arg) : Snapshot _).run disk = .ok xs) :
    ∃ fs : List ObjectFile, xs = fs.map Input.object ∧ fs.map ObjectFile.path = ps := by
  induction ps generalizing xs with
  | nil =>
    rw [List.map_nil,openInputs] at ok
    cases Except.ok.inj ok
    exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
    rw [List.map_cons,openInputs] at ok
    obtain ⟨x,one,ok⟩ := snap_ok.mp ok
    obtain ⟨ys,rest,ok⟩ := snap_ok.mp ok
    cases Except.ok.inj ok
    obtain ⟨f,rfl,name⟩ := single (direct p (by simp)) one
    obtain ⟨fs,rfl,names⟩ := ih (fun q hq => direct q (by simp [hq])) rest
    exact ⟨f::fs,rfl,by simp [name,names]⟩

#print axioms source
#print axioms openedPaths
end DirectInputOrder
