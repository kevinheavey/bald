import LinkReferenceSystem
import SystemLinkOriginFiles

/-! Follow the files of a command back to the disk. -/
namespace LinkReference.System
open CoreLink (Snapshot Disk Files)
open SystemLink (Input ObjectFile)

/-- These bytes have this name on the disk: a file, or a member of an archive. -/
inductive OnDisk (disk : Files) (name : String) (b : ByteArray) : Prop where
  | file (found : disk.read name = some b)
  | member {path archive} {ms : Array CoreLink.Member} {m : CoreLink.Member} (found : disk.read path = some archive)
      (load : (CoreLink.Archive.load path archive : Snapshot _).run disk = .ok ms) (listed : m ∈ ms) (is : m.path = name ∧ m.data = b)

/-- An object of the link comes from the disk. -/
def Opened (disk : Files) (r : Reader) (f : ObjectFile) : Prop :=
  ∃ name hide b, OnDisk disk name b ∧ SystemLink.Finish.edit r.finish r.options name hide b = .ok f

/-- A successful computation on a snapshot succeeded at every step. -/
theorem snap_ok {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {disk : Files} {y : β} :
    (x >>= f).run disk = .ok y ↔ ∃ a, x.run disk = .ok a ∧ (f a).run disk = .ok y := CoreLink.bind_ok

theorem lift_ok {α : Type} {x : CoreLink.Result α} {disk : Files} {y : α} : (Disk.lift x : Snapshot α).run disk = .ok y ↔ x = .ok y := by
  cases x with
  | ok => exact Iff.rfl
  | error e =>
    constructor
    · intro h; change (Except.error e : CoreLink.Result α) = Except.ok y at h; cases h
    · intro h; cases h

theorem read_ok {path : String} {disk : Files} {b : ByteArray} (ok : (Disk.read path : Snapshot ByteArray).run disk = .ok b) :
    disk.read path = some b := by
  change (if disk.known path then match disk.read path with | some b => .ok b | none => .error _ else .error _ : CoreLink.Result ByteArray) = .ok b at ok
  split at ok
  · split at ok <;> cases ok; assumption
  · cases ok

private theorem snap_ext {α : Type} {x y : Snapshot α} (same : ∀ disk, x.run disk = y.run disk) : x = y := by
  cases x; cases y
  congr 1
  exact funext same

private instance : LawfulMonad Snapshot := LawfulMonad.mk' _
  (id_map := fun x => snap_ext fun disk => by
    change (x.run disk >>= fun v => Except.ok v) = x.run disk
    cases x.run disk <;> rfl)
  (pure_bind := fun _ _ => snap_ext fun _ => rfl)
  (bind_assoc := fun x f g => snap_ext fun disk => by
    change ((x.run disk >>= fun v => (f v).run disk) >>= fun v => (g v).run disk) = (x.run disk >>= fun v => ((f v).run disk >>= fun w => (g w).run disk))
    cases x.run disk <;> rfl)

private theorem snap_mapM {α β : Type} {xs : List α} {f : α → Snapshot β} {disk : Files} :
    (xs.mapM f).run disk = xs.mapM fun x => (f x).run disk := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    change ((f x).run disk >>= fun r => _) = _
    congr 1
    funext y
    change ((xs.mapM f).run disk >>= fun ys => _) = _
    rw [ih]
    rfl

private theorem archive_opened {r : Reader} {path : String} {b : ByteArray} {whole : Bool} {disk : Files} {x : Input}
    (found : disk.read path = some b) (ok : (openArchive r path b whole : Snapshot Input).run disk = .ok x) :
    ∀ f ∈ x.objects, Opened disk r f := by
  unfold openArchive at ok
  obtain ⟨ms,load,ok⟩ := snap_ok.mp ok
  obtain ⟨fs,ran,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  simp only [Input.objects]
  intro f hf
  obtain ⟨m,hm,read⟩ := SystemLink.list_mapM (lift_ok.mp ran) f (by simpa using hf)
  exact ⟨m.path,_,m.data,.member found load (Array.mem_toList_iff.mp (List.mem_filter.mp hm).1) ⟨rfl,rfl⟩,read⟩

private theorem go_member {f : ObjectFile} {xs : List Input} (mem : .object f ∈ xs) : f ∈ Input.objects.go xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_right _ (ih mem)

private theorem go_objects : ∀ xs : List Input, Input.objects.go xs = xs.flatMap Input.objects
  | [] => rfl
  | x::xs => by simp only [Input.objects.go,List.flatMap_cons]; rw [go_objects xs]

mutual
private theorem input_opened {r : Reader} {disk : Files} : ∀ {a : ScriptSource.Argument} {x : Input},
    (openInput r a : Snapshot Input).run disk = .ok x → ∀ f ∈ x.objects, Opened disk r f
  | .group xs, x, ok => by
    unfold openInput at ok
    obtain ⟨ys,opened,ok⟩ := snap_ok.mp ok
    cases Except.ok.inj ok
    exact inputs_opened opened
  | .lib xs, x, ok => by
    unfold openInput at ok
    obtain ⟨ys,opened,ok⟩ := snap_ok.mp ok
    obtain ⟨fs,only,ok⟩ := snap_ok.mp ok
    cases Except.ok.inj ok
    intro f hf
    simp only [Input.objects] at hf
    rw [snap_mapM] at only
    obtain ⟨y,hy,is⟩ := SystemLink.list_mapM only f hf
    split at is
    · cases Except.ok.inj is
      exact inputs_opened opened f (go_member hy)
    · cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from is)
  | .file path mode, x, ok => by
    unfold openInput at ok
    obtain ⟨b,read,ok⟩ := snap_ok.mp ok
    have found := read_ok read
    obtain ⟨_,_,ok⟩ := snap_ok.mp ok
    split at ok
    · split at ok
      · by_cases fixed : mode.static = true
        · simp only [fixed,ite_true] at ok
          obtain ⟨_,failed,_⟩ := snap_ok.mp ok
          cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
        · simp only [fixed,Bool.false_eq_true,ite_false] at ok
          by_cases first : r.options.fixed = true
          · simp only [first,ite_true] at ok
            obtain ⟨_,failed,_⟩ := snap_ok.mp ok
            cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
          · simp only [first,Bool.false_eq_true,ite_false] at ok
            obtain ⟨_,_,ok⟩ := snap_ok.mp ok
            cases Except.ok.inj ok
            simp [Input.objects]
      · obtain ⟨g,made,ok⟩ := snap_ok.mp ok
        cases Except.ok.inj ok
        intro f hf
        cases List.mem_singleton.mp hf
        exact ⟨path,_,b,.file found,lift_ok.mp made⟩
    · split at ok
      · exact archive_opened found ok
      · cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from ok)
private theorem inputs_opened {r : Reader} {disk : Files} : ∀ {xs : List ScriptSource.Argument} {ys : List Input},
    (openInputs r xs : Snapshot (List Input)).run disk = .ok ys → ∀ f ∈ Input.objects.go ys, Opened disk r f
  | [], ys, ok => by
    unfold openInputs at ok
    cases Except.ok.inj ok
    simp [Input.objects.go]
  | x::xs, ys, ok => by
    unfold openInputs at ok
    obtain ⟨y,one,ok⟩ := snap_ok.mp ok
    obtain ⟨zs,rest,ok⟩ := snap_ok.mp ok
    cases Except.ok.inj ok
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact input_opened one f hf
    · exact inputs_opened rest f hf
end

/-- Reading an object with the options that change its names leaves its sections alone, unless
--wrap or --version-exports-section has rewritten the file first. -/
theorem Opened.edited {f : ObjectFile} {name : String} {hide : Bool} {b : ByteArray} {fin : LinkFinish.Options} {o : SystemLink.Options}
    (ok : SystemLink.Finish.edit fin o name hide b = .ok f) :
    ∃ c g, (fin.wrap.isEmpty = true → fin.exports = none → hide = false → c = b) ∧ ObjectFile.read name c = .ok g ∧ f = {SystemLink.Finish.slim fin (SystemLink.Finish.bound fin (SystemLink.Resolved.plain o g)) with withheld := hide} := by
  unfold SystemLink.Finish.edit at ok
  have last : ∀ {c}, ((fun x => {x with withheld := hide}) <$> SystemLink.Finish.slim fin <$> SystemLink.Finish.bound fin <$> SystemLink.Resolved.plain o <$> ObjectFile.read name c : CoreLink.Result ObjectFile) = .ok f →
      ∃ g, ObjectFile.read name c = .ok g ∧ f = {SystemLink.Finish.slim fin (SystemLink.Finish.bound fin (SystemLink.Resolved.plain o g)) with withheld := hide} := by
    intro c ok
    cases read : ObjectFile.read name c with
    | error => rw [read] at ok; cases ok
    | ok g =>
      rw [read] at ok
      cases Except.ok.inj ok
      exact ⟨g,rfl,rfl⟩
  dsimp only at ok
  split at ok
  · obtain ⟨_,none_,ok⟩ := CoreLink.bind_ok.mp ok
    cases none_
    split at ok
    · obtain ⟨_,same,ok⟩ := CoreLink.bind_ok.mp ok
      cases same
      obtain ⟨g,rest⟩ := last ok
      exact ⟨_,g,fun _ _ _ => rfl,rest⟩
    · rename_i special
      obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
      obtain ⟨g,rest⟩ := last ok
      exact ⟨_,g,fun _ plain _ => (special (by simp [plain])).elim,rest⟩
  · rename_i special
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    split at ok <;>
    · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
      obtain ⟨g,rest⟩ := last ok
      exact ⟨_,g,fun plain _ _ => (special (by simp [plain])).elim,rest⟩

/-- Reading an object with the options that change its names leaves its sections alone, unless
--wrap or --version-exports-section has rewritten the file first. -/
theorem Opened.reads {f : ObjectFile} {name : String} {hide : Bool} {b : ByteArray} {fin : LinkFinish.Options} {o : SystemLink.Options}
    (ok : SystemLink.Finish.edit fin o name hide b = .ok f) :
    ∃ c g, (fin.wrap.isEmpty = true → fin.exports = none → hide = false → c = b) ∧ ObjectFile.read name c = .ok g ∧ f.sections = g.sections := by
  obtain ⟨c,g,same,read,rfl⟩ := Opened.edited ok
  refine ⟨c,g,same,read,?_⟩
  unfold SystemLink.Finish.slim SystemLink.Finish.bound SystemLink.Resolved.plain
  split <;> split <;> split <;> rfl

/-- The object with the note about the package has no relocations. -/
private theorem package_bare {m : SystemLink.Machine} {text : ByteArray} {f : ObjectFile} (mem : f ∈ (package m text).objects) :
    ∀ c ∈ f.sections, c.relocs = #[] := by
  unfold package at mem
  simp only [Input.objects,List.mem_singleton] at mem
  subst mem
  intro c hc
  simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- The libraries behind others have no objects. -/
theorem copied_bare {paths : List String} {o : SystemLink.Options} {inputs xs : List Input} {more : List SystemLink.SharedFile}
    (ok : copied paths o inputs more = .ok xs) {x : Input} (mem : x ∈ xs) {f : ObjectFile} : f ∉ x.objects := by
  intro hf
  unfold copied at ok
  split at ok
  · cases ok
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases hf
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    obtain ⟨_,_,same⟩ := List.mem_filterMap.mp mem
    split at same
    · cases same; cases hf
    · split at same <;> cases same
      cases hf

/-- The names between the inputs are no files. -/
theorem between_objects (places : List (String × Nat)) : ∀ (i : Nat) (xs : List Input), (between places i xs).flatMap Input.objects = xs.flatMap Input.objects := by
  have none_ : ∀ ps : List (String × Nat), (ps.map (Input.asks ·.1)).flatMap Input.objects = [] := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl
  intro i xs
  induction xs generalizing i with
  | nil => exact none_ _
  | cons x xs ih => rw [between,List.flatMap_append,none_,List.nil_append,List.flatMap_cons,List.flatMap_cons,ih]

theorem within_objects (places : List (String × Nat)) (x : Input) : (within places x).objects = x.objects := by
  cases x with
  | group items => simp only [within,Input.objects,go_objects,between_objects]
  | _ => rfl

/-- With --wrap, LLD's order picks some of the objects. -/
theorem picked_objects (chosen : List Nat) (inputs : List Input) :
    ∀ f ∈ (SystemLink.Lazy.picked chosen inputs).flatMap Input.objects, f ∈ inputs.flatMap Input.objects := by
  intro f hf
  obtain ⟨x,hx,hf⟩ := List.mem_flatMap.mp hf
  have flat : ∀ y ∈ inputs.flatMap SystemLink.Lazy.flatten, ∀ g ∈ y.objects, g ∈ inputs.flatMap Input.objects := fun y hy g hg => by
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp hy
    exact List.mem_flatMap.mpr ⟨z,hz,SystemLink.Lazy.flatten_objects z ▸ (List.mem_flatMap.mpr ⟨y,hy,hg⟩)⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨n,_,at_⟩ := List.mem_filterMap.mp hx
    obtain ⟨y,hy,one⟩ := List.mem_flatMap.mp (List.mem_of_getElem? at_)
    refine flat y hy f ?_
    cases y with
    | object g => rw [List.mem_singleton.mp one] at hf; exact hf
    | archive ms whole =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp one
      have : f = g := by simpa [Input.objects] using hf
      exact this ▸ hg
    | _ => cases one
  · obtain ⟨hx,lib⟩ := List.mem_filter.mp hx
    cases x with
    | shared => cases hf
    | _ => cases lib

theorem marked_objects (v : LinkReference.Dynamic.VersionScript) (inputs : List Input) :
    (SystemLink.Lazy.marked v inputs).flatMap Input.objects = inputs.flatMap Input.objects := by
  unfold SystemLink.Lazy.marked
  dsimp only
  split
  · rfl
  · rw [List.flatMap_map]
    congr 1
    funext x
    cases x <;> rfl

/-- How a command reads its objects. LLD passes over the names of --wrap that no file has, and decides which of the others are weak. -/
def Reads (j : Command.Job) (r : Reader) : Prop :=
  ∃ names, (∀ n ∈ names, n ∈ j.finish.wrap) ∧ r.finish = {j.finish with wrap := names, wrapBinds := r.finish.wrapBinds}

theorem gathered_objects {j : Command.Job} {disk : Files} {src : ScriptSource.State} {o : SystemLink.Options} {inputs : List Input}
    (ok : (gathered j src o : Snapshot _).run disk = .ok inputs) :
    ∃ r files, Reads j r ∧ (openInputs r src.files : Snapshot _).run disk = .ok files ∧
      ∀ f ∈ inputs.flatMap Input.objects, f ∈ files.flatMap Input.objects := by
  unfold gathered at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := snap_ok.mp ok
    obtain ⟨_,_,ok⟩ := snap_ok.mp ok
    obtain ⟨files,opened,ok⟩ := snap_ok.mp ok
    cases ok
    exact ⟨_,files,⟨_,fun n hn => (List.mem_filter.mp hn).1,rfl⟩,opened,fun f hf => picked_objects _ _ f (marked_objects _ _ ▸ hf)⟩
  obtain ⟨files,opened,ok⟩ := snap_ok.mp ok
  refine ⟨_,files,⟨j.finish.wrap,fun _ h => h,rfl⟩,opened,?_⟩
  split at ok
  · obtain ⟨_,_,ok⟩ := snap_ok.mp ok
    cases ok
    exact fun f hf => picked_objects _ _ f (marked_objects _ _ ▸ hf)
  suffices same : inputs.flatMap Input.objects = files.flatMap Input.objects from fun f hf => same ▸ hf
  unfold asking at ok
  split at ok
  · cases ok; rfl
  · obtain ⟨_,_,ok⟩ := snap_ok.mp ok
    cases ok
    rw [between_objects,List.flatMap_map]
    simp only [within_objects]
    rw [← List.flatMap_map (f := Prod.fst) (g := Input.objects),List.zipIdx_map_fst]

/-- The objects among the inputs of a command come from the disk. The linker itself only adds the object with the note
about the package, for --package-metadata. They are read before --version-exports-section changes the options. -/
theorem opened_inputs {j : Command.Job} {disk : Files} {src : ScriptSource.State} {o : SystemLink.Options} {inputs : List Input}
    (ok : (System.opened j : Snapshot _).run disk = .ok (src,o,inputs)) :
    ∃ r, Reads j r ∧ ∀ f ∈ inputs.flatMap Input.objects, Opened disk r f ∨ ∃ m text, f ∈ (package m text).objects := by
  unfold System.opened at ok
  obtain ⟨⟨src,text⟩,_,first⟩ := snap_ok.mp ok
  obtain ⟨m,_,first⟩ := snap_ok.mp first
  obtain ⟨o,_,first⟩ := snap_ok.mp first
  obtain ⟨inputs,opened,first⟩ := snap_ok.mp first
  by_cases none_ : inputs.isEmpty = true
  · simp only [none_,ite_true] at first
    obtain ⟨_,failed,_⟩ := snap_ok.mp first
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  · simp only [none_,Bool.false_eq_true,ite_false] at first
    obtain ⟨more,_,first⟩ := snap_ok.mp first
    obtain ⟨_,libs,first⟩ := snap_ok.mp first
    obtain ⟨_,_,first⟩ := snap_ok.mp first
    cases Except.ok.inj first
    obtain ⟨r,files,reads,opened,same⟩ := gathered_objects opened
    refine ⟨r,reads,fun f hf => ?_⟩
    rcases List.mem_append.mp (List.flatMap_append ▸ hf) with hf | hf
    case inr =>
      obtain ⟨_,mem,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨text,_,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
      exact .inr ⟨_,text,hf⟩
    -- The libraries behind others have no objects.
    refine .inl (inputs_opened opened f ?_)
    rw [go_objects]
    rw [SystemLink.Input.placeAll_objects] at hf
    rcases List.mem_append.mp (List.flatMap_append ▸ hf) with hf | hf
    · exact same f hf
    · obtain ⟨_,mem,hf⟩ := List.mem_flatMap.mp hf
      exact (copied_bare (lift_ok.mp libs) mem hf).elim

/-- The inputs of a planned image, unless identical code folding has rewritten them. The linker itself only adds an
object without relocations, for --package-metadata. -/
theorem plan_inputs {j : Command.Job} {disk : Files} {x : SystemLink.Image} {stage : LinkFinish.Stage} {notes : Command.Notes}
    (ok : (plan j : Snapshot _).run disk = .ok (x,stage,notes)) (whole : j.finish.icf = none) :
    ∃ r own inputs, Reads j r ∧ SystemLink.prepare own inputs = .ok x ∧
      ∀ f ∈ inputs.flatMap Input.objects, Opened disk r f ∨ ∀ c ∈ f.sections, c.relocs = #[] := by
  unfold plan at ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨⟨_,chosen,_⟩,first,ok⟩ := snap_ok.mp ok
  have ok := lift_ok.mp ok
  simp only [whole] at ok
  obtain ⟨⟨_,_⟩,same,ok⟩ := CoreLink.bind_ok.mp ok
  cases same
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨y,made,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  have : y = x := by
    dsimp only at ok
    split at ok
    all_goals
      obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
      cases ok; rfl
  subst this
  obtain ⟨read,reads,opened⟩ := opened_inputs first
  exact ⟨read,_,_,reads,made,fun f hf => (opened f hf).imp_right fun ⟨_,_,mem⟩ => package_bare mem⟩

/-- A relocation of a section as the disk has it: a row of a relocation table in an object. -/
structure Relocation (disk : Files) (r : Reader) (q : SystemLink.Reloc) where
  name : String
  hide : Bool
  stored : ByteArray
  there : OnDisk disk name stored
  /-- The bytes that the linker reads. Only --wrap and --version-exports-section change them. -/
  file : ByteArray
  same : r.finish.wrap.isEmpty = true → r.finish.exports = none → hide = false → file = stored
  object : ObjectFile
  info : Relr.Elf.Objects.FileInfo
  reads : SystemLink.Reads name file info object
  /-- The section that the relocation belongs to. -/
  owner : SystemLink.Contribution
  listed : owner ∈ object.sections
  mem : q ∈ owner.relocs
  tables : Array Relr.Elf.Objects.Section
  of : ∀ t ∈ tables, t ∈ info.sections ∧ t.info = owner.index
  row : SystemLink.InTables object.machine file info tables q

/-- Each relocation that a section of the plan uses is one that the command read from the disk. The
link only moved it, together with its unwind record or its entry in an old table of constructors. -/
theorem uses_disk {j : Command.Job} {disk : Files} {x : SystemLink.Image} {stage : LinkFinish.Stage} {notes : Command.Notes}
    (ok : (plan j : Snapshot _).run disk = .ok (x,stage,notes)) (whole : j.finish.icf = none)
    (machine : x.plan.options.machine = .x86) (dynamic : x.plan.options.alone = false) (keeps : x.plan.link.sheds x.plan.options = false) :
    x.plan.Traced x.plan ∧ ∃ read, Reads j read ∧ ∀ {i r rule k}, x.plan.Uses i r rule k → ∃ q : SystemLink.Reloc, q.Moved r ∧ Nonempty (Relocation disk read q) := by
  obtain ⟨o,_,inputs,reads,made,opened⟩ := plan_inputs ok whole
  refine ⟨SystemLink.prepare_traced made,o,reads,fun {i r rule k} uses => ?_⟩
  obtain ⟨a,at_,mem,_⟩ := uses.listed
  obtain ⟨h⟩ := SystemLink.prepare_rooted made machine dynamic keeps a (Array.mem_of_getElem? at_)
  obtain ⟨from_⟩ := h.from_ mem
  obtain ⟨g,hg,_,sections,_⟩ := h.comes.same h.listed from_.mem
  refine ⟨from_.before,from_.moved,?_⟩
  rcases opened g hg with ⟨name,hide,b,there,read⟩ | bare
  case inr =>
    have := from_.mem
    rw [bare _ (sections ▸ h.listed)] at this
    simp at this
  obtain ⟨c,raw,same,read,eq⟩ := Opened.reads read
  obtain ⟨info,reads⟩ := SystemLink.ObjectFile.read_reads read
  have listed : h.section_ ∈ raw.sections := eq ▸ sections ▸ h.listed
  obtain ⟨n,at_⟩ := Array.mem_iff_getElem?.mp listed
  obtain ⟨t,_,stored⟩ := reads.sections.2 n _ at_
  exact ⟨⟨name,hide,b,there,c,same,raw,info,reads,h.section_,listed,from_.mem,_,
    fun u hu => stored.index ▸ SystemLink.tables_listed hu,stored.relocs _ from_.mem⟩⟩

end LinkReference.System
