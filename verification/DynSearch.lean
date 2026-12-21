import DynObject

/-! Name and path search for a fresh loader namespace. The caller captures
a finite filesystem view including aliases and load biases. Each record
represents one physical (device, inode), possibly with multiple paths. -/
namespace Relr.Dynamic.Search

abbrev Paths := List NameBytes

def ascii (s : String) : NameBytes := s.toUTF8.data.toList.map UInt8.toNat

structure Entry where
  key : Nat × Nat
  paths : Paths
  src : Source

structure Space where
  files : List Entry
  cwd : NameBytes
  environment : Paths := []
  cache : List (NameBytes × NameBytes) := []
  defaults : Paths := []
  hwcaps : Paths := []
  lib : NameBytes := ascii "lib64"
  platform : NameBytes := ascii "x86_64"

def Space.coherent (s : Space) : Bool :=
  decide (s.files.map Entry.key).Nodup &&
  decide (s.files.flatMap Entry.paths).Nodup &&
  s.cwd.head? == some 47

def joinDir (base name : NameBytes) : NameBytes :=
  if base.getLast? == some 47 then base ++ name else base ++ 47 :: name

def absolute (s : Space) (name : NameBytes) : NameBytes :=
  if name.head? == some 47 then name else joinDir s.cwd name

def origin (path : NameBytes) : NameBytes :=
  let parent := ((path.reverse.dropWhile (· != 47)).drop 1).reverse
  if parent.isEmpty then [47] else parent

private def tokenChar (x : Nat) : Bool :=
  (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122) || (48 ≤ x && x ≤ 57) || x == 95

/-- Single pass so a dollar in an expanded directory is literal. -/
private def expandAux (s : Space) (dir : NameBytes) : Nat → NameBytes → Except String NameBytes
  | _, [] => pure []
  | 0, _ :: _ => throw "dynamic string expansion exhausted"
  | n+1, 36 :: rest => do
    let table := [("ORIGIN",dir),("LIB",s.lib),("PLATFORM",s.platform)].flatMap fun (k,v) =>
      [(ascii ("{" ++ k ++ "}"),v),(ascii k,v)]
    let some (key,value) := table.find? (fun (k,_) => k.isPrefixOf rest &&
      (k.getLast? == some 125 || !((rest.drop k.length).head?.any tokenChar)))
      | throw "unsupported dynamic token"
    return value ++ (← expandAux s dir n (rest.drop key.length))
  | n+1, x :: xs => return x :: (← expandAux s dir n xs)

def expand (s : Space) (path name : NameBytes) : Except String NameBytes :=
  expandAux s (origin path) name.length name

private def dirs : NameBytes → Paths
  | [] => [[]]
  | 58 :: xs => [] :: dirs xs
  | x :: xs => match dirs xs with
    | [] => [[x]]
    | y :: ys => (x::y) :: ys

def rawTag (e : Entry) (d : DynDir) (tag : Nat) : Except String (Option NameBytes) :=
  (d.ts.lookup tag).mapM (Dir.nameAt e.src.bytes d.strs)

theorem rawTag_sound {e : Entry} {d : DynDir} {tag : Nat} {name : NameBytes}
    (ok : rawTag e d tag = .ok (some name)) :
    ∃ idx, d.ts.lookup tag = some idx ∧ Dir.StringAt e.src.bytes d.strs idx name := by
  unfold rawTag at ok
  cases h : d.ts.lookup tag with
  | none => rw [h] at ok; cases ok
  | some idx =>
    rw [h] at ok
    cases r : Dir.nameAt e.src.bytes d.strs idx with
    | error why => simp [Option.mapM, r] at ok; cases ok
    | ok xs =>
      simp [Option.mapM,r] at ok
      cases ok
      exact ⟨idx,rfl,Dir.name_sound r⟩

def expandDirs (s : Space) (p name : NameBytes) : Except String Paths :=
  (dirs name).mapM fun part => do
    let x ← expand s p part
    return if x.isEmpty then s.cwd else absolute s x

def tagged (s : Space) (e : Entry) (p : NameBytes) (d : DynDir) (tag : Nat) :
    Except String (Option Paths) := do
  let raw ← rawTag e d tag
  raw.mapM (expandDirs s p)

structure Opened where
  file : Entry
  path : NameBytes
  dir : DynDir
  inherited : Paths
  rpath : Option Paths
  runpath : Option Paths
  parsed : file.src.header (some path) = .ok dir

def openFile (s : Space) (e : Entry) (p : NameBytes) (ancestors : Paths) :
    Except String Opened := do
  match h : e.src.header (some p) with
  | .error why => throw why
  | .ok d =>
    let r ← tagged s e p d 15
    let run ← tagged s e p d 29
    return ⟨e,p,d,ancestors,r,run,h⟩

theorem open_sound {s : Space} {e : Entry} {p : NameBytes} {parents : Paths} {o : Opened}
    (ok : openFile s e p parents = .ok o) :
    o.file = e ∧ o.path = p ∧ o.inherited = parents ∧ HeaderSound e.src (some p) o.dir ∧
    tagged s e p o.dir 15 = .ok o.rpath ∧ tagged s e p o.dir 29 = .ok o.runpath := by
  unfold openFile at ok
  split at ok
  · cases ok
  rename_i d hd
  cases r : tagged s e p d 15 <;> rw [r] at ok
  · cases ok
  cases run : tagged s e p d 29 <;> rw [run] at ok
  · cases ok
  cases ok
  exact ⟨rfl,rfl,rfl,header_sound hd,r,run⟩

/-- DT_RUNPATH suppresses that object's DT_RPATH and applies only on
direct edges. A child can still inherit the grandparent's DT_RPATH. -/
def Opened.chain (o : Opened) : Paths :=
  if o.runpath.isSome then o.inherited else o.rpath.getD [] ++ o.inherited

def filesIn (s : Space) (needed : NameBytes) (ds : Paths) : Paths :=
  ds.flatMap fun d =>
    (s.hwcaps.map fun h => joinDir (joinDir d h) needed) ++ [joinDir d needed]

def candidates (s : Space) (o : Opened) (needed : NameBytes) : Paths :=
  let files := filesIn s needed
  if needed.contains 47 then [absolute s needed]
  else
    let early := if o.runpath.isSome then [] else o.chain
    files (early ++ s.environment ++ o.runpath.getD []) ++
      (s.cache.lookup needed).toList ++ files s.defaults

def existsAt (s : Space) (p : NameBytes) : Bool :=
  s.files.any (fun e => e.paths.contains p)

def FirstPath (s : Space) (paths : Paths) (p : NameBytes) (e : Entry) : Prop :=
  e ∈ s.files ∧ p ∈ e.paths ∧ ∃ pre post, paths = pre ++ p :: post ∧
    ∀ x ∈ pre, ∀ f ∈ s.files, x ∉ f.paths

def locate (s : Space) (paths : Paths) : Option (NameBytes × Entry) := do
  let p ← paths.find? (existsAt s)
  let e ← s.files.find? fun f => f.paths.contains p
  return (p,e)

theorem locate_sound {s : Space} {paths : Paths} {p : NameBytes} {e : Entry}
    (ok : locate s paths = some (p,e)) : FirstPath s paths p e := by
  unfold locate at ok
  cases hit : paths.find? (existsAt s) with
  | none => rw [hit] at ok; cases ok
  | some x =>
    rw [hit] at ok
    cases found : s.files.find? (fun f => f.paths.contains x) with
    | none => simp only [Option.bind_eq_bind, Option.bind_some,found] at ok; cases ok
    | some f =>
      simp only [Option.bind_eq_bind, Option.bind_some,found] at ok
      cases ok
      obtain ⟨_,pre,post,eq,miss⟩ := List.find?_eq_some_iff_append.mp hit
      refine ⟨List.mem_of_find?_eq_some found,by simpa using List.find?_some found,pre,post,eq,?_⟩
      intro y hy g hg hm
      have a := miss y hy
      have b : existsAt s y := List.any_eq_true.mpr ⟨g,hg,by simpa⟩
      simp [b] at a

theorem locate_missing (s : Space) (paths : Paths) :
    locate s paths = none ↔ ∀ x ∈ paths, ∀ e ∈ s.files, x ∉ e.paths := by
  unfold locate
  cases h : paths.find? (existsAt s) with
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_none, true_iff]
    simpa [existsAt,List.any_eq_true] using List.find?_eq_none.mp h
  | some x =>
    have ok := List.find?_some h
    obtain ⟨f,hf,yes⟩ := List.any_eq_true.mp ok
    cases found : s.files.find? fun e => e.paths.contains x with
    | none => exact False.elim ((List.find?_eq_none.mp found) f hf yes)
    | some e =>
      simp only [Option.bind_eq_bind, Option.bind_some,found]
      simp
      exact ⟨x,List.mem_of_find?_eq_some h,f,hf,by simpa using yes⟩

/-- Aliases become visible as the namespace learns each pathname or
dependency spelling. A file keeps the RPATH ancestry of its first load. -/
structure State where
  loaded : List Opened
  aliases : List (NameBytes × (Nat × Nat))

def hasName (st : State) (n : NameBytes) (o : Opened) : Bool :=
  n == o.dir.soname || st.aliases.contains (n,o.file.key)

def State.remember (st : State) (n p : NameBytes) (e : Entry) : State :=
  {st with aliases := (n,e.key) :: (p,e.key) :: st.aliases}

def State.add (st : State) (o : Opened) : State := {st with loaded := st.loaded ++ [o]}

def Prior (st : State) (n : NameBytes) (o : Opened) : Prop :=
  hasName st n o ∧ ∃ pre post, st.loaded = pre ++ o :: post ∧
    ∀ f ∈ pre, (!hasName st n f) = true

def Absent (st : State) (n : NameBytes) := ∀ o ∈ st.loaded, ¬ hasName st n o

inductive Choice (s : Space) (owner : Opened) (st : State) (n : NameBytes) :
    NameBytes → State → Prop
  | prior {o} (already : Prior st n o) : Choice s owner st n o.dir.soname st
  | alias {p e o} (newName : Absent st n)
      (hit : FirstPath s (candidates s owner n) p e)
      (same : o ∈ st.loaded) (identity : o.file.key = e.key) :
      Choice s owner st n o.dir.soname (st.remember n p e)
  | install {p e o} (newName : Absent st n)
      (hit : FirstPath s (candidates s owner n) p e)
      (fresh : ∀ f ∈ st.loaded, f.file.key ≠ e.key)
      (decoded : openFile s e p owner.chain = .ok o) :
      Choice s owner st n o.dir.soname ((st.remember n p e).add o)

structure Decision (s : Space) (owner : Opened) (st : State) (n : NameBytes) where
  name : NameBytes
  after : State
  selected : Choice s owner st n name after

def choose (s : Space) (o : Opened) (st : State) (n : NameBytes) :
    Except String (Decision s o st n) := do
  match hx : st.loaded.find? (hasName st n) with
  | some f => return ⟨_,_,.prior (List.find?_eq_some_iff_append.mp hx)⟩
  | none =>
    have miss : Absent st n := List.find?_eq_none.mp hx
    match hr : locate s (candidates s o n) with
    | none => throw "missing needed path"
    | some (p,e) =>
      match hi : st.loaded.find? (fun f => f.file.key == e.key) with
      | some f =>
        return ⟨_,_,.alias miss (locate_sound hr) (List.mem_of_find?_eq_some hi)
          (by have same := List.find?_some hi; exact eq_of_beq same)⟩
      | none =>
        match hd : openFile s e p o.chain with
        | .error why => throw why
        | .ok f =>
          have fresh : ∀ x ∈ st.loaded, x.file.key ≠ e.key := by
            simpa using List.find?_eq_none.mp hi
          return ⟨_,_,.install miss (locate_sound hr) fresh hd⟩

/-- Each original spelling is expanded at the requesting object. The
next search must see the namespace changes of the preceding one. -/
inductive Batch (s : Space) (o : Opened) : State → Paths → Paths → State → Prop
  | empty {st} : Batch s o st [] [] st
  | cons {st mid last x n xs y ys}
      (expanded : expand s o.path x = .ok n) (choice : Choice s o st n y mid)
      (tail : Batch s o mid xs ys last) : Batch s o st (x::xs) (y::ys) last

theorem batch_exact {s : Space} {o : Opened} {st last : State} {xs ys : Paths}
    (b : Batch s o st xs ys last) :
    xs.length = ys.length ∧ ∀ (i : Nat) x, xs[i]? = some x →
      ∃ n y before after, expand s o.path x = .ok n ∧ ys[i]? = some y ∧
        Choice s o before n y after := by
  induction b with
  | empty => simp
  | cons e ch _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro i x h
    cases i with
    | zero =>
      simp at h
      subst x
      simp only [List.getElem?_cons_zero]
      exact ⟨_,_,_,_,e,rfl,ch⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih.2 i x h

structure Edges (s : Space) (owner : Opened) (st : State) (xs : Paths) where
  ys : Paths
  last : State
  trace : Batch s owner st xs ys last

def bindAll (s : Space) (o : Opened) (st : State) : (xs : Paths) →
    Except String (Edges s o st xs)
  | [] => return ⟨[],st,.empty⟩
  | x::xs => do
    match he : expand s o.path x with
    | .error why => throw why
    | .ok n =>
      let dec ← choose s o st n
      let tail ← bindAll s o dec.after xs
      return ⟨dec.name :: tail.ys,tail.last,.cons he dec.selected tail.trace⟩

abbrev Rewrites := List (NameBytes × Paths)

inductive History (s : Space) : Nat → State → Rewrites → State → Prop
  | done {i st} (finished : st.loaded.length = i) : History s i st [] st
  | step {i st mid last o ys rest}
      (parent : st.loaded[i]? = some o)
      (edges : Batch s o st o.dir.needed ys mid)
      (more : History s (i+1) mid rest last) :
      History s i st ((o.dir.soname,ys)::rest) last

structure Walk (s : Space) (i : Nat) (st : State) where
  rewrites : Rewrites
  last : State
  trace : History s i st rewrites last

def walk (s : Space) : Nat → (i : Nat) → (st : State) → Except String (Walk s i st)
  | 0, _, _ => throw "too many loaded objects"
  | fuel+1, i, st => do
    match h : st.loaded[i]? with
    | none =>
      if finished : st.loaded.length = i then return ⟨[],st,.done finished⟩
      else throw "invalid dependency queue"
    | some o =>
      let edges ← bindAll s o st o.dir.needed
      let tail ← walk s fuel (i+1) edges.last
      return ⟨(o.dir.soname,edges.ys) :: tail.rewrites,tail.last,.step h edges.trace tail.trace⟩

variable {s : Space} {o : Opened} {st last : State} {xs ys : Paths}

private theorem Choice.extendsQueue {n y : NameBytes} (ch : Choice s o st n y last) :
    st.loaded <+: last.loaded ∧ ∃ f ∈ last.loaded, f.dir.soname = y := by
  cases ch with
  | prior hit =>
    obtain ⟨_,pre,post,eq,_⟩ := hit
    exact ⟨by simp,_,List.mem_iff_append.mpr ⟨pre,post,eq⟩,rfl⟩
  | alias _ _ member _ => exact ⟨by simp [State.remember],_,member,rfl⟩
  | install _ _ _ _ => exact ⟨List.prefix_append _ _,_,List.mem_append_right _ (by simp),rfl⟩

theorem Batch.extendsQueue (b : Batch s o st xs ys last) :
    st.loaded <+: last.loaded ∧ ∀ y ∈ ys, ∃ f ∈ last.loaded, f.dir.soname = y := by
  induction b with
  | empty => simp
  | cons _ ch _ ih =>
    obtain ⟨pre,f,hf,eq⟩ := ch.extendsQueue
    refine ⟨pre.trans ih.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨f,ih.1.subset hf,eq.trans h.symm⟩
    · exact ih.2 y h

variable {i : Nat} {rw : Rewrites}

theorem History.rows (h : History s i st rw last) :
    st.loaded <+: last.loaded ∧ last.loaded.length = i + rw.length ∧
    ∀ name row, (name,row) ∈ rw →
      ∃ owner ∈ last.loaded, owner.dir.soname = name ∧
        ∃ before after, Batch s owner before owner.dir.needed row after ∧
          after.loaded <+: last.loaded := by
  induction h with
  | done length => simp [length]
  | step parent edges _ ih =>
    have pre := edges.extendsQueue.1.trans ih.1
    refine ⟨pre,by rw [ih.2.1,List.length_cons]; omega,?_⟩
    intro name row hr
    rcases List.mem_cons.mp hr with same | old
    · cases same
      exact ⟨_,pre.subset (List.mem_iff_getElem?.mpr ⟨_,parent⟩),rfl,_,_,edges,ih.1⟩
    · exact ih.2.2 _ _ old

/-- For every replacement, recover a decoded parent, the original
DT_NEEDED spelling, the chosen file, and the ordered first-hit evidence. -/
theorem rewrite_sound (h : History s i st rw last)
    {name : NameBytes} {row : Paths} (member : (name,row) ∈ rw)
    {j : Nat} {target : NameBytes} (atSlot : row[j]? = some target) :
    ∃ owner ∈ last.loaded, owner.dir.soname = name ∧
      (∃ dep ∈ last.loaded, dep.dir.soname = target) ∧
      ∃ x n before after, owner.dir.needed[j]? = some x ∧ expand s owner.path x = .ok n ∧
        Choice s owner before n target after := by
  obtain ⟨owner,known,named,a,b,batch,pre⟩ := h.rows.2.2 _ _ member
  obtain ⟨len,all⟩ := batch_exact batch
  obtain ⟨f,hf,eq⟩ := batch.extendsQueue.2 _ (List.mem_iff_getElem?.mpr ⟨_,atSlot⟩)
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp atSlot
  have inParent : j < owner.dir.needed.length := by rw [len]; exact inside
  obtain ⟨n,y,before,after,ex,hy,ch⟩ := all _ _ (List.getElem?_eq_getElem inParent)
  rw [atSlot] at hy
  cases hy
  exact ⟨owner,known,named,⟨f,pre.subset hf,eq⟩,_,n,before,after,
    List.getElem?_eq_getElem inParent,ex,ch⟩

def start (o : Opened) : State := ⟨[o],[(o.path,o.file.key)]⟩

structure Plan (s : Space) (root : NameBytes) where
  coherent : s.coherent
  entry : Opened
  rootHit : FirstPath s [absolute s root] entry.path entry.file
  rootRead : openFile s entry.file entry.path [] = .ok entry
  run : Walk s 0 (start entry)
  distinct : (run.last.loaded.map fun f => f.file.key).Nodup

def select (s : Space) (root : NameBytes) : Except String (Plan s root) := do
  if valid : s.coherent then
    match h : locate s [absolute s root] with
    | none => throw "missing root file"
    | some (p,e) =>
      match hd : openFile s e p [] with
      | .error why => throw why
      | .ok main =>
        let run ← walk s (s.files.length+1) 0 (start main)
        if distinct : (run.last.loaded.map fun f => f.file.key).Nodup then
          have eq := open_sound hd
          return ⟨valid,main,by rw [eq.1,eq.2.1]; exact locate_sound h,
            by rw [eq.1,eq.2.1]; exact hd,run,distinct⟩
        else throw "repeated physical file"
  else throw "ambiguous paths or file identities"

/-- Every physical entry in the finished queue comes from this namespace.
Both path tags are recomputed at its first filename, including fallback
identity for objects without DT_SONAME. -/
def Resident (s : Space) (o : Opened) : Prop :=
  o.file ∈ s.files ∧ o.path ∈ o.file.paths ∧
  HeaderSound o.file.src (some o.path) o.dir ∧
  tagged s o.file o.path o.dir 15 = .ok o.rpath ∧
  tagged s o.file o.path o.dir 29 = .ok o.runpath

private theorem resident_file {p : NameBytes} {e : Entry} {parents : Paths}
    (hit : FirstPath s xs p e) (read : openFile s e p parents = .ok o) : Resident s o := by
  have ok := open_sound read
  unfold Resident
  rw [ok.1,ok.2.1]
  exact ⟨hit.1,hit.2.1,ok.2.2.2⟩

private theorem Batch.preserve (b : Batch s o st xs ys last)
    (before : ∀ f ∈ st.loaded, Resident s f) : ∀ f ∈ last.loaded, Resident s f := by
  induction b with
  | empty => exact before
  | cons _ ch _ ih =>
    apply ih
    cases ch with
    | prior _ => exact before
    | alias _ _ _ _ => exact before
    | install _ hit _ read =>
      intro f hf
      rcases List.mem_append.mp hf with hw | hw
      · exact before f hw
      · rw [List.mem_singleton.mp hw]
        exact resident_file hit read

private theorem History.preserve (h : History s i st rw last)
    (before : ∀ f ∈ st.loaded, Resident s f) : ∀ f ∈ last.loaded, Resident s f := by
  induction h with
  | done _ => exact before
  | step _ edges _ ih => exact ih (edges.preserve before)

theorem loaded_sound {root : NameBytes} (a : Plan s root) :
    (a.run.last.loaded.map fun o => o.file.key).Nodup ∧
    ∀ f ∈ a.run.last.loaded, Resident s f := by
  refine ⟨a.distinct,a.run.trace.preserve ?_⟩
  intro f hf
  have eq : f = a.entry := List.mem_singleton.mp hf
  rw [eq]
  exact resident_file a.rootHit a.rootRead

#guard origin (ascii "/a/b/lib.so") == ascii "/a/b"
#guard origin (ascii "/lib.so") == ascii "/"
#guard (expand ⟨[],[47],[],[],[],[],ascii "lib64",ascii "x86_64"⟩
    (ascii "/bin/main") (ascii "$ORIGIN/${LIB}/$PLATFORM")).toOption ==
    some (ascii "/bin/lib64/x86_64")

end Relr.Dynamic.Search
