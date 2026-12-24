import SystemLinkNames
import SystemLinkMemoryProofs
import LinkReferenceDynamicHashProofs
import LinkReferenceDynamicPathProofs
import LinkReferencePropertyAudit
import LinkReferencePropertyProofs
import DynLifecycle

/-! What the dynamic section of a planned file tells the loader: the functions that run at startup
and exit, the directories to search, the hash tables and the packed relocations. -/
namespace SystemLink
open Std Relr.Dynamic Relr.Elf Relr.Mapping
open Relr.Store (File)

/-- The address of a function that a tag names. A library's function is not the file's own. -/
def Image.routine (x : Image) (name : String) : Option Nat :=
  (x.plan.link.source.index[name]?).bind fun k => match x.plan.place k with
    | .missing | .shared .. => none
    | _ => some (x.defined k)

/-- Each array of functions, with its two tags. -/
def arrays : List (String × Nat × Nat) := [(".preinit_array",32,33),(".init_array",25,27),(".fini_array",26,28)]

/-- The words of an array in memory. -/
def Image.wordsOf (x : Image) (memory : File) (name : String) : List Nat :=
  if x.layout.has name then (List.range (x.layout.size name/8)).map fun i => peek 8 memory (x.layout.addr name+8*i) else []

/-- The places of input fields that hold a whole address. -/
def Image.pointers (x : Image) : HashSet Nat :=
  x.fields.foldl (fun s f => if f.rule.pointer x.machine.word then s.insert f.addr else s) {}

/-- The places that the packed table describes. -/
def Image.packedSites (x : Image) : List Nat :=
  ((x.entries.filter x.packed).map (·.site)).toList.mergeSort

/-- What the reader finds in the dynamic section. -/
structure Directory (x : Image) (o : Dso) : Prop where
  arrays : ∀ a ∈ arrays, let here := x.layout.has a.1
    o.dir.ts.lookup a.2.1 = (if here then some (x.layout.addr a.1) else none) ∧
      o.dir.ts.lookup a.2.2 = (if here then some (x.layout.size a.1) else none) ∧
      (here = true → x.layout.size a.1 % 8 = 0 ∧ (mapRange o.dir.ss o.src.bytes.size (x.layout.addr a.1) (x.layout.size a.1)).isSome = true)
  /-- Every word of an array comes from a pointer in an input. -/
  functions : (SystemLink.arrays.all fun a => !x.layout.has a.1 ||
    (List.range (x.layout.size a.1/8)).all fun i => x.pointers.contains (x.layout.addr a.1+8*i)) = true
  init : o.dir.ts.lookup 12 = x.routine x.plan.options.init
  fini : o.dir.ts.lookup 13 = x.routine x.plan.options.fini
  /-- Only one of DT_RUNPATH and DT_RPATH holds the directories. -/
  path : (o.dir.ts.lookup (if x.plan.options.newTags then 15 else 29)) = none ∧
    ((o.dir.ts.lookup (if x.plan.options.newTags then 29 else 15)).mapM (Dir.nameAt o.src.bytes o.dir.strs)).toOption =
      some (if x.plan.options.runpaths.isEmpty then none else some (letters (":".intercalate x.plan.options.runpaths)))
  sysv : o.dir.ts.lookup 4 = if x.layout.has ".hash" then some (x.layout.addr ".hash") else none
  gnu : o.dir.ts.lookup 0x6ffffef5 = if x.layout.has ".gnu.hash" then some (x.layout.addr ".gnu.hash") else none
  /-- Lookup finds exactly the rows that the file defines. -/
  found : publicIndices o.symbols = (List.range x.tables.rows.size).filter fun i => x.tables.rows[i]!.defined
  packed : x.compact.length ≤ x.packedSites.length ∧
    if x.compact.isEmpty then x.packedSites = [] ∧ o.dir.ts.lookup 36 = none ∧ o.dir.ts.lookup 35 = none ∧ o.dir.ts.lookup 37 = none
    else
      let n := 8*x.compact.length
      o.dir.ts.lookup 36 = some (x.layout.addr ".relr.dyn") ∧ o.dir.ts.lookup 35 = some n ∧ o.dir.ts.lookup 37 = some 8 ∧
      ∃ p ∈ mapRange o.dir.ss o.src.bytes.size (x.layout.addr ".relr.dyn") n,
        Relr.readIncremental (Relr.Store.read (bytes o.src.bytes) p n) = some x.packedSites
  /-- An older libc, which would ignore the packed table, refuses the file. -/
  capable : packs x.plan = true → ∀ l ∈ x.plan.link.source.libraries.toList, l.versions.contains "GLIBC_ABI_DT_RELR" = true →
    (letters l.soname,letters "GLIBC_ABI_DT_RELR") ∈ o.vers.requirements
  /-- Whether the loader binds every function at the start is what the command says. -/
  mode : Lazy.eager ⟨false,false,true⟩ o.dir.ts = x.plan.options.now
  /-- Row `n` of the table for the PLT is about entry `n`, whose code passes this number to the loader. -/
  late : x.machine = .x86 → ∀ s ∈ x.plan.calls.toList.zipIdx, ∃ table ∈ o.dir.ts.lookup 23,
    ∃ p ∈ mapRange o.dir.ss o.src.bytes.size (table+24*s.2) 24, number o.src.bytes p 8 = x.jumpSlot s.2 ∧
      number o.src.bytes (p+8) 8 = ((x.tables.rowOf[s.1]?).getD 0)*2^32+7 ∧ number o.src.bytes (p+16) 8 = 0
  /-- The file has one property note, where its headers say, with exactly these rows. -/
  noted : ∃ s, LinkReference.PropertyAudit.program (properties x.plan) o.src.bytes = .ok s

def directory (x : Image) (o : Dso) : Result (PLift (Directory x o)) := do
  let arrays ← need _ "startup arrays"
  let set := x.pointers
  let functions ← need ((SystemLink.arrays.all fun a => !x.layout.has a.1 ||
    (List.range (x.layout.size a.1/8)).all fun i => set.contains (x.layout.addr a.1+8*i)) = true) "startup functions"
  let init ← need _ "DT_INIT"
  let fini ← need _ "DT_FINI"
  let path ← need _ "library search path"
  let sysv ← need _ "DT_HASH"
  let gnu ← need _ "DT_GNU_HASH"
  let found ← need _ "public symbols"
  let packed ← need _ "packed relocations"
  let capable ← need _ "loader version"
  let mode ← need _ "binding mode"
  let late ← need _ "PLT relocation"
  let noted ← match noted : LinkReference.PropertyAudit.program (properties x.plan) o.src.bytes with
    | .ok s => pure (PLift.up ⟨s,noted⟩)
    | .error e => throw e
  return ⟨⟨arrays.down,functions.down,init.down,fini.down,path.down,sysv.down,gnu.down,found.down,packed.down,capable.down,mode.down,late.down,noted.down⟩⟩
where
  need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p s!"unexpected {what}"

/-! ## Results -/

namespace Directory
variable {x : Image} {o : Dso} (d : Directory x o)
include d

private theorem array_read {name : String} {tag size : Nat} (mem : (name,tag,size) ∈ SystemLink.arrays) (memory : File) :
    Lifecycle.array o memory tag size = .ok (x.wordsOf memory name) := by
  obtain ⟨at_,len,mapped⟩ := d.arrays _ mem
  simp only at at_ len mapped
  unfold Lifecycle.array Image.wordsOf
  rw [at_,len]
  cases h : x.layout.has name with
  | false => rfl
  | true =>
    obtain ⟨whole,inside⟩ := mapped h
    simp [whole,inside]

/-- The loader calls these functions, in this order, whatever memory holds. DT_INIT comes before its array and
DT_FINI after the reversed one. -/
theorem callbacks (memory : File) :
    let direct := fun name => (x.routine name).toList.map (o.src.bias+·)
    Lifecycle.callbacks o memory = .ok ⟨x.wordsOf memory ".preinit_array",direct x.plan.options.init ++ x.wordsOf memory ".init_array",
      (x.wordsOf memory ".fini_array").reverse ++ direct x.plan.options.fini⟩ := by
  have pre := d.array_read (name := ".preinit_array") (tag := 32) (size := 33) (by decide) memory
  have init := d.array_read (name := ".init_array") (tag := 25) (size := 27) (by decide) memory
  have fini := d.array_read (name := ".fini_array") (tag := 26) (size := 28) (by decide) memory
  simp [Lifecycle.callbacks,pre,init,fini,Lifecycle.direct,d.init,d.fini]
  rfl

/-- A command with `-z now` makes a file whose functions are all bound at the start, and any other command leaves them
to the first call, unless the user of the loader asks for more. -/
theorem binding_mode (p : Lazy.Policy) : Lazy.eager p o.dir.ts = (p.now || x.plan.options.now) := by
  have h := d.mode
  unfold Lazy.eager at h ⊢
  simp only [Bool.false_or] at h
  rw [Bool.or_assoc,Bool.or_assoc,← Bool.or_assoc (o.dir.ts.lookup 24).isSome,h]

/-- The directories of the command, in the tag that it chose, decide where the loader looks for each library. -/
theorem directories {e : Search.Entry} {s : Search.Space} {file : List Nat} {parents : Search.Paths} {f : Search.Opened}
    (given : x.plan.options.runpaths.isEmpty = false) (same : e.src.bytes = o.src.bytes) (opened : Search.openFile s e file parents = .ok f) :
    ∃ ds, Search.expandDirs s file (letters (":".intercalate x.plan.options.runpaths)) = .ok ds ∧
      f.chain = (if x.plan.options.newTags then parents else ds ++ parents) ∧
      ∀ n : List Nat, 47 ∉ n →
        Search.candidates s f n = Search.filesIn s n (if x.plan.options.newTags then s.environment ++ ds
          else ds ++ parents ++ s.environment) ++ (s.cache.lookup n).toList ++ Search.filesIn s n s.defaults := by
  obtain ⟨none_,found⟩ := d.path
  refine LinkReference.Dynamic.Path.searched (newDtags := x.plan.options.newTags) same none_ ?_ opened
  unfold Search.rawTag
  rw [same]
  rw [given] at found
  cases h : (o.dir.ts.lookup (if x.plan.options.newTags then 29 else 15)).mapM (Dir.nameAt o.src.bytes o.dir.strs) <;>
    simp [h,Except.toOption] at found
  exact congrArg Except.ok found

/-- Each hash table is at its section, and a search for a name finds the rows that define it and no others.
The search over all modules uses the last table. -/
theorem lookup :
    ∃ tables, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,tables) ∧
      (∀ t ∈ tables, ∀ n i, i ∈ t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n ↔
        (i < x.tables.rows.size ∧ x.tables.rows[i]!.defined = true) ∧ (o.raw.map DynSym.name)[i]? = some n) ∧
      ∃ t, tables.getLast? = some t ∧ ∀ n,
        (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filter
          (fun i => decide ((o.raw.map DynSym.name)[i]? = some n) && decide (i ∈ publicIndices o.symbols)) =
        t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n := by
  obtain ⟨ts,decode,_,exact_⟩ := (indexed o).lookup
  obtain ⟨xs,t,h,last,order⟩ := (indexed o).active
  rw [decode] at h
  cases h
  refine ⟨ts,decode,fun table mem n i => ?_,t,last,order⟩
  rw [exact_ table mem n i,d.found]
  simp

end Directory

/-- Relative relocations are either in the packed table or in the plain one. -/
theorem Image.packed_or_plain (x : Image) : ((x.entries.filter x.packed) ++ x.explicit).toList.Perm x.entries.toList := by
  unfold Image.explicit
  simpa using List.filter_append_perm x.packed x.entries.toList

/-! ## GNU properties -/

section
open LinkProperty

/-- A row of the output is about the property that the rule for it chose. -/
theorem properties_lookup (p : Plan) {k : Nat} (known : k ∈ kinds) (other : k ∉ featureKinds) (wide : p.machine.word = 8) :
    (properties p).lookup k = if retain k (marked p) (value k (marked p)) then some (value k (marked p)) else none := by
  have general : ∀ (ks : List Nat) (g : Nat → Option Nat), ks.Nodup → k ∈ ks →
      (ks.filterMap fun k => (g k).map (k,·)).lookup k = g k := by
    intro ks g
    induction ks with
    | nil => intro _ h; cases h
    | cons a ks ih =>
      intro nd h
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp h with rfl | h
      · cases e : g k with
        | some v => simp [e]
        | none =>
          rw [List.filterMap_cons,e]
          simp only [Option.map_none]
          rw [List.lookup_eq_none_iff]
          intro r hr
          obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp hr
          obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
          simp only [bne_iff_ne,ne_eq]
          exact fun same => out (same ▸ hb)
      · have ne : k ≠ a := fun eq => out (eq ▸ h)
        cases e : g a with
        | none => simpa [e] using ih nd h
        | some v => simpa [e,List.lookup_cons,beq_false_of_ne ne] using ih nd h
  let g := fun k => if featureKinds.contains k then
      if p.machine.property == some (k % 2^32) && features p != 0 then some (features p) else none
    else if p.machine.word == 8 && retain k (marked p) (value k (marked p)) then some (value k (marked p)) else none
  have same : properties p = kinds.filterMap fun k => (g k).map (k,·) := by
    unfold properties
    dsimp only
    refine congrArg (List.filterMap · kinds) (funext fun k => ?_)
    simp only [g]
    repeat' split
    all_goals simp_all
  rw [same,general kinds g (by decide) known]
  simp [g,other,wide]

/-- The stack request of the output is the largest of the inputs. -/
theorem stack_request (p : Plan) (wide : p.machine.word = 8) (n : Nat) :
    ((properties p).lookup stackSize).getD 0 ≤ n ↔ ∀ f ∈ p.link.source.files, f.bytes.size ≠ 0 → (f.markers.lookup stackSize).getD 0 ≤ n := by
  rw [properties_lookup p (by decide) (by decide) wide]
  have limit : value stackSize (marked p) ≤ n ↔ ∀ f ∈ p.link.source.files, f.bytes.size ≠ 0 → (f.markers.lookup stackSize).getD 0 ≤ n := by
    rw [stack_limit]
    constructor
    · intro all f hf real
      exact all _ (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hf,by simpa using real⟩,rfl⟩)
    · intro all o ho
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho
      obtain ⟨hf,real⟩ := List.mem_filter.mp hf
      exact all f (Array.mem_toList_iff.mp hf) (by simpa using real)
  rw [← limit]
  split
  · rfl
  · rename_i no
    have zero : value stackSize (marked p) = 0 := by
      apply Nat.le_zero.mp
      rw [stack_limit]
      intro o ho
      simp only [retain,beq_self_eq_true,Bool.true_or,ite_true,List.any_eq_true,not_exists,not_and] at no
      have := no o ho
      simp [LinkProperty.word,Option.not_isSome_iff_eq_none.mp this]
    simp [zero]

/-- The output asks for a stack, or forbids copies of protected variables, exactly if an input does. -/
theorem marker_kept (p : Plan) (wide : p.machine.word = 8) {k : Nat} (kind : k = stackSize ∨ k = noCopy) :
    ((properties p).lookup k).isSome = true ↔ ∃ f ∈ p.link.source.files, f.bytes.size ≠ 0 ∧ (f.markers.lookup k).isSome = true := by
  have known : k ∈ kinds ∧ k ∉ featureKinds := by rcases kind with rfl | rfl <;> decide
  rw [properties_lookup p known.1 known.2 wide]
  have kept : retain k (marked p) (value k (marked p)) = (marked p).any fun o => (o.properties.lookup k).isSome := by
    rcases kind with rfl | rfl <;> simp [retain]
  rw [kept]
  have any : ((marked p).any fun o => (o.properties.lookup k).isSome) = true ↔
      ∃ f ∈ p.link.source.files, f.bytes.size ≠ 0 ∧ (f.markers.lookup k).isSome = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨o,ho,has⟩
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho
      obtain ⟨hf,real⟩ := List.mem_filter.mp hf
      exact ⟨f,Array.mem_toList_iff.mp hf,by simpa using real,has⟩
    · rintro ⟨f,hf,real,has⟩
      exact ⟨_,List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hf,by simpa using real⟩,rfl⟩,has⟩
  rw [← any]
  split <;> simp_all

/-- A property that all files have to name is absent if one file does not have it. -/
theorem used_everywhere (p : Plan) (wide : p.machine.word = 8) {k : Nat} (kind : k ∈ usedKinds)
    {f : ObjectFile} (mem : f ∈ p.link.source.files) (real : f.bytes.size ≠ 0) (lacks : f.markers.lookup k = none) : (properties p).lookup k = none := by
  have known : k ∈ kinds ∧ k ∉ featureKinds ∧ (k == stackSize) = false ∧ (k == noCopy) = false :=
    (by decide : ∀ k ∈ usedKinds, k ∈ kinds ∧ k ∉ featureKinds ∧ (k == stackSize) = false ∧ (k == noCopy) = false) k kind
  rw [properties_lookup p known.1 known.2.1 wide]
  have all : ((marked p).all fun x => (x.properties.lookup k).isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨_,List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr mem,by simpa using real⟩,rfl⟩,by simp [lacks]⟩
  have zero : value k (marked p) = 0 := by
    simp [value,known.2.2.1,known.2.1,kind,all]
  simp [zero,retain,known.2.2.1,known.2.2.2]

/-- A processor feature is on exactly if every file has it, or the command forces it. -/
theorem feature_shared (p : Plan) (bit : Nat) (small : bit < 2) :
    (features p).testBit bit = true ↔ (∀ f ∈ p.link.source.files, f.features.testBit bit = true) ∨ p.options.forced.testBit bit = true := by
  have fold : ∀ (fs : List ObjectFile) (n : Nat), (fs.foldl (fun n f => n &&& f.features) n).testBit bit = true ↔
      n.testBit bit = true ∧ ∀ f ∈ fs, f.features.testBit bit = true := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih => intro n; rw [List.foldl_cons,ih]; simp [and_assoc]
  unfold features
  rw [Nat.testBit_or,Bool.or_eq_true,← Array.foldl_toList,fold]
  have three : (3 : Nat).testBit bit = true := by rcases bit with _ | _ | _ <;> first | rfl | omega
  simp [three]

end

/-! ## In memory -/

theorem Image.pointers_iff (x : Image) (a : Nat) :
    x.pointers.contains a = true ↔ ∃ f ∈ x.fields, f.rule.pointer x.machine.word = true ∧ f.addr = a := by
  have fold : ∀ (fs : List Field) (s : HashSet Nat),
      (fs.foldl (fun s f => if f.rule.pointer x.machine.word then s.insert f.addr else s) s).contains a = true ↔
        s.contains a = true ∨ ∃ f ∈ fs, f.rule.pointer x.machine.word = true ∧ f.addr = a := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih =>
      intro s
      rw [List.foldl_cons,ih]
      by_cases p : f.rule.pointer x.machine.word = true
      · simp only [p,ite_true,HashSet.contains_insert]
        grind
      · simp only [p]
        grind
  unfold pointers
  rw [← Array.foldl_toList,fold]
  simp

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader} {address : Key → Nat} {o : Dso}

/-- Each word of a startup array is a pointer of an input, and holds the address of its function. -/
theorem Directory.function_loaded (d : Directory x o) (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address)
    {name : String} {tags : Nat × Nat} (array : (name,tags) ∈ SystemLink.arrays) (has : x.layout.has name = true) {i : Nat}
    (inside : i < x.layout.size name/8) (history : List Runtime.Call) (ready : View.Ready v l history (x.layout.addr name+8*i)) :
    ∃ f ∈ x.fields, f.addr = x.layout.addr name+8*i ∧ (¬x.absent f →
      ∃ w, (x.wordsOf (fun p => v.memory b l history (l.bias+p)) name)[i]? = some w ∧ (w : Int) = (address (x.fieldKey f)+f.reloc.addend) % 2^64) := by
  have all := List.all_eq_true.mp d.functions _ array
  simp only [has,Bool.not_true,Bool.false_or] at all
  obtain ⟨f,mem,whole,at_⟩ := (x.pointers_iff _).mp (List.all_eq_true.mp all i (List.mem_range.mpr inside))
  refine ⟨f,mem,at_,fun present => ⟨_,?_,pointer_loaded usual h r ok mem whole present history (at_ ▸ ready)⟩⟩
  simp only [Image.wordsOf,has,ite_true,List.getElem?_map,List.getElem?_range inside,Option.map_some,Option.some.injEq]
  rw [at_]
  simp [peek,Relr.Store.read,Nat.add_assoc]

/-- A weak reference through the GOT reads as zero when no loaded module has the name. -/
theorem Names.weak_zero (n : Names x o) (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address) {scope : List Relr.Dynamic.Symbol}
    (follows : ∀ row s, o.symbols[row]? = some s → l.find row = (Relr.Dynamic.resolve scope s).getD 0)
    {k : Key} {m row : Nat} (mem : (Slot.address,k,m) ∈ x.plan.slots) (dynamic : x.plan.dynamic k = true) (at_ : x.tables.rowOf[k]? = some row)
    (out : (x.wantedSymbol k).defined = false) (weak : x.tables.rows[row]!.binding = 2) :
    ∃ s, o.symbols[row]? = some s ∧ s.weak = true ∧ (Relr.Dynamic.search false scope s = none →
      ∀ history, View.Ready v l history (x.word m) → Relr.Elf.peek 8 (v.memory b l history) (l.bias+x.word m) = 0) := by
  obtain ⟨s,hs,_,vis,global,w⟩ := n.import_binding at_ out
  refine ⟨s,hs,by simp [w,weak],fun none_ history ready => ?_⟩
  rw [slot_loaded usual h r ok mem history ready,ok.found k row dynamic at_,follows row s hs]
  simp [Relr.Dynamic.resolve,resolveWith,vis,global,none_,w,weak]

end SystemLink
