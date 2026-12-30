import WasmDirect
import WasmSelected
import WasmCommandLine

/-! A link in which no archive member can matter: objects, and archives that are taken whole. Bald has no replay for it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
namespace WasmAlone
open WasmChosen (Spelled Stands Read Laid)
open WasmReplay (Setting seenOf isGlobal isDefinition)
open WasmWinner (Object Row row symbol? Native Each)
open WasmReorder (Call plain)
open WasmDirect (Meets Holds defines callOf callsOf)
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

variable {g : Setting} {l : WasmLink.Meaning.Link} {os0 os1 : Slice Object} {act : Slice Bool} {rules d d'} {look : bald_wasm_definitions.definitions.Definitions → Str → Option Row}
  {selected selected'} {has}

/-- A name that the files or the options have. -/
def Known (g : Setting) (z : Str) : Prop := ∃ id, id < g.names ∧ Spelled z (g.spell id)

open Classical in
noncomputable def number (g : Setting) (z : Str) : Nat := if h : Known g z then h.choose else 0

theorem number_is (good : g.Good) {z : Str} {id : Nat} (lt : id < g.names) (sp : Spelled z (g.spell id)) : number g z = id := by
  have h : Known g z := ⟨id,lt,sp⟩
  unfold number
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact good.distinct _ _ h.choose_spec.1 lt (h.choose_spec.2.name sp)

theorem distinct (good : g.Good) (y z : Str) (hy : Known g y) (hz : Known g z) (e : number g y = number g z) : y = z := by
  obtain ⟨a,la,sa⟩ := hy
  obtain ⟨b,lb,sb⟩ := hz
  rw [number_is good la sa,number_is good lb sb] at e
  subst e
  exact sa.bytes sb

/-- Bald and the Lean linker agree about which symbols define names for others. -/
theorem defines_is {file : WasmLink.ObjectFile} {o : Object} (stands : Stands file o) (read : Read file o) {i : Nat} {s sy} (hs : o.symbols.val[i]? = some s)
    (hy : file.symbols[i]? = some sy) : defines s = true ↔ isGlobal sy = true ∧ isDefinition sy = true := by
  obtain ⟨s',hs',_,flags,_⟩ := stands.symbol i sy hy
  rw [hs] at hs'; cases hs'
  obtain ⟨sect,un,_⟩ := read.kinds i sy s hy hs
  have un : s.flags.val &&& 0x10 = 0 ↔ sy.definition ≠ .undefined := by
    refine Iff.trans ?_ (not_congr un)
    simp [WasmRows.undefined]
  simp only [defines,decide_eq_true_eq,isGlobal,isDefinition,Bool.not_eq_true',decide_eq_false_iff_not,not_or,WasmLink.Meaning.Symbol.isLocal,bne_iff_ne,ne_eq,un,
    flags.binding,sect]
  tauto

/-- A name that others see has a number. -/
theorem numbered (good : g.Good) {f i : Nat} {sy} (lt : f < g.w.objects) (hy : (g.file f).symbols[i]? = some sy) (seen : isGlobal sy = true) :
    ∃ id, id < g.names ∧ g.spell id = sy.name := by
  have m : sy ∈ seenOf (g.file f) := List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy),seen⟩
  obtain ⟨y,my,shows_⟩ := WasmChosen.forall₂_right (good.rows f lt) m
  exact ⟨y.id,good.ids f lt y my,shows_.spells⟩

/-- **The objects are in the order of the command,** and the table learns of their definitions in it. -/
theorem laid (good : g.Good) (found : g.Found l (List.range g.w.objects) (List.range g.w.objects) []) (sets : WasmGroups.Sets has) (fresh : ∀ z, ¬has selected z)
    (select : comdat.select_comdats os0 act selected = ok (os1,selected')) (run : winner.ordinary_definitions os1 act rules d = ok (some (),d'))
    (native : Native rules) (meets : Meets look) (empty : ∀ z, look d z = none) (size : os0.val.length = g.w.objects) (size' : act.val.length = g.w.objects)
    (active : ∀ b ∈ act.val, b = true) (stands : ∀ (f : Nat) o, os0.val[f]? = some o → Stands (g.file f) o ∧ Read (g.file f) o) :
    ∃ tab calls, Laid g l (List.range g.w.objects) (List.range g.w.objects) [] os1 (List.range g.w.objects) calls tab ∧
      ∀ id z, id < g.names → Spelled z (g.spell id) → look d' z = tab id := by
  have settled := WasmGroups.groups_right sets select (size'.trans size.symm) (fun o m => by
    obtain ⟨f,h⟩ := List.mem_iff_getElem?.mp m
    exact (stands f o h).1.tidy) fresh
  rw [size] at settled
  have on : ∀ f : Nat, act.val[f]? = some true ↔ f ∈ List.range g.w.objects := by
    intro f
    rw [List.mem_range,← size']
    constructor
    · exact fun h => (List.getElem?_eq_some_iff.mp h).1
    · intro lt; rw [List.getElem?_eq_getElem lt,active _ (List.getElem_mem lt)]
  have at_ : ∀ {p f : Nat}, (List.range g.w.objects)[p]? = some f → p = f ∧ f < g.w.objects := by
    intro p f h
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem_range] at e
    exact ⟨e,by rw [← e]; simpa using lt⟩
  -- Each object is the one that was read, except for its groups.
  have back : ∀ {f : Nat} {o}, os1.val[f]? = some o → f < g.w.objects ∧ ∃ o0, os0.val[f]? = some o0 ∧ o.symbols = o0.symbols := by
    intro f o ho
    have lt : f < g.w.objects := by rw [← size,← settled.length]; exact (List.getElem?_eq_some_iff.mp ho).1
    obtain ⟨o0,h0,same_,_⟩ := settled.object (List.getElem?_range lt) ((on f).mpr (List.mem_range.mpr lt)) ho
    exact ⟨lt,o0,h0,by rw [same_]⟩
  have file_ : ∀ {f i : Nat} {o s}, os1.val[f]? = some o → o.symbols.val[i]? = some s → f < g.w.objects ∧ ∃ sy, (g.file f).symbols[i]? = some sy ∧
      (isGlobal sy = true → Spelled s.«name» sy.name) ∧ (defines s = true ↔ isGlobal sy = true ∧ isDefinition sy = true) := by
    intro f i o s ho hs
    obtain ⟨lt,o0,h0,e⟩ := back ho
    obtain ⟨a,b⟩ := stands f o0 h0
    rw [e] at hs
    obtain ⟨sy,hy⟩ : ∃ sy, (g.file f).symbols[i]? = some sy := ⟨_,Array.getElem?_eq_getElem (by rw [← b.size]; exact (List.getElem?_eq_some_iff.mp hs).1)⟩
    obtain ⟨s',hs',sp,_⟩ := a.symbol i sy hy
    rw [hs] at hs'; cases hs'
    exact ⟨lt,sy,hy,fun seen => sp (WasmChosen.seen_kind seen),defines_is a b hs hy⟩
  obtain ⟨tab,calls,each,holds,made⟩ := WasmDirect.definitions_exact (num := number g) (K := Known g) run native meets (distinct good) empty (fun f o _ ho s ms def_ => by
    obtain ⟨i,hs⟩ := List.mem_iff_getElem?.mp ms
    obtain ⟨lt,sy,hy,sp,is_⟩ := file_ ho hs
    obtain ⟨id,small,name_⟩ := numbered good lt hy (is_.mp def_).1
    exact ⟨id,small,by rw [name_]; exact sp (is_.mp def_).1⟩)
  refine ⟨tab,calls,⟨by simp,List.nodup_range,fun {p f} hp mem => ?_,each,fun id p i => ?_,?_⟩,fun id z lt sp => by rw [holds z ⟨id,lt,sp⟩,number_is good lt sp]⟩
  · obtain ⟨rfl,lt⟩ := at_ hp
    obtain ⟨o,ho⟩ : ∃ o, os1.val[p]? = some o := ⟨_,List.getElem?_eq_getElem (by rw [settled.length,size]; exact lt)⟩
    obtain ⟨_,o0,h0,e⟩ := back ho
    refine ⟨o,ho,fun i sy hy => ?_,fun b' i s sy hb' hs hy seen def_ => WasmChosen.kept_is found (others := []) (by rw [List.append_nil]; exact settled) on
      (fun f o h => (stands f o h).1) size hb' ho hs hy seen def_⟩
    obtain ⟨s,hs,a,b,_⟩ := (stands p o0 h0).1.symbol i sy hy
    exact ⟨s,by rw [e]; exact hs,a,b⟩
  · rw [made]
    simp only [callsOf,List.mem_flatMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨o,q,ho,m⟩
      split at m
      · obtain ⟨⟨s,j⟩,hs,c⟩ := List.mem_filterMap.mp m
        rw [List.mem_zipIdx_iff_getElem?] at hs
        unfold callOf at c
        split at c
        · rename_i def_
          simp only [Option.some.injEq,Prod.mk.injEq] at c
          obtain ⟨rfl,rfl,rfl⟩ := c
          obtain ⟨lt,sy,hy,sp,is_⟩ := file_ ho hs
          obtain ⟨seen,isdef⟩ := is_.mp def_
          obtain ⟨id,small,name_⟩ := numbered good lt hy seen
          rw [number_is good small (by rw [name_]; exact sp seen)]
          exact ⟨small,q,sy,List.getElem?_range lt,List.mem_range.mpr lt,hy,seen,isdef,name_⟩
        · cases c
      · cases m
    · rintro ⟨small,f,sy,hp,mem,hy,seen,isdef,name_⟩
      obtain ⟨rfl,lt⟩ := at_ hp
      obtain ⟨o,ho⟩ : ∃ o, os1.val[p]? = some o := ⟨_,List.getElem?_eq_getElem (by rw [settled.length,size]; exact lt)⟩
      obtain ⟨_,o0,h0,e⟩ := back ho
      obtain ⟨s,hs,sp,_⟩ := (stands p o0 h0).1.symbol i sy hy
      rw [← e] at hs
      obtain ⟨_,sy',hy',_,is_⟩ := file_ ho hs
      rw [hy] at hy'; cases hy'
      refine ⟨o,p,ho,?_⟩
      rw [ite_eq_left ((on p).mpr mem)]
      refine List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr hs,?_⟩
      unfold callOf
      rw [ite_eq_left (is_.mpr ⟨seen,isdef⟩),number_is good small (by rw [name_]; exact sp (WasmChosen.seen_kind seen))]
  · rw [made]
    unfold callsOf
    rw [List.pairwise_flatMap]
    have first : ∀ {x : Object × Nat} {c}, c ∈ (if act.val[x.2]? = some true then x.1.symbols.val.zipIdx.filterMap (callOf (number g) x.2) else []) → c.2.1 = x.2 := by
      intro x c m
      split at m
      · obtain ⟨y,_,h⟩ := List.mem_filterMap.mp m
        unfold callOf at h
        split at h <;> cases h
        rfl
      · cases m
    refine ⟨fun x _ => ?_,?_⟩
    · refine List.pairwise_of_forall_mem_list fun a ma b mb => ?_
      rw [first ma,first mb]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj lt a ma b mb
      rw [first ma,first mb]
      simp; omega

/-- **For these links, Bald's names mean what they mean in the Lean linker's link.** -/
theorem alone_right (good : g.Good) (found : g.Found l (List.range g.w.objects) (List.range g.w.objects) []) (sets : WasmGroups.Sets has) (fresh : ∀ z, ¬has selected z)
    (select : comdat.select_comdats os0 act selected = ok (os1,selected')) (run : winner.ordinary_definitions os1 act rules d = ok (some (),d'))
    (native : Native rules) (meets : Meets look) (empty : ∀ z, look d z = none) (size : os0.val.length = g.w.objects) (size' : act.val.length = g.w.objects)
    (active : ∀ b ∈ act.val, b = true) (stands : ∀ (f : Nat) o, os0.val[f]? = some o → Stands (g.file f) o ∧ Read (g.file f) o) :
    WasmSelected.Table g l (List.range g.w.objects) (List.range g.w.objects) (look d') := by
  obtain ⟨tab,calls,lay,start⟩ := laid good found sets fresh select run native meets empty size size' active stands
  exact WasmSelected.laid_right good found lay (by have := os0.property; rw [List.length_range,← size]; scalar_tac) .nil (by simp) (fun _ _ _ _ m => by cases m) start

open WasmReplay.CommandLine (setting Direct Links) in
/-- **What `Selected.Fits` asks about files holds of what Bald selected,** for a link of objects and archives that are taken whole. The files are
as compilers make them (`once`, `agree`), and `held` is for the reader of objects. Not here: links with bitcode, `--wrap`, shared libraries or
stub libraries, those where Bald needs its variants (`run`), and those so large that it shares the work between threads. -/
theorem link_right {files : List WasmLink.ObjectFile} {needs : List String} {inputs : List WasmLink.Input} (direct : Direct inputs files) (links : Links inputs needs l)
    (once : ∀ f ∈ files, ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < files.length → f < files.length → e ≠ f → WasmReplay.Agree (files.getD e default) (files.getD f default))
    -- What Bald did.
    (sets : WasmGroups.Sets has) (fresh : ∀ z, ¬has selected z) (select : comdat.select_comdats os0 act selected = ok (os1,selected'))
    (run : winner.ordinary_definitions os1 act rules d = ok (some (),d')) (native : Native rules) (meets : Meets look) (empty : ∀ z, look d z = none)
    (size : os0.val.length = files.length) (size' : act.val.length = files.length) (active : ∀ b ∈ act.val, b = true)
    (stands : ∀ (f : Nat) o, os0.val[f]? = some o → Stands (files.getD f default) o ∧ Read (files.getD f default) o)
    (held : ∀ (f i : Nat) o s sy, os0.val[f]? = some o → o.symbols.val[i]? = some s → (files.getD f default).symbols[i]? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → WasmSelected.heldOf o s = (files.getD f default).held sy) :
    let x := WasmSelected.selected os1.val (look d') (List.range files.length) (List.range files.length)
    WasmSelected.Files l x ∧ WasmSelected.Looked l os1.val (look d') x := by
  have good := WasmReplay.CommandLine.good (needs := needs) once agree
  have found := WasmReplay.CommandLine.found once agree direct links
  obtain ⟨tab,calls,lay,start⟩ := laid good found sets fresh select run native meets empty size size' active stands
  have table := alone_right good found sets fresh select run native meets empty size size' active stands
  refine WasmSelected.selected_right good found lay table fun p f i o s sy hp mem ho hs hy c => ?_
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hp
  rw [List.getElem_range] at e
  subst e
  have lt : p < files.length := List.mem_range.mp mem
  have settled := WasmGroups.groups_right sets select (size'.trans size.symm) (fun o m => by
    obtain ⟨f,h⟩ := List.mem_iff_getElem?.mp m
    exact (stands f o h).1.tidy) fresh
  obtain ⟨o0,h0,same_,_⟩ := settled.object (List.getElem?_range (by rw [size]; exact lt))
    (by rw [List.getElem?_eq_getElem (by rw [size']; exact lt),active _ (List.getElem_mem _)]) ho
  have e : WasmSelected.heldOf o s = WasmSelected.heldOf o0 s := by rw [same_]; rfl
  rw [e]
  exact held p i o0 s sy h0 (by rw [same_] at hs; exact hs) hy c

#print axioms laid
#print axioms alone_right
#print axioms link_right
end WasmAlone
