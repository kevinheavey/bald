import WasmMeet
import WasmAdmitted
import WasmOffers

/-! What archive resolution knows after some rounds, and that it is what the replay asks for (`Setting.Good`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun
open WasmChosen (Spelled Stands Read shows_right replayed)
open WasmGroups (Grouped)
open WasmNamed (Made Spells)
open WasmReplay (Setting)
open WasmReorder (Syms symsOf)
open WasmRows (rangeOf seenOf)
namespace WasmRounds
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ] [bald_wasm_archive_rounds.Calls σ]
abbrev Object := WasmWinner.Object
abbrev Names := bald_wasm_names.names.Names

/-- Object `o` is what the reader makes of `file`, once its COMDAT groups are decided on. -/
def Holds (file : WasmLink.ObjectFile) (o : Object) : Prop := ∃ o0, Stands file o0 ∧ Read file o0 ∧ Grouped o0 o

/-- The first `upto` objects are recorded. -/
structure Recorded (file : Nat → WasmLink.ObjectFile) (n : Names) (syms : Syms) (objects : List Object) (upto : Nat) : Prop where
  made : Made n
  sound : ∀ g : Nat, (rangeOf syms g).2.val ≤ syms.symbols.val.length
  rows : ∀ f < upto, ∃ o, objects[f]? = some o ∧ Holds (file f) o ∧ List.Forall₂ (WasmRows.Row (fun n : Names => Spells n) n o) (symsOf syms f) (seenOf o)

/-- At first nothing is recorded, and the names of the archive members may have numbers. -/
theorem Recorded.start {file} {n : Names} {objects : List Object} (made : Made n) : Recorded file n ⟨.new _,.new _⟩ objects 0 :=
  ⟨made,fun g => by simp [rangeOf],fun f lt => absurd lt (Nat.not_lt_zero f)⟩

/-- Later objects can come and change. -/
theorem Recorded.onward {file} {n : Names} {syms : Syms} {objects objects' : List Object} {upto} (h : Recorded file n syms objects upto)
    (same_ : ∀ f < upto, objects'[f]? = objects[f]?) : Recorded file n syms objects' upto :=
  ⟨h.made,h.sound,fun f lt => by rw [same_ f lt]; exact h.rows f lt⟩

/-- **The next object is recorded.** The rows of earlier files stay right, though names were added. -/
theorem Recorded.next {file} {t t' : Syms} {mt : meet.Meeting} {m m' : meet.Known} (h : Recorded file m.names t mt.objects.val mt.object.val)
    (run : meet.record t mt m = ok (.Ok (),m',t')) {o : Object} (ho : mt.objects.val[mt.object.val]? = some o) (holds : Holds (file mt.object.val) o)
    (room : t.symbols.val.length + o.symbols.val.length < 2^32) (few : m'.names.values.val.length ≤ 2^32) (native : WasmWinner.Native mt.rules)
    (offered : ∀ ids, mt.provided = some ids → o.comdats.val = [] ∧
      List.Forall₂ (fun z (i : Std.Usize) => Spells m.names i.val z) (WasmMeet.definedFrom o 0) ids.val) :
    Recorded file m'.names t' mt.objects.val (mt.object.val+1) ∧ (∀ i z, Spells m.names i z → Spells m'.names i z) ∧ (∀ g : Nat, g ≠ mt.object.val → symsOf t' g = symsOf t g) ∧
      ∀ w', m'.slots = some w' → ∃ w, m.slots = some w ∧ ∃ calls : List WasmReorder.Call, WasmWinner.Each (WasmMeet.Entered (m'.learned.duplicate_definitions = false) mt.objects) (WasmWinner.winnerOf w) calls (WasmWinner.winnerOf w') ∧
        (m'.learned.duplicate_definitions = false → m.learned.duplicate_definitions = false) ∧ calls.map WasmReorder.plain = (symsOf t' mt.object.val).filterMap (WasmReorder.callOf mt.object.val) := by
  obtain ⟨rows,others,made,later,sound,table⟩ := WasmMeet.met_exact run ho native (fun g _ => h.sound g) room h.made few offered
  refine ⟨⟨made,sound,fun f lt => ?_⟩,later,others,table⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · obtain ⟨o1,a,b,c⟩ := h.rows f l
    refine ⟨o1,a,b,?_⟩
    rw [others f (Nat.ne_of_lt l)]
    exact c.imp fun x e row => ⟨later _ _ row.number,row.index,row.definition,row.weak,row.grouped⟩
  · exact ⟨o,ho,holds,rows.imp fun x e row => ⟨row.number,row.index,row.definition,row.weak,row.grouped⟩⟩

/-- **Objects that are new get their COMDAT groups decided on.** They are those from `p` on, straight from the reader. -/
theorem decided {file : Nat → WasmLink.ObjectFile} {objects : List Object} {p : Nat} {os os' : Slice Object} {active : Slice Bool} {selected selected'} {has}
    (sets : WasmGroups.Sets has) (run : bald_wasm_resolution.comdat.select_comdats os active selected = ok (os',selected')) (later : os.val = objects.drop p)
    (size : active.val.length = os.val.length) (all : ∀ i < os.val.length, active.val[i]? = some true)
    (new : ∀ f o, p ≤ f → objects[f]? = some o → Stands (file f) o ∧ Read (file f) o) {f : Nat} {o' : Object} (from_ : p ≤ f)
    (ho : (objects.take p ++ os'.val)[f]? = some o') (within : p ≤ objects.length) (same_ : os'.val.length = os.val.length) :
    ∃ o, objects[f]? = some o ∧ Grouped o o' ∧ Holds (file f) o' := by
  have long : (objects.take p).length = p := by rw [List.length_take]; omega
  rw [List.getElem?_append_right (by omega),long] at ho
  have lt := (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨o,h,grouped⟩ := WasmGroups.grouped_right sets run size (fun o m => by
    rw [later] at m
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
    rw [List.getElem?_drop] at hi
    exact (new (p+i) o (Nat.le_add_right ..) hi).1.tidy) (all (f-p) (by omega)) ho
  rw [later,List.getElem?_drop,show p+(f-p) = f by omega] at h
  obtain ⟨a,b⟩ := new f o from_ h
  exact ⟨o,h,grouped,o,a,b,grouped⟩

theorem defined_seen (o : Object) : WasmMeet.definedFrom o 0 = ((seenOf o).filter fun e => !WasmRows.undefined e.1).map fun e => e.1.«name» := by
  unfold WasmMeet.definedFrom seenOf
  rw [List.drop_zero,List.filter_filter]
  have : ∀ (l : List WasmWinner.Symbol) (k : Nat), (l.filter fun s => !WasmRows.undefined s && WasmRows.seen s).map (·.«name») =
      ((l.zipIdx k).filter fun e => !WasmRows.undefined e.1 && WasmRows.seen e.1).map fun e => e.1.«name» := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons s l ih =>
      intro k
      rw [List.zipIdx_cons,List.filter_cons,List.filter_cons]
      split
      · rw [List.map_cons,List.map_cons,ih (k+1)]
      · exact ih (k+1)
  exact this _ 0

/-- The names that an object defines for others are those of its file. -/
theorem defined_names {file : WasmLink.ObjectFile} {o : Object} (h : Holds file o) :
    List.Forall₂ Spelled (WasmMeet.definedFrom o 0) (((WasmReplay.seenOf file).filter WasmReplay.isDefinition).map (·.name)) := by
  obtain ⟨o0,stands,read,grouped⟩ := h
  have same_ : WasmMeet.definedFrom o 0 = WasmMeet.definedFrom o0 0 := by unfold WasmMeet.definedFrom; rw [grouped.same_]
  rw [same_,defined_seen,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine (WasmChosen.forall₂_filter ?_ (WasmChosen.pairs_right stands read)).imp ?_
  · rintro ⟨s,i⟩ sy ⟨⟨hs,hy⟩,_⟩
    obtain ⟨_,u,_⟩ := read.kinds i sy s hy hs
    rw [Bool.eq_iff_iff]
    simp only [WasmReplay.isDefinition,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true]
    exact not_congr u
  · rintro ⟨s,i⟩ sy ⟨⟨hs,hy⟩,global⟩
    obtain ⟨s',hs',sp,_⟩ := stands.symbol i sy hy
    rw [hs] at hs'; cases hs'
    exact sp (WasmChosen.seen_kind global)

theorem spelled_same {names : List String} {zs : List Str} (h : List.Forall₂ Spelled zs names) : ∀ {ys : List Str}, List.Forall₂ Spelled ys names → ys = zs := by
  induction h with
  | nil => intro ys h; cases h; rfl
  | cons one _ ih => intro ys h; cases h with | cons two rest => rw [ih rest,two.bytes one]

/-- **The numbers of an archive member are those of its object's definitions,** as `Recorded.next` asks where Bald takes them from there. -/
theorem offered_right {file : WasmLink.ObjectFile} {o : Object} (holds : Holds file o) {n : Names} {l : WasmOffers.Lazy} {ids : Slice Std.Usize}
    (row : WasmOffers.Row n (WasmOffers.namesOf l) ids.val)
    (scanned : List.Forall₂ Spelled (WasmOffers.namesOf l) (((WasmReplay.seenOf file).filter WasmReplay.isDefinition).map (·.name))) :
    List.Forall₂ (fun z (i : Std.Usize) => Spells n i.val z) (WasmMeet.definedFrom o 0) ids.val := by
  rw [← spelled_same (defined_names holds) scanned]; exact row

/-- What Bald hands to the replay, as far as names, members and objects go. -/
structure Handed (g : Setting) (n : Names) (syms : Syms) (objects : List Object) (members : List (Option Std.Usize)) (rows : List (Slice Std.Usize)) : Prop where
  objects_ : g.w.objects = objects.length
  names_ : g.names = n.values.val.length
  rows_ : ∀ f, g.w.rows f = (symsOf syms f).map replayed
  member_ : ∀ m, g.w.member m = (members[m]?).join.map (·.val)
  definitions_ : ∀ m, g.w.definitions m = ((rows[m]?).map fun s => s.val.map (·.val)).getD []
  positions_ : g.w.positions.length = rows.length
  /-- `first_exact` says so of `IdMemberOrder.first_provider`. -/
  provider_ : ∀ id, g.w.provider id = (List.range rows.length).find? fun m => (g.w.definitions m).contains id
  /-- The names of Bald's strings, letter by letter. -/
  spell_ : ∀ i z, Spells n i z → Spelled z (g.spell i)
  /-- The object of a member has the member's file. -/
  file_ : ∀ m f, g.w.member m = some f → g.file f = g.member m

theorem named {n : Names} {spell : Nat → String} (spell_ : ∀ i z, Spells n i z → Spelled z (spell i)) {zs : List Str} {ids : List Std.Usize}
    (row : WasmOffers.Row n zs ids) : ∀ {names : List String}, List.Forall₂ Spelled zs names → ids.map (fun i => spell i.val) = names := by
  unfold WasmOffers.Row at row
  induction row with
  | nil => intro names h; cases h; rfl
  | cons one _ ih =>
    intro names h
    cases h with
    | cons two rest => rw [List.map_cons,ih rest,(spell_ _ _ one).name two]

/-- **This is what the proof of the order asks for.** What is left as premises is about the files: `once` and `agree` hold for what compilers make,
and `scanned` is for the reader of archives: the names that it finds in a member's symbol table are those that the file defines for others. -/
theorem good {g : Setting} {n : Names} {syms : Syms} {objects : List Object} {active : List Bool} {members : List (Option Std.Usize)} {load}
    {lazy : List WasmOffers.Lazy} {rows : List (Slice Std.Usize)} (handed : Handed g n syms objects members rows)
    (recorded : Recorded g.file n syms objects objects.length) (admitted : WasmAdmitted.Admitted load g.w.eager objects active members)
    (offers : List.Forall₂ (fun l (row : Slice Std.Usize) => WasmOffers.Row n (WasmOffers.namesOf l) row.val) lazy rows)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (WasmOffers.namesOf l)
      (((WasmReplay.seenOf (g.member m)).filter WasmReplay.isDefinition).map (·.name)))
    (once : ∀ f, f < g.w.objects → ((WasmReplay.seenOf (g.file f)).filter WasmReplay.isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < g.w.objects → f < g.w.objects → e ≠ f → WasmReplay.Agree (g.file e) (g.file f))
    (apart : ∀ m m', g.place m = g.place m' → m = m') : g.Good := by
  obtain ⟨objects_,names_,rows_,member_,definitions_,positions_,provider_,spell_,file_⟩ := handed
  have holds : ∀ m f, g.w.member m = some f ↔ WasmActive.Holds members f m := by
    intro m f
    rw [member_]
    unfold WasmActive.Holds
    rcases members[m]? with _ | _ | s <;> simp
  have small : ∀ {i z}, Spells n i z → i < g.names := fun ⟨_,h,_⟩ => by rw [names_]; exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨?_,?_,?_,once,agree,?_,?_,apart,?_,?_,?_,?_⟩
  · intro a b la lb e
    obtain ⟨y,hy⟩ := recorded.made.read a (by omega)
    obtain ⟨z,hz⟩ := recorded.made.read b (by omega)
    have : y = z := (spell_ a y hy).bytes (e ▸ spell_ b z hz)
    subst this
    exact recorded.made.distinct a b y hy hz
  · intro f lt
    obtain ⟨o,_,⟨o0,a,b,c⟩,made⟩ := recorded.rows f (by omega)
    rw [rows_]
    exact shows_right a b c (fun i z h => spell_ i z h) made
  · intro f lt x mx
    obtain ⟨o,_,_,made⟩ := recorded.rows f (by omega)
    rw [rows_] at mx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    obtain ⟨e,_,row⟩ := WasmChosen.forall₂_left made my
    exact small row.number
  · rw [objects_]; exact admitted.eager_
  · intro m f h
    obtain ⟨a,o,b,_⟩ := admitted.member m f ((holds m f).mp h)
    exact ⟨file_ m f h,a,by rw [objects_]; exact (List.getElem?_eq_some_iff.mp b).1⟩
  · intro m m' f h h'
    exact admitted.single m m' f ((holds m f).mp h) ((holds m' f).mp h')
  · intro m lt
    rw [positions_] at lt
    have lt' : m < lazy.length := by rw [offers.length_eq]; exact lt
    have row := (List.forall₂_iff_get.mp offers).2 m lt' lt
    have names := scanned m _ (List.getElem?_eq_getElem lt')
    rw [definitions_,List.getElem?_eq_getElem lt]
    simp only [Option.map_some,Option.getD_some,List.map_map]
    simp only [List.get_eq_getElem] at row
    exact named spell_ row names
  · intro m id h
    rw [definitions_] at h
    cases e : rows[m]? with
    | none => rw [e] at h; cases h
    | some s =>
      rw [e] at h
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,_,row⟩ := WasmChosen.forall₂_right offers (List.mem_of_getElem? e)
      obtain ⟨z,_,sp⟩ := WasmChosen.forall₂_right row mi
      exact ⟨small sp,by rw [positions_]; exact (List.getElem?_eq_some_iff.mp e).1⟩
  · intro id m
    have none_ : ∀ k, rows.length ≤ k → g.w.definitions k = [] := fun k le => by rw [definitions_,List.getElem?_eq_none le]; rfl
    rw [provider_,List.find?_range_eq_some]
    simp only [List.contains_iff_mem,List.mem_range,Bool.not_eq_true',← Bool.not_eq_true]
    constructor
    · rintro ⟨a,_,c⟩; exact ⟨a,c⟩
    · rintro ⟨a,c⟩
      exact ⟨a,Nat.lt_of_not_le fun le => (by rw [none_ m le] at a; exact absurd a List.not_mem_nil),c⟩

#print axioms Recorded.next
#print axioms decided
#print axioms offered_right
#print axioms good
end WasmRounds
