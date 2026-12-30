import DriverRawNoDyn

/-! A consequence for the dynamic section row of Means, including its
short-circuit for an empty tag table. This does not require the absence
of PT_DYNAMIC and does not assert that all tags are absent. -/
namespace LinkReference.Equivalence.DriverRawNoDyn
open DriverGnuDomain SystemLink.Meaning
open CoreLink (Files)

set_option maxRecDepth 10000

/-- DT_NEEDED, DT_SONAME, DT_RPATH and DT_RUNPATH are absent, including
entries whose values would fail to decode as strings. -/
def Directory (v : SystemLink.View) : Prop :=
  v.kind = 2 ∧ v.interp = none ∧ ∀ t ∈ v.tags, t.1 ∉ [1,14,15,29]

private theorem strings (c : Case) (tag : Nat) :
    c.strings tag = [] ↔ ∀ t ∈ c.view.tags, t.1 ≠ tag := by
  simp [Case.strings,List.filter_eq_nil_iff]

private theorem names (c : Case) :
    (c.strings 1 = [] ∧ c.strings 14 = [] ∧ c.strings 15 = [] ∧ c.strings 29 = []) ↔
    ∀ t ∈ c.view.tags, t.1 ∉ [1,14,15,29] := by
  simp only [strings,List.mem_cons,List.not_mem_nil,or_false,not_or]
  grind

variable {p : Selection} {disk : Files} {args : List String}

/-- The directory condition is exactly an ELF kind, interpreter and tag
test on the observed file, for any placement and extra atoms. -/
theorem Selected.directory (h : Selected p) (extra : List Section) (w : SystemLink.Meaning.Places) (f : File) :
    (Case.mk (p.grown extra) w f).directory = true ↔ Directory f.view := by
  let c := Case.mk (p.grown extra) w f
  change c.directory = true ↔ Directory c.view
  have opt : Static c.options := h.options
  obtain ⟨kind,interp,soname,paths,tags⟩ := opt
  have empty : c.link.source.libraries = #[] := h.libraries
  have test : c.link.source.loads (c.strings 1) = true ↔ c.strings 1 = [] :=
    loads empty _
  unfold Directory
  rw [← names c]
  have nils (e : c.view.tags = []) (t : Nat) : c.strings t = [] := by
    simp [Case.strings,e]
  simp only [Case.directory,SystemLink.Options.fileType,SystemLink.Options.static,
    kind,interp,paths,tags,soname,empty,List.isEmpty_nil,Bool.true_or,↓reduceIte,
    beq_self_eq_true,Option.map_none,Option.toList_none,List.map_nil,List.all_nil,
    Bool.and_eq_true,Bool.or_eq_true,test,beq_iff_eq,Option.isNone_iff_eq_none,
    List.isEmpty_iff]
  simp
  grind

/-- Every witness for the meaning of a successful request has this
directory. In particular it passes the loads test even when the static
branch of Case.directory never consulted the library list. -/
theorem means {b : ByteArray} (domain : Domain disk args)
    (ask : AsksSystemFor inv disk args p) (ok : Means p b) :
    ∃ w : SystemLink.Meaning.Places, ∃ f : File, File.open b w.startup = .ok f ∧ Directory f.view ∧
      (Case.mk p w f).strings 1 = [] ∧
      p.link.source.loads ((Case.mk p w f).strings 1) = true := by
  obtain ⟨extra,w,f,_,read,checks⟩ := ok
  let c := Case.mk (p.grown extra) w f
  have dir : c.directory = true :=
    checks ("dynamic section",c.directory) (List.mem_of_getElem? (i := 15) rfl)
  have h := asked domain ask
  have clean := (h.directory extra w f).mp dir
  have none_ := ((names (Case.mk p w f)).mpr clean.2.2).1
  exact ⟨w,f,read,clean,none_,(loads h.libraries _).mpr none_⟩

open DriverStripParity DriverDirectLibPair SystemLink.Stages DriverNoLibChoice

/-- Connect the reference opening and the directly probed model row to
the output reader on the image before finishing. The initial report is
arbitrary. Its other rows are outside this result. -/
theorem agreement {strip : Bool} {paths : List String} {out : ByteArray}
    (domain : Domain disk (argv strip paths)) (ask : AsksSystemFor inv disk (argv strip paths) p)
    (shows : Shows p out) (c : Chosen) (extra : List Section) :
    ∃ s o xs b w f, (job strip paths >>= System.opened).run disk = .ok (s,o,xs) ∧
      DriverNoLibraries.Regular disk s.files ∧ SystemLink.Resolved.shareds xs = [] ∧
      LinkFinish.Extends b out ∧ File.open b (Places.startup w) = .ok f ∧ Directory f.view ∧
      (report disk s c).files = Chosen.numbered paths ∧ (report disk s c).libraries = [] ∧
      LibraryRow (report disk s c) (p.grown extra) ∧
      (Case.mk (p.grown extra) w f).strings 1 =
        (report disk s c).libraries.map (fun n => some (SystemLink.letters n)) ∧
      p.link.source.loads ((Case.mk (p.grown extra) w f).strings 1) = true := by
  obtain ⟨b,ext,ok⟩ := shows
  obtain ⟨w,f,read,dir,none_,test⟩ := means domain ask ok.means
  obtain ⟨_,_,_,s,o,xs,ran,_,_,_,empty,_,files,libs,row⟩ :=
    DriverDirectInputs.selectionRows domain (runOfAsk domain ask) c extra
  refine ⟨s,o,xs,b,w,f,ran,(opened domain ran).1,empty,ext,read,dir,files,libs,row,?_,test⟩
  rw [libs]
  exact none_

#print axioms agreement
#print axioms Selected.directory
#print axioms means
end LinkReference.Equivalence.DriverRawNoDyn
