import SelectionStage
import VersionLocalize
import SystemLinkChosenProofs

/-! A selection after localization. This checks the conclusion required of
a chosen report, without asserting that a Rust link has produced it. -/
namespace SystemLink.VersionRules
open Std Stages Meaning VersionDecisions

/-- A report satisfying the claim's soundness conclusion must contain each
export, including its default bit. Growth adds atoms without changing names. -/
theorem required {p : Selection} {c : Chosen} {extra : List Section}
    (fits : c.Fits (p.grown extra)) {k : Key} (mem : k ∈ exported p.options p.link) :
    Chosen.exportOf p k ∈ c.exports := by
  have ok : (c.misexported (p.grown extra)).isEmpty = true :=
    fits _ (List.getElem_mem (l := c.conditions (p.grown extra)) (n := 4) (by simp [Chosen.conditions]))
  have left := (List.append_eq_nil_iff.mp (List.isEmpty_iff.mp ok)).1
  have inside : Chosen.exportOf (p.grown extra) k ∈
      (HashSet.ofList ((exported p.options p.link).map (Chosen.exportOf (p.grown extra)))).toList := by
    simp only [HashSet.mem_toList,HashSet.mem_ofList,List.contains_iff_mem]
    exact List.mem_map_of_mem mem
  have found := List.filter_eq_nil_iff.mp left _ inside
  have same : Chosen.exportOf (p.grown extra) k = Chosen.exportOf p k := rfl
  simpa [same] using found

/-- Visibility is checked only for entries supplied by the report. -/
theorem reported {p : Selection} {c : Chosen} {extra : List Section}
    (fits : c.Fits (p.grown extra)) {k : Key} (mem : k ∈ exported p.options p.link)
    {v : Nat} (seen : c.visibility[p.link.name k]? = some v) :
    v = p.plan.visibility k % 4 := by
  have ok : (c.shown (p.grown extra)).isEmpty = true :=
    fits _ (List.getElem_mem (l := c.conditions (p.grown extra)) (n := 3) (by simp [Chosen.conditions]))
  have found := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp ok) k (exported_exportable mem)
  change ¬ (c.visibility[p.link.name k]?).any (· != p.plan.visibility k % 4) = true at found
  simpa [seen] using found

/-- These obligations are independent of the permitted extra sections. -/
theorem claim_names {select} (h : Chosen.Claim select) {o inputs named p c}
    (settled : Chosen.Settled o inputs named p) (run : select o inputs = some c)
    {k : Key} (mem : k ∈ exported p.options p.link) :
    Chosen.exportOf p k ∈ c.exports ∧
    ∀ v, c.visibility[p.link.name k]? = some v → v = p.plan.visibility k % 4 := by
  obtain ⟨_,_,fits,_⟩ := h.sound _ _ _ _ _ settled run
  exact ⟨required fits mem,fun _ => reported fits mem⟩

def options : Options := {kind := .shared, versions := cross true, lazy := true}

def obj : ObjectFile := {
  (default : ObjectFile) with
  path := "a.o", machine := .x86,
  sections := #[], symbols := #[default,⟨"n@V",1,1,3,.absolute,7,0,0⟩]}

def source : Resolved := {
  files := #[obj], names := #[#[none,some 0]], dropped := #[{}],
  globals := #[{name := "n@V", owner := .regular 0 1, regular := true, visibility := 3}],
  index := ({} : HashMap String Nat).insert "n@V" 0}

theorem preserved : source.localize options = .ok source := by
  have keep : hidden (cross true) "n@V" = false := by
    simp only [hidden,splitVersion,definedNames,parts]
    exact (cross_node true).2.1
  change Except.ok {source with globals := source.globals.map (revise source (cross true))} = _
  have one : revise source (cross true) source.globals[0]! = source.globals[0]! := by
    change (if false then _ else if hidden (cross true) "n@V" then _ else _) = _
    rw [keep]
    rfl
  have arr : source.globals.map (revise source (cross true)) = source.globals := by
    change (#[source.globals[0]!]).map _ = #[source.globals[0]!]
    simp [one]
  rw [arr]

def selected : Selection := {options, link := ⟨source,#[1]⟩, atoms := #[], named := .ofList [0]}

def report (nondefault : Bool) (visibility : Nat) : Chosen :=
  {files := [("a.o",0)], homes := ({} : HashMap String Home).insert "n@V" (.absolute 7),
   visibility := ({} : HashMap String Nat).insert "n@V" visibility,
   exports := .ofList [("n",some ("V",nondefault))]}

theorem exportable_keys : exportable options selected.link = [0] := by
  change exportable options ⟨source,#[1]⟩ = [0]
  unfold exportable exportedFor
  have one : List.range source.globals.size = [0] := rfl
  simp only [show options.static = false from rfl,Bool.false_eq_true,↓reduceIte,one,List.filter_cons,List.filter_nil]
  apply ite_eq_left
  change (true && (!CoreLink.Split.has "n@V" '@' || "n@V" == "n@V") && true) = true
  simp

theorem exported_keys : exported options selected.link = [0] := exportable_keys

theorem export_key : Chosen.exportOf selected 0 = ("n",some ("V",true)) := by
  change ((splitVersion "n@V").1,(ownVersion selected.plan 0).filter (!·.1.isEmpty)) = _
  have tag : ownVersion selected.plan 0 = some ("V",true) := by
    have row : selected.plan.link.definition 0 = some (0,obj.symbols[1]!) := rfl
    unfold ownVersion
    rw [row]
    dsimp only
    have split : (obj.symbols[1]!).name.splitOn "@" = ["n","V"] := parts
    rw [split]
    rfl
  rw [tag,splitVersion,parts]
  rfl

theorem roots : Chosen.roots selected = [0] := by
  unfold Chosen.roots
  change ["_start","_init","_fini"].filterMap (source.index[·]?) ++ exported options selected.link = _
  rw [exported_keys]
  simp [source]

theorem offered : (report true 3).offered selected = [0] := by
  unfold Chosen.offered
  rw [show exportable selected.options selected.link = [0] from exportable_keys,List.filter_cons,export_key]
  simp [report]

theorem fits : (report true 3).Fits selected := by
  have files : (report true 3).sameFiles selected = true := by
    simp [Chosen.sameFiles,selected,source,obj,Chosen.added,Chosen.numbered,report]
  have home : (report true 3).moved selected = [] := by
    unfold Chosen.moved Chosen.used
    rw [roots,offered]
    simp only [show (report true 3).uses selected = [] from rfl,List.map_nil,List.append_nil,List.cons_append,List.nil_append,
      List.filter_cons,List.filter_nil,show selected.link.isGlobal 0 = true from rfl,↓reduceIte]
    have same : ((report true 3).homes[selected.link.name 0]? != some (Chosen.homeIn selected (Chosen.units selected) 0)) = false := by
      change ((report true 3).homes["n@V"]? != some (.absolute 7)) = false
      simp [report]
    simp only [same,Bool.false_eq_true,↓reduceIte]
  have shown : (report true 3).shown selected = [] := by
    unfold Chosen.shown
    rw [show exportable selected.options selected.link = [0] from exportable_keys,List.filter_cons]
    apply ite_eq_right
    change ¬ ((report true 3).visibility["n@V"]?).any (· != 3) = true
    simp [report]
  have exports : (report true 3).misexported selected = [] := by
    unfold Chosen.misexported
    rw [show exported selected.options selected.link = [0] from exported_keys,show exportable selected.options selected.link = [0] from exportable_keys,List.map_cons,export_key]
    simp [report,List.filter_eq_nil_iff]
  have lost : (report true 3).lost selected = [] := by
    unfold Chosen.lost
    rw [roots,offered]
    rfl
  have libs : (report true 3).sameLibraries selected = true := by decide +kernel
  simp [Chosen.Fits,Chosen.conditions,files,home,shown,exports,lost,libs]

/-- The actual existential conclusion of Claim.sound for this selection.
There are no sections to add for an absolute definition. -/
theorem witness :
    source.localize options = .ok selected.link.source ∧
    ∃ extra, selected.allows extra = true ∧ (report true 3).Fits (selected.grown extra) ∧
      (report true 3).Within (selected.grown extra) := by
  refine ⟨preserved,[],rfl,?_,?_⟩
  · have same : selected.grown [] = selected := by
      simp [Selection.grown,selected,source,obj]
    rw [same]
    exact fits
  · intro f n _ keep
    unfold Chosen.keeps Chosen.keepsIn at keep
    dsimp only at keep
    split at keep
    · simp [report] at keep
    · simp [report] at keep

theorem flipped (extra : List Section) : ¬ (report false 3).Fits (selected.grown extra) := by
  intro h
  have bad := required h (k := 0) (show 0 ∈ exported options selected.link by rw [exported_keys]; simp)
  rw [export_key] at bad
  simp [report] at bad

theorem changed (extra : List Section) : ¬ (report true 0).Fits (selected.grown extra) := by
  intro h
  have bad := reported h (k := 0) (show 0 ∈ exported options selected.link by rw [exported_keys]; simp)
    (v := 0) (by change (report true 0).visibility["n@V"]? = some 0; simp [report])
  change 0 = 3 at bad
  contradiction

end SystemLink.VersionRules
