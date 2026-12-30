import SelectionStage
import SystemLinkPrepareProofs

/-! The visibility condition of selection. Static links have no exported keys.
We also compare regular definitions before that filter, and prove the row
for exports where a wrong value would actually be observable. -/
namespace DriverVisibilityFit
open Std SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)

/-- The ordering in bald-resolve-types::merge_visibility. -/
def strength : Nat → Nat
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | _ => 0

def merge (old incoming : Nat) : Nat :=
  if strength incoming > strength old then incoming else old

theorem merge_strict {a b : Nat} (ha : a < 4) (hb : b < 4) :
    merge a b = strict a b := by
  have cases4 : ∀ n : Nat, n < 4 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases4 a ha with rfl | rfl | rfl | rfl <;>
    rcases cases4 b hb with rfl | rfl | rfl | rfl <;> rfl

abbrev Table := HashMap String Nat

def step (m : Table) (n : Note) : Table :=
  m.insert n.name (merge (m.getD n.name 0) n.visibility)

def collect (ns : List Note) : Table := ns.foldl step {}

def Encoded (ns : List Note) : Prop := ∀ n ∈ ns, n.visibility < 4

private theorem lookup (ns : List Note) (name : String) (ok : Encoded ns)
    (m : Table) (small : m.getD name 0 < 4) :
    (ns.foldl step m).getD name 0 =
      (ns.filter (·.name == name)).foldl (fun v n => strict v n.visibility) (m.getD name 0) := by
  induction ns generalizing m with
  | nil => rfl
  | cons n ns ih =>
    have bound := ok n (by simp)
    have tail : Encoded ns := fun t ht => ok t (by simp [ht])
    have atName : (step m n).getD name 0 =
        if n.name == name then merge (m.getD name 0) n.visibility else m.getD name 0 := by
      by_cases h : n.name = name <;>
        simp [step,HashMap.getD_eq_getD_getElem?,HashMap.getElem?_insert,h]
    have next : (step m n).getD name 0 < 4 := by
      rw [atName]
      unfold merge
      split
      · split <;> assumption
      · exact small
    rw [List.foldl_cons,ih tail _ next,atName,merge_strict small bound,List.filter_cons]
    split <;> rfl

theorem lookup_noted {ns : List Note} (ok : Encoded ns) (name : String) :
    (collect ns).getD name 0 = noted ns name := by
  simpa [collect,noted] using lookup ns name ok {} (by simp)

/-- Even a non-exported, hidden or internal row participates in collection. -/
theorem collected {c : Choosing} {roots : List String} {k : Nat} {g : Global}
    (ok : Encoded (Resolved.notes c roots))
    (atKey : (Resolved.collect c roots).globals[k]? = some g) :
    (collect (Resolved.notes c roots)).getD g.name 0 = g.visibility := by
  rw [lookup_noted ok, (Resolved.collect_noted c roots).1.visible atKey]

/-- A positive threshold detects a constraint at least this restrictive.
This ignores extra default notes interned while resolving the command. -/
private theorem threshold (ns : List Note) (v t : Nat) :
    let strong := fun x : Nat => 0 < x ∧ x ≤ t
    strong (ns.foldl (fun a n => strict a n.visibility) v) ↔
      strong v ∨ ∃ n ∈ ns, strong n.visibility := by
  induction ns generalizing v with
  | nil => simp
  | cons n ns ih =>
    simp only [List.foldl_cons,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    simp only [strict,beq_iff_eq]
    rw [← or_assoc]
    apply or_congr_left
    repeat' split
    all_goals omega

private theorem sameNotes {xs ys : List Note}
    (same : ∀ n : Note, n ≠ {name := n.name} → (n ∈ xs ↔ n ∈ ys)) (name : String) :
    noted xs name = noted ys name := by
  have test (ns : List Note) (t : Nat) :
      (0 < noted ns name ∧ noted ns name ≤ t) ↔
        ∃ n ∈ ns, n.name = name ∧ 0 < n.visibility ∧ n.visibility ≤ t := by
    simpa [noted,List.mem_filter,and_assoc] using threshold (ns.filter (·.name == name)) 0 t
  have both (t : Nat) : (0 < noted xs name ∧ noted xs name ≤ t) ↔
      (0 < noted ys name ∧ noted ys name ≤ t) := by
    rw [test,test]
    have nz (n : Note) (h : 0 < n.visibility) : n ≠ {name := n.name} := by
      intro eq
      have e := congrArg Note.visibility eq
      exact (Nat.ne_of_gt h) e
    exact ⟨fun ⟨n,m,a,b,d⟩ => ⟨n,(same n (nz n b)).mp m,a,b,d⟩,
      fun ⟨n,m,a,b,d⟩ => ⟨n,(same n (nz n b)).mpr m,a,b,d⟩⟩
  have := both (noted xs name)
  have := both (noted ys name)
  omega

variable {p : Selection} {c : Chosen} {o : Options} {named : List Nat}

/-- A version script may further hide a definition. This statement ranges
over every regular owner, including those omitted from the export list. -/
def RegularRows (p : Selection) (ns : List Note) : Prop :=
  ∀ (k : Nat) (g : Global), p.link.source.globals[k]? = some g → ∀ f i, g.owner = .regular f i →
    g.visibility = noted ns g.name ∨ g.visibility = strict (noted ns g.name) 2

private theorem staticOptions {inputs : List Input} {first : Fate} {index : HashMap String Nat}
    (run : settleNames o inputs = .ok (first,index)) (st : o.static = true) :
    first.options.static = true := by
  unfold settleNames at run
  obtain ⟨⟨r,script⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  cases run
  have next : ({o with script, interp := o.loader r} : Options).static = true := by
    simp [Options.static] at st
    simp [Options.static,Options.loader,st.1,st.2]
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    split <;> exact next
  · exact next

/-- Obtain the actual notes of a successful GNU x86-64 choice. -/
theorem choice {inputs : List Input} (machine : o.machine = .x86) (gnu : o.lazy = false)
    (defs : o.definitions = []) (run : Chosen.choose o inputs named = .ok p) :
    (o.static = true → p.options.static = true) ∧
    ∃ m ch es, (asking o m).Chooses inputs ch es ∧
      RegularRows p (Resolved.notes ch (request o).wanted) := by
  unfold Chosen.choose at run
  obtain ⟨⟨first,index⟩,settle,run⟩ := bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trim,run⟩ := bind_ok.mp run
  cases run
  obtain ⟨m,files,ch,es,log,search,selected,_,⟨marks,_⟩,rows⟩ := settleNames_exact settle
  simp [Searched,gnu,supplied,machine] at search
  subst files
  obtain ⟨_,_,kept⟩ := trim_exact trim
  refine ⟨?_,m,ch,es,selected,?_⟩
  · change o.static = true → last.options.static = true
    rw [kept.options]
    exact staticOptions settle
  intro k g atKey f i own
  obtain ⟨h,hh,eq,owner⟩ := kept.globals atKey
  have orig : h.owner = .regular f i := by
    rw [own] at owner
    grind only
  have same : g = h := by rw [eq,own,← orig]
  subst g
  have vis := (rows k h hh).visible
  rw [sameNotes marks] at vis
  simpa [orig,defs] using vis

/-- The report can omit names, as allowed by shown. Each value it does
report must come from the independent strength fold for that spelling. -/
def Agreement (c : Chosen) (ns : List Note) : Prop :=
  ∀ (name : String) (v : Nat), c.visibility[name]? = some v → (collect ns)[name]? = some v

def Row (c : Chosen) (p : Selection) : Prop :=
  ∀ row ∈ c.conditions p, row.1 = "visibility" → row.2 = true

theorem row_iff : Row c p ↔ c.shown p = [] := by
  simp [Row,Chosen.conditions]

/-- The extra hidden constraint can never yield DEFAULT or PROTECTED. -/
private theorem observable {v w : Nat} (visible : v = 0 ∨ v = 3)
    (h : v = w ∨ v = strict w 2) : v = w := by
  simp [strict] at h
  split at h <;> omega

theorem shown {ns : List Note} (rows : RegularRows p ns) (ok : Encoded ns)
    (agree : Agreement c ns)
    (regular : ∀ k ∈ exportable p.options p.link,
      ∃ f i, p.link.source.globals[k]!.owner = .regular f i) :
    c.shown p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k mem
  obtain ⟨key,bad⟩ := List.mem_filter.mp mem
  obtain ⟨f,i,owner⟩ := regular k key
  unfold exportable exportedFor at key
  split at key
  · cases key
  obtain ⟨range,check⟩ := List.mem_filter.mp key
  have lt := List.mem_range.mp range
  let g := p.link.source.globals[k]!
  have atKey : p.link.source.globals[k]? = some g := by simp [g,lt]
  have visible : g.visibility = 0 ∨ g.visibility = 3 := by
    simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq] at check
    exact check.1.1.1
  have vis := observable visible (rows k g atKey f i owner)
  have global : p.link.isGlobal k = true := by simp [Linkage.isGlobal,lt]
  change (c.visibility[p.link.name k]?).any (· != p.plan.visibility k % 4) = true at bad
  simp only [Linkage.name,Selection.plan,Plan.visibility,global,ite_true] at bad
  change (c.visibility[g.name]?).any (· != g.visibility % 4) = true at bad
  cases found : c.visibility[g.name]? with
  | none => simp [found] at bad
  | some v =>
    have value := lookup_noted ok g.name
    rw [HashMap.getD_eq_getD_getElem?,agree _ _ found,← vis] at value
    have eq : v = g.visibility := value
    simp [found,eq,Nat.mod_eq_of_lt (show g.visibility < 4 by omega)] at bad

/-- Static regular inputs. Keep the pre-export comparison in the conclusion,
so the result also tests the merge on definitions invisible to shown. -/
theorem staticRegular {files : List ObjectFile}
    (machine : o.machine = .x86) (gnu : o.lazy = false) (defs : o.definitions = [])
    (run : Chosen.choose o (files.map Input.object) named = .ok p)
    (st : o.static = true)
    (report : ∀ m ch es, (asking o m).Chooses (files.map Input.object) ch es →
      Encoded (Resolved.notes ch (request o).wanted) ∧
      Agreement c (Resolved.notes ch (request o).wanted)) :
    c.shown p = [] ∧ Row c p ∧
      ∀ (k : Nat) (g : Global), p.link.source.globals[k]? = some g → ∀ f i, g.owner = .regular f i →
        ∀ v, c.visibility[g.name]? = some v → g.visibility = v ∨ g.visibility = strict v 2 := by
  obtain ⟨preserved,m,ch,es,selected,rows⟩ := choice machine gnu defs run
  obtain ⟨ok,agree⟩ := report m ch es selected
  have empty := shown rows ok agree (by simp [exportable,exportedFor,preserved st])
  refine ⟨empty,row_iff.mpr empty,?_⟩
  intro k g atKey f i owner v found
  have value := lookup_noted ok g.name
  rw [HashMap.getD_eq_getD_getElem?,agree _ _ found] at value
  change v = _ at value
  rw [value]
  exact rows k g atKey f i owner

end DriverVisibilityFit
