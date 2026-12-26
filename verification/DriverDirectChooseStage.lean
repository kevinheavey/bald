import DriverDirectChoose
import SystemLinkPrepareProofs
import SelectionStage

/-! A direct evaluation of the GNU reference selection. Keep the potentially
failing checks on definitions, references from notes, and live sections.
COMMON storage may append a synthetic object after the input slots. -/
namespace LinkReference.Equivalence.DriverDirectChoose
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

structure Plain (o : Options) : Prop where
  machine : o.machine = .x86
  gnu : o.lazy = false
  exec : o.kind = .exec
  script : o.script = none
  versions : o.versions.active = false
  defs : o.definitions = []

variable {o : Options} {fs : List ObjectFile} {r : Resolved}

private theorem empty (fs : List ObjectFile) :
    Resolved.shareds (fs.map Input.object) = [] := by
  induction fs <;> simp_all [Resolved.shareds]

private theorem finish (q : SystemLink.Request) (plain : q.source = none) (c : Choosing) :
    let out := q.finish (q.collect c)
    out.2 = none ∧ out.1.files = c.files ∧ out.1.libraries = c.libraries := by
  obtain ⟨_,noted,_⟩ := q.collect_noted c
  unfold SystemLink.Request.finish
  dsimp only
  rw [plain]
  exact ⟨rfl,noted.same.1,noted.same.2.2.1⟩

/-- Reserve layout names and apply the command's symbol policies. -/
def names (o : Options) (fs : List ObjectFile) : Result Resolved := do
  let q := request o
  let c ← objects q fs
  let r := (q.finish (q.collect c)).1
  r.adjust {o with interp := none}

theorem names_order (h : Plain o) (ok : names o fs = .ok r) :
    r.files.toList = fs ∧ r.libraries = #[] := by
  unfold names at ok
  obtain ⟨c,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨files,libs⟩ := ordered (q := request o) h.machine chosen
  obtain ⟨_,same,kept⟩ := finish (request o) h.script c
  unfold Resolved.adjust at ok
  obtain ⟨_,assigned,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  simp only [h.defs,List.foldlM_nil] at assigned
  cases assigned
  exact ⟨(congrArg Array.toList same).trans files,kept.trans libs⟩

private theorem resolution (h : Plain o) (fs : List ObjectFile) :
    resolve o (supplied o (fs.map Input.object)) =
      (objects (request o) fs).map (fun c => (request o).finish ((request o).collect c)) := by
  simp [resolve,supplied,h.machine,h.gnu,Resolved.run,
    search (q := request o) h.machine h.script]
  cases objects (request o) fs <;> rfl

private theorem checked (h : Plain o) (libs : r.libraries = #[]) (fs : List ObjectFile) :
    closed o (fs.map Input.object) r = r.answered o := by
  have complete : r.complete false (!false && !o.gc) (fs.map Input.object) o.ignored = .ok () := by
    simp [Resolved.complete,Resolved.around,Resolved.indirect,empty,libs]
  have consistent : r.consistent = .ok () := by
    unfold Resolved.consistent
    rw [libs]
    rfl
  unfold closed
  simp only [h.gnu,complete,consistent,libs]
  split <;> cases r.answered o <;> cases o.alone <;> rfl

def bare (o : Options) (r : Resolved) : Fate :=
  ⟨{o with interp := none},Linkage.make {r with outside := []},none⟩

private theorem finalNames (h : Plain o) (r : Resolved) (fs : List ObjectFile) :
    Fate.make {o with interp := none}
      (Thunk.add {o with interp := none} (Linkage.make (r.surround o.lazy (fs.map Input.object)))) =
      bare o r := by
  have around : r.around o.lazy (fs.map Input.object) = [] := by
    simp [Resolved.around,Resolved.indirect,empty,h.gnu]
  unfold Resolved.surround
  rw [around]
  have noThunk (l : Linkage) : Thunk.add {o with interp := none} l = l := by
    unfold Thunk.add
    simp only [h.machine]
    rfl
  rw [noThunk]
  have make (v : Options) (l : Linkage) (s : v.script = none) :
      Fate.make v l = ⟨v,l,none⟩ := by
    unfold Fate.make
    rw [s]
    rfl
  exact make _ _ h.script

theorem settle (h : Plain o) (fs : List ObjectFile) :
    settleNames o (fs.map Input.object) = (do
      let r ← names o fs
      r.answered {o with interp := none}
      return (bare o r,r.index)) := by
  unfold settleNames names
  rw [resolution h]
  dsimp only
  cases chosen : objects (request o) fs with
  | error => rfl
  | ok c =>
    obtain ⟨_,libs⟩ := ordered (q := request o) h.machine chosen
    obtain ⟨script,_,same⟩ := finish (request o) h.script c
    generalize eq : (request o).finish ((request o).collect c) = pair at *
    obtain ⟨base,s⟩ := pair
    change s = none at script
    subst s
    have loader : o.loader base = none := by
      simp [Options.loader,h.gnu,h.exec,show base.libraries = #[] from same.trans libs]
    simp only [Except.map,Bind.bind,Except.bind,eq,loader]
    have opts : {o with script := none, interp := none} = {o with interp := none} := by
      rw [← h.script]
    rw [opts]
    cases adjusted : base.adjust {o with interp := none} with
    | error => rfl
    | ok t =>
      have ok : names o fs = .ok t := by
        unfold names
        simp only [chosen,Bind.bind,Except.bind,eq]
        exact adjusted
      have plain : Plain {o with interp := none} :=
        ⟨h.machine,h.gnu,h.exec,h.script,h.versions,h.defs⟩
      simp only [checked plain (names_order h ok).2]
      cases t.answered {o with interp := none} with
      | error => rfl
      | ok u =>
        have loc (a : Resolved) : a.localize {o with interp := none} = .ok a := by
          simp [Resolved.localize,h.versions]
          rfl
        simp only [loc,finalNames h]
        rfl

/-- One gather. GNU selection cannot enter the lazy release and retry branch. -/
def direct (o : Options) (fs : List ObjectFile) (ns : List Nat) : Result Selection := do
  let r ← names o fs
  r.answered {o with interp := none}
  let x := bare o r
  let atoms ← gather x r.index
  return ⟨x.options,x.link,atoms.toArray,.ofList ns,[]⟩

theorem choose (h : Plain o) (fs : List ObjectFile) (ns : List Nat) :
    Chosen.choose o (fs.map Input.object) ns = direct o fs ns := by
  unfold Chosen.choose direct
  rw [settle h]
  cases names o fs with
  | error => rfl
  | ok t =>
    simp only [Bind.bind,Except.bind]
    cases t.answered {o with interp := none} with
    | error => rfl
    | ok u =>
      have once (atoms : List Atom) : (bare o t).release (fs.map Input.object) atoms = none := by
        simp [Fate.release,bare,h.gnu]
      simp only [Pure.pure,Except.pure,trim,Bind.bind,Except.bind,once]
      cases gather (bare o t) t.index <;> rfl

theorem slots (h : Plain o) {ns : List Nat} {p : Selection}
    (ok : Chosen.choose o (fs.map Input.object) ns = .ok p) :
    p.options = {o with interp := none} ∧ p.link.source.libraries = #[] ∧
    p.link.source.outside = [] ∧
    ∀ i : Nat, i < fs.length → p.link.source.files[i]? = fs[i]? := by
  rw [choose h] at ok
  unfold direct at ok
  obtain ⟨t,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨files,libs⟩ := names_order h chosen
  have stored := Linkage.allocate_stored {t with outside := []}
  refine ⟨rfl,stored.libraries.trans libs,stored.outside,fun i hi => ?_⟩
  rw [← files] at hi ⊢
  rw [Array.getElem?_toList]
  exact stored.files i (by simpa using hi)

#print axioms names_order
#print axioms settle
#print axioms choose
#print axioms slots
end LinkReference.Equivalence.DriverDirectChoose
