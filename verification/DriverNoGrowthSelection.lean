import SelectionStage
import SystemLinkPrepareProofs

/-! Track section numbers through the reference choice, including adaptation and instruction edits.
The only input invariant needed here is about the section headers of the selected files.
The proof also works for repeated paths and for candidate sections in synthetic files. -/
namespace LinkReference.Equivalence.DriverNoGrowth
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)

def Numbered (r : Resolved) : Prop :=
  ∀ f n, Live.candidate r f n = true → (Live.at' r f n).index = n

def position (a : Atom) : Section := (a.file,a.data.index)

/-- The facts used by growth. In particular, the inclusion in the last field is only
for ordinary sections. A frame section can disappear even with collection off. -/
structure Selected (p : Selection) : Prop where
  off : p.options.gc = false
  numbered : Numbered p.link.source
  source : ∀ a ∈ p.atoms, Live.candidate p.link.source a.file a.data.index = true ∧
    (Live.at' p.link.source a.file a.data.index).name = a.data.name
  ordinary : ∀ f n, Live.Ordinary p.link.source f n → (f,n) ∈ p.sections

private theorem fitted {xs ys : List Atom} (h : Choosing.Pairs Fitted xs ys) :
    ys.map (fun a => (position a,a.data.name)) = xs.map (fun a => (position a,a.data.name)) := by
  induction h with
  | nil => rfl
  | cons fit _ ih => simp only [List.map_cons,position,fit.file,fit.index,fit.name] at *; rw [ih]

private theorem headers {l : Linkage} {stays : Nat → Nat → Prop} {out : List (Section × Atom)}
    (sel : Live.Selection l stays out) (nums : Numbered l.source) {s : Section} {a : Atom}
    (mem : (s,a) ∈ out) : position a = s ∧ a.data.name = (Live.at' l.source s.1 s.2).name := by
  obtain ⟨file,cand⟩ := sel.files _ mem
  have idx := nums _ _ cand
  by_cases frame : Frames.named (Live.at' l.source s.1 s.2) = true
  · obtain ⟨rs,keep,_,_,_,same,_⟩ := sel.frames _ _ (Live.candidate_place cand) cand frame
    rw [same a mem]
    exact ⟨Prod.ext rfl idx,rfl⟩
  · have copy := sel.copied _ mem (by simpa using frame)
    exact ⟨Prod.ext file (congrArg Contribution.index copy |>.trans idx),congrArg Contribution.name copy⟩

theorem mem_sections {p : Selection} {s : Section} :
    s ∈ p.sections ↔ ∃ a ∈ p.atoms, position a = s := by
  simp [Selection.sections,Std.HashSet.ofArray_eq_ofList,position]

theorem gathered {fate : Fate} {index : Std.HashMap String Nat} {atoms : List Atom}
    (ok : gather fate index = .ok atoms) (off : fate.options.gc = false)
    (nums : Numbered fate.link.source) (named : Std.HashSet Nat) :
    Selected ⟨fate.options,fate.link,atoms.toArray,named,[]⟩ := by
  obtain ⟨out,pairs,sel⟩ := gather_sections ok
  have rows := fitted pairs
  rw [List.map_map] at rows
  refine ⟨off,nums,?_,?_⟩
  · intro a mem
    have key := List.mem_map_of_mem (f := fun b : Atom => (position b,b.data.name)) (List.mem_toArray.mp mem)
    rw [rows] at key
    obtain ⟨⟨s,b⟩,listed,eq⟩ := List.mem_map.mp key
    obtain ⟨pos,name⟩ := headers sel nums listed
    change (position b,b.data.name) = (position a,a.data.name) at eq
    rw [pos,name] at eq
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    exact ⟨(sel.files _ listed).2,same⟩
  · intro f n ordinary
    have listed := (sel.sections f n ordinary).mpr (by simp [off])
    have key := List.mem_map_of_mem (f := (fun b : Atom => (position b,b.data.name)) ∘ Prod.snd) listed
    rw [← rows] at key
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp key
    exact mem_sections.mpr ⟨a,List.mem_toArray.mpr mem,(congrArg Prod.fst eq).trans (headers sel nums listed).1⟩

private theorem settled_gc {o : Options} {inputs : List Input} {fate : Fate} {index : Std.HashMap String Nat}
    (ok : settleNames o inputs = .ok (fate,index)) : fate.options.gc = o.gc := by
  unfold settleNames at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    split <;> rfl
  · rfl

/-- Start at the actual choice on opened inputs. No scan or success of a writer is needed. -/
theorem selected {o : Options} {inputs : List Input} {named : List Nat} {p : Selection}
    (ok : Chosen.choose o inputs named = .ok p) (off : o.gc = false)
    (nums : Numbered p.link.source) : Selected p := by
  unfold Chosen.choose at ok
  obtain ⟨⟨first,index⟩,settle,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨run,_,same⟩ := trim_exact trimmed
  exact gathered run (by rw [same.options,settled_gc settle,off]) nums _

end LinkReference.Equivalence.DriverNoGrowth
