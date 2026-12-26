import DriverNoGrowthInputs

/-! Two regular inputs with identical paths. Section 1 of the second file is
unloaded, so its live contribution has index 2. The frame control adds just a terminator. -/
namespace LinkReference.Equivalence.DriverNoGrowth.Examples
open SystemLink SystemLink.Meaning SystemLink.Stages

private def options : Options := {fixed := true}

private def first : ObjectFile := { (default : ObjectFile) with
  machine := .x86, path := "same.o"
  sections := #[default,⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩]
  symbols := #[default,⟨"_start",1,2,0,.inside 1,0,1,0⟩] }

private def second (frame : Bool) : ObjectFile := { first with
  symbols := #[default]
  sections := #[default,⟨1,".debug",1,0,1,0,0,0,.empty,#[]⟩,
    ⟨2,".data",1,3,1,1,0,0,⟨#[7]⟩,#[]⟩] ++
    if frame then #[⟨3,".eh_frame",1,2,4,4,0,0,⟨#[0,0,0,0]⟩,#[]⟩] else #[] }

private def run (frame : Bool) :=
  Chosen.choose options [.object first,.object (second frame)] [0,1]

private def report : Chosen := { kept := .ofList [(("same.o",0),1),(("same.o",1),2)] }

private def headers (p : Selection) : Bool :=
  (Live.places p.link.source).all fun (f,n) =>
    let d := Live.at' p.link.source f n
    d.index == n && !Frames.named d

private def check (frame : Bool) : Bool :=
  match run frame with
  | .error _ => false
  | .ok p =>
    let extra := report.extra p
    let q := p.grown extra
    let before := #[(0,1),(1,2)]
    p.options.static && p.options.machine == .x86 && !p.options.gc &&
      Chosen.units q == #[("same.o",0),("same.o",1)] &&
      extra.isEmpty && p.allows extra && !p.allows [(1,2)] &&
      p.atoms.map position == before &&
      q.atoms.map position == (if frame then before.push (1,3) else before)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashSet.ofArray_eq_ofList

private theorem regular : (match run false with
    | .error _ => false
    | .ok p => headers p && p.options.static && p.options.machine == .x86 && p.atoms.size == 2) = true := by
  cbv

theorem nonempty : ∃ p, run false = .ok p ∧ p.options.static = true ∧ p.options.machine = .x86 ∧
    p.atoms.size = 2 ∧ Selected p ∧ Frameless p.link.source ∧ p.grown (report.extra p) = p := by
  have ok := regular
  cases result : run false with
  | error e => rw [result] at ok; cases ok
  | ok p =>
    rw [result] at ok
    simp only [headers,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨rows,static⟩,machine⟩,size⟩ := ok
    have nums : Numbered p.link.source := fun f n cand =>
      (rows (f,n) ((Live.mem_places _).mpr (Live.candidate_place cand))).1
    have plain : Frameless p.link.source := fun f n cand =>
      (rows (f,n) ((Live.mem_places _).mpr (Live.candidate_place cand))).2
    have h := selected (o := options) result rfl nums
    exact ⟨p,rfl,static,machine,size,h,plain,h.unchanged report plain⟩

#guard check false
#guard check true

#print axioms nonempty
#print axioms selected
#print axioms of_asks
#print axioms Selected.unique
#print axioms Selected.at_index
#print axioms Selected.within
#print axioms Selected.unchanged
#print axioms chose

end LinkReference.Equivalence.DriverNoGrowth.Examples
