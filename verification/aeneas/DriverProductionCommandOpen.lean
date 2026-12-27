import DriverProductionCommand
import BaldDriver

/-! The concrete arguments function at the openInputs slot. No search
or script is needed for these operands. Occurrences are kept in order. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open Aeneas Aeneas.Std Result bald_args
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverStripParity
open CommandOptions CommandInputs CommandFiles CommandOpens

variable {disk : Files} {strip : Bool} {paths : List String}
variable {σ : Type} [Foreign σ]

/-- The regular object check excludes a library script even if the ELF
reader will later reject some section of this object. -/
theorem binary {p : String} (direct : Direct disk p) : ∀ t, ¬ Script disk p t := by
  obtain ⟨b,read,_,raw⟩ := direct.read
  simp only [regular,header,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at raw
  obtain ⟨size,_,_,elf,_⟩ := raw
  have room : 0 < b.size := by omega
  have first : b.data[0]? = some 127 := by
    have magic : Relr.Elf.number b 0 4 = 0x464c457f := eq_of_beq elf
    change Relr.Elf.bytes b 0 + 256 * Relr.value
      [Relr.Elf.bytes b 1,Relr.Elf.bytes b 2,Relr.Elf.bytes b 3] = _ at magic
    rw [Relr.Elf.bytes,dite_eq_left room] at magic
    rw [Array.getElem?_eq_getElem (show 0 < b.data.size from room)]
    apply congrArg some
    apply UInt8.toNat_inj.mp
    change (b.get 0 room).toNat = 127
    have := UInt8.toNat_lt (b.get 0 room)
    omega
  intro t script
  unfold Script ScriptSource.libraryScript at script
  obtain ⟨_,again,script⟩ := System.snap_ok.mp script
  cases read.symm.trans again
  have eq : ScriptSource.scriptText b = some t := Except.ok.inj script
  simp [ScriptSource.scriptText,first] at eq

/-- No bracket, lazy member, or script-applied file in the parser's flat list. -/
theorem straight {js xs n} (closed : Closed js xs n) (same : paths.map item = js) :
    List.Forall₂ (fun i p => Is 0 i (p,DriverStripParity.flags,false)) xs paths := by
  induction closed generalizing paths with
  | nil =>
    have empty := List.map_eq_nil_iff.mp same
    subst paths
    exact .nil
  | file _ file ih =>
    obtain ⟨a,b,rfl,front,back⟩ := List.map_eq_append_iff.mp same
    obtain ⟨p,rfl,eq⟩ := List.map_eq_singleton_iff.mp back
    unfold item at eq
    cases eq
    exact List.rel_append (ih front) (.cons file .nil)
  | bracket _ _ apart _ _ _ =>
    obtain ⟨_,_,_,_,back⟩ := List.map_eq_append_iff.mp same
    obtain ⟨p,_,eq⟩ := List.map_eq_singleton_iff.mp back
    unfold item at eq
    cases eq
    exact (apart _ _ rfl).elim

theorem ordered {b : Bald σ} (c : Carries (scanned strip paths) b) :
    List.Forall₂ (fun i p => Is 0 i (p,DriverStripParity.flags,false)) b.input.inputs.val paths := by
  obtain ⟨done,rest,n,e,closed,tail,_⟩ := c.inputs.items
  have empty : rest = [] := List.eq_nil_of_length_eq_zero tail.length_eq
  rw [e,empty,List.append_nil]
  exact straight closed rfl

def given (disk : Files) (p : String) : BaldStage.Given :=
  ⟨p,false,(disk.read p).getD ByteArray.empty⟩

def leavesOf (disk : Files) (paths : List String) : List (Sequence.Tree BaldStage.Given) :=
  paths.map fun p => .leaf (given disk p)

theorem openAll (S : Searches disk) {xs} (direct : ∀ p ∈ paths, Direct disk p)
    (ordered_ : List.Forall₂ (fun i p => Is 0 i (p,DriverStripParity.flags,false)) xs paths) :
    ∃ gs, Chain (Opened S) [] xs gs [] ∧ tree (xs.zip gs) = .ok (leavesOf disk paths) := by
  induction ordered_ with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons i p is ps current _ ih =>
    have hd := direct p List.mem_cons_self
    obtain ⟨gs,chain,made⟩ := ih (fun q m => direct q (List.mem_cons_of_mem _ m))
    obtain ⟨b,_,read,_⟩ := hd.read
    let g := Got.file ⟨p,b⟩
    have picked : Picked S [] i p := by
      have names : Names i.kind p := current.names
      unfold Picked
      generalize i.kind = k at names ⊢
      cases names with
      | file text _ => exact text
      | library =>
        have bad := firstLetter hd
        rw [String.toList_append] at bad
        change false = true at bad
        contradiction
    have wh : i.whole_archive = false := (congrArg ScriptSource.Flags.whole current.settings).symm
    have group : CommandOpens.number (i,g) = 0 := current.group
    refine ⟨g::gs,.cons ⟨p,1,picked,.inl ⟨b,read,binary hd,rfl,rfl⟩⟩ chain,?_⟩
    have one : tree [(i,g)] = .ok [.leaf (given disk p)] := by
      change (do
        let ts ← [ [(i,g)] ].mapM bracket
        pure ts.flatten : LinkObjects.ResultOf _) = _
      simp [List.mapM_cons,bracket,group,wh,g,Got.trees,leaf,given,read,Bind.bind,Except.bind,pure,Except.pure]
    exact tree_join (fun x m y _ => by rw [List.mem_singleton.mp m]; simp [joined,group]) one made

/-- The existing argument stage requires Fits for its search interface.
Only the construction of that interface uses it. -/
theorem arguments (d : CommandClaim.Driver σ) (fit : Fits disk) (h : Domain disk (argv strip paths)) :
    CommandClaim.arguments d disk (argv strip paths) = some (projected strip paths,leavesOf disk paths) := by
  obtain ⟨b,took,c,_,_,same⟩ := read d h
  obtain ⟨gs,found,made⟩ := openAll (d.look fit b []) (operands h) (ordered c)
  have run : CommandClaim.Runs d disk (argv strip paths) (projected strip paths,leavesOf disk paths) :=
    ⟨b,[],gs,took,⟨fit,[],found⟩,made,same.symm⟩
  have ex : ∃ p, CommandClaim.Runs d disk (argv strip paths) p := ⟨_,run⟩
  rw [CommandClaim.arguments,dite_eq_left ex]
  exact congrArg some (ex.choose_spec.unique run)

/-- Install the argument operation in an otherwise arbitrary driver.
The result includes the policy fields read from the same parser run. -/
theorem openInputs {ρ : Type} [bald_output_apply_types.Foreign ρ] {i : BaldStage.Inner}
    (c : LinkRoutes.Calls (i.types ρ)) (d : CommandClaim.Driver σ)
    (installed : c.openInputs = CommandClaim.arguments d)
    (fit : Fits disk) (h : Domain disk (argv strip paths)) :
    c.openInputs disk (argv strip paths) = some (projected strip paths,leavesOf disk paths) ∧
    ∃ x, CommandAsked.read d disk (argv strip paths) = some x ∧ Policy x := by
  obtain ⟨_,_,_,seen,good,_⟩ := read d h
  exact ⟨by rw [installed]; exact arguments d fit h,_,seen,good⟩

#print axioms binary
#print axioms straight
#print axioms ordered
#print axioms openAll
#print axioms arguments
#print axioms openInputs
end LinkReference.Equivalence.DriverProductionCommand
