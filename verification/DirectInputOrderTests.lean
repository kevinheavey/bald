import DirectInputOrder

/-! Same two symbol-free ELF64 objects as bald-input/tests/direct_input_order.rs.
Run both readers and inspect the path field of every resulting object. -/
namespace DirectInputOrder.Tests
open LinkReference
open CoreLink (Files Snapshot)

def bytes (tag : UInt8) : ByteArray :=
  let fields : List (Nat × UInt8) := [(0,127),(1,69),(2,76),(3,70),(4,2),(5,1),(6,1),
    (16,1),(18,62),(20,1),(40,64),(52,64),(58,64),(60,2),(62,1),(132,3),(152,192),
    (160,1),(176,1),(193,tag)]
  ⟨fields.foldl (fun a x => a.set! x.1 x.2) (Array.replicate 194 0)⟩

def disk : Files where
  read p := if p = "a b.o" then some (bytes 1) else if p = "b.o" then some (bytes 2) else none

def paths := ["b.o","a b.o","b.o"]

theorem direct : ∀ p ∈ paths, Direct disk p := by
  simp only [paths,List.mem_cons,List.not_mem_nil,or_false]
  intro p mem
  rw [or_left_comm,or_self] at mem
  rcases mem with rfl | rfl
  all_goals
    refine ⟨by decide +kernel,by decide +kernel,_,rfl,by decide +kernel⟩

def opened (args : List String) : Option (List String) := do
  let s ← (Command.interpret args : Snapshot _).run disk |>.toOption
  let (src,_) ← (s.job.read : Snapshot _).run disk |>.toOption
  let xs ← (System.openInputs ⟨s.job.finish,{}⟩ src.files : Snapshot _).run disk |>.toOption
  xs.mapM fun
    | .object f => some f.path
    | _ => none

def run (order : List (Fin 3)) :=
  expand disk paths (fun p b => some (p,b)) order |>.map (List.map Prod.fst)

/-- Check that the repeated paths actually reach system selection and are in scope. -/
def selected : Except String Bool := do
  let s ← (Command.interpret paths : Snapshot _).run disk
  let takes ← (System.takes s.job : Snapshot _).run disk
  let (_,_,inputs) ← (System.opened s.job : Snapshot _).run disk
  let p ← (System.program s.job : Snapshot _).run disk
  return takes && s.job.given.isEmpty && s.job.finish.icf.isNone && Invocation.gnu.agrees paths s.job &&
    SystemLink.Meaning.Covers p.options && (System.beyond inputs p).isNone &&
    (inputs.flatMap SystemLink.Input.objects).map SystemLink.ObjectFile.path == paths

#guard selected.toOption == some true
#guard opened paths == some paths
#guard opened ["a b.o","a b.o","b.o"] == some ["a b.o","a b.o","b.o"]
#guard opened ["b.o","missing.o","b.o"] == none
#guard run [2,0,1] == opened paths
#guard run [2,0,1] != some ["b.o","b.o","a b.o"]
#guard run [2,0,1] != some ["b.o","a b.o"]
#guard run [0,1] == none
#guard (expandInputs (paths := paths) (fun i => if i.val = 1 then none else some i.val) ([2,1,0] : List (Fin 3))).isNone

example : ¬ Direct disk "@args" := fun d => absurd d.literal (by decide +kernel)
example : ¬ Direct disk "-lfoo" := fun d => absurd d.word (by decide +kernel)

#print axioms direct
end DirectInputOrder.Tests
