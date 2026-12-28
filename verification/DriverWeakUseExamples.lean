import DriverWeakUseMeaning
import DriverWeakUseBind

namespace DriverWeakUse.Examples
open SystemLink SystemLink.Meaning LinkPlan Relr.Elf

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def site (permit : Bool) : Site := ⟨1,0,.abs64,some 0,-1,permit⟩

def source (permit : Bool) : LinkPlan.Source :=
  let obj : LinkResolve.Object := ⟨[],[],[],some 0,[],[],[],[⟨0,true⟩],{}⟩
  ⟨⟨[obj],[],.gnu⟩,[⟨obj,1,[site permit],false,false,[],none⟩],[1],true,[]⟩

def layout : LinkPlan.Layout := [⟨1,65656,120⟩]

theorem live : sites (source true) (oracle (source true).input) = [site true] ∧
    covered (source true) layout = true ∧
    covered (source false) layout = false ∧ covered (source true) [] = false := by
  have kept (p : Bool) : sites (source p) (oracle (source p).input) = [site p] := by cbv
  refine ⟨kept true,?_⟩
  simp only [covered,covers,kept]
  exact ⟨rfl,rfl,rfl⟩

theorem emitted (p : LinkBinding.Policy) :
    ∃ f ∈ plan (source true) layout (LinkBinding.winner p (source true).input),
      f.target = 0 ∧ f.write = Relr.FileHistory.word 8 false 120 (2^64-1) := by
  have empty : LinkResolve.surviving (source true).input = [] := rfl
  have absent : ∀ d ∈ LinkResolve.surviving (source true).input, d.key ≠ 0 := by simp [empty]
  exact (planned (a := site true) p layout absent (by rw [live.1]; simp) rfl rfl live.2.1).2.2

def reloc : Reloc := ⟨0,1,1,-1,none,none⟩
def atom : Atom := ⟨0,⟨1,".data",1,3,8,8,0,0,⟨Array.replicate 8 0⟩,#[reloc]⟩⟩
def sym : InputSymbol := ⟨"optional",2,1,0,.undefined,0,0,0⟩
def chosen : Choosing :=
  { files := #[{ (default : ObjectFile) with
      path := "weak.o", machine := .x86, symbols := #[default,sym], sections := #[default,atom.data] }]
    order := #[.object 0], dropped := #[{}] }

def collected := Linkage.mk (Resolved.collect chosen []) #[1]

def selection : Selection :=
  { options := {}, link := collected, atoms := #[atom] }

/-- A single writable PT_LOAD maps the data word at file offset 120. -/
def image (low : UInt8) : ByteArray :=
  let addr := digits 8 65536
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    addr ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 1 ++ digits 2 64 ++ digits 4 0
  let load := digits 4 1 ++ digits 4 6 ++ digits 8 0 ++ addr ++ addr ++ digits 8 128 ++ digits 8 128 ++ digits 8 4096
  ⟨(header ++ load ++ [low,255,255,255,255,255,255,255]).toArray⟩

def check (low : UInt8) : Option (Option (Nat × Nat)) := do
  let f ← (File.open (image low) (some (0,0))).toOption
  let c : Case := ⟨selection,{startup := some (0,0)},f⟩
  return (c.view.machine.rule reloc.code).bind (c.field 65656 0 atom.data reloc)

-- Both files open. Only the first contains S+A for the missing name.
#guard check 255 == some (some (0,8))
#guard check 254 == some none

private theorem onlySymbol {f i : Nat} {name : String} (m : Short.Mentioned chosen name f i) :
    f = 0 ∧ i = 1 := by
  have file := m.file
  have range := m.symbol
  simp [chosen] at file
  subst f
  have two : chosen.files[0]!.symbols.size = 2 := rfl
  exact ⟨rfl,by omega⟩

theorem numbered : Bound collected (collected.key 0 1) := by
  apply DriverWeakUse.bind (before := []) (after := []) (c := chosen) (roots := []) (s := sym)
    rfl rfl (by decide) rfl rfl rfl _ rfl rfl
  constructor
  · simp [chosen,CoreLink.Table.find?]
  · simp
  · intro f i m
    obtain ⟨rfl,rfl⟩ := onlySymbol m
    exact fun _ _ => rfl
  · intro f i m
    obtain ⟨rfl,rfl⟩ := onlySymbol m
    change Location.undefined = .common → _
    simp

theorem scanned :
    let p : Plan := {options := {}, link := collected, atoms := #[atom]}
    p.lacks (p.link.key atom.file reloc.symbol) = false ∧
    p.relocation 0 atom reloc = .ok [.resolver (p.link.key atom.file reloc.symbol)] :=
  Bound.scans 0 numbered rfl rfl rfl rfl (by decide)

end DriverWeakUse.Examples
