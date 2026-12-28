import DriverNoResolvers

namespace SystemLink.Meaning.DriverNoResolvers.Tests
open Relr.Elf

def base := 0x400000
def first := base + 176
def target := base + 200

def text : Contribution :=
  { (default : Contribution) with
    index := 1, name := ".text", kind := 1, flags := 6,
    align := 1, size := 8, data := ⟨#[0x31,0xc0,0xc3,0x90,0x90,0x90,0x90,0x90]⟩ }

def obj (kind : Nat) : ObjectFile :=
  let sym : InputSymbol := ⟨"local",0,kind,0,.inside 1,0,8,0⟩
  { (default : ObjectFile) with
    path := "local.o", machine := .x86,
    sections := #[default,text], symbols := #[default,sym] }

def program (kind : Nat) : Selection :=
  { options := { fixed := true }, atoms := #[⟨0,text⟩]
    link := ⟨{ files := #[obj kind], names := #[#[none,none]], dropped := #[{}] },#[0]⟩ }

def places (stop : Nat) : Places :=
  { startup := some (first,stop)
    base := (∅ : Std.HashMap Section Nat).insert (0,1) target
    edge := (∅ : Std.HashMap String Nat).insert "__rela_iplt_start" first |>.insert "__rela_iplt_end" stop }

/-- ET_EXEC with a RELA record after the program headers, followed by
code and the destination word in a separate writable load. -/
def image : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 target ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let segment := fun flags off addr size =>
    digits 4 1 ++ digits 4 flags ++ digits 8 off ++ digits 8 addr ++ digits 8 addr ++
    digits 8 size ++ digits 8 size ++ digits 8 4096
  let site := base+4096+208
  ⟨(header ++ segment 5 0 base 208 ++ segment 6 208 site 8 ++
    digits 8 site ++ digits 8 37 ++ digits 8 target ++ text.data.data.toList ++ digits 8 0).toArray⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ordinary : NoIFunc (program 2) := by
  intro file hf sym hs
  change file ∈ #[obj 2] at hf
  simp at hf
  subst file
  simp [obj] at hs
  rcases hs with rfl | rfl <;> decide

def row : Entry := ⟨base+4096+208,37,0,target⟩

def checked (stop : Nat) : Bool :=
  match File.open image (places stop).startup with
  | .error _ => false
  | .ok f =>
    let c : Case := ⟨program 2,places stop,f⟩
    c.options.static && c.view.kind == 2 && c.view.interp.isNone && c.fillable &&
      (c.view.machine == .x86) && decide (c.view.entries = if stop == first then [] else [row])

theorem positive : ∃ f, File.open image (places first).startup = .ok f ∧
    Case.resolvers ⟨(program 2).grown [],places first,f⟩ = true := by
  have ok : checked first = true := by decide +kernel
  unfold checked at ok
  split at ok
  case h_1 => exact Bool.noConfusion ok
  rename_i f opened
  exact ⟨f,opened,(startup_iff [] ordinary (w := places first) (first := first) (last := first) rfl opened).mpr
    (by simp [NoResolverRows])⟩

/-- Extending just the startup range exposes an unowned resolver. The
same addend is accepted if its definition is an IFUNC instead of FUNC. -/
theorem control : ∃ f, File.open image (places target).startup = .ok f ∧
    Case.applied ⟨program 2,places target,f⟩ = true ∧
    Case.fillable ⟨program 2,places target,f⟩ = true ∧
    Case.resolvers ⟨program 2,places target,f⟩ = false ∧
    Case.resolvers ⟨program 10,places target,f⟩ = true := by
  have ok : checked target = true := by decide +kernel
  unfold checked at ok
  split at ok
  case h_1 => exact Bool.noConfusion ok
  rename_i f opened
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Case.view,
    show (target == first) = false by decide,Bool.false_eq_true,ite_false] at ok
  obtain ⟨⟨⟨_,write⟩,machine⟩,entries⟩ := ok
  refine ⟨f,opened,?_,write,?_,?_⟩
  · have lo : (places target).edge["__rela_iplt_start"]? = some first := by
      simp only [places,Std.HashMap.getElem?_insert]
      simp
    have hi : (places target).edge["__rela_iplt_end"]? = some target := by simp [places]
    simp [Case.applied,Case.view,entries,machine,lo,hi,
      show (places target).startup = some (first,target) from rfl,
      show Machine.x86.request row.code = some .indirect by decide,
      show target-first = 24 by decide]
  · rw [Bool.eq_false_iff,ne_eq,iff_no_indirect (c := ⟨program 2,places target,f⟩) ordinary]
    simp [Case.view,entries,machine,show Machine.x86.request row.code = some .indirect by decide]
  · unfold Case.resolvers
    simp only [Case.view,entries,List.all_eq_true,List.mem_singleton,forall_eq,Bool.or_eq_true]
    right
    rw [Std.HashSet.contains_ofList,List.contains_eq_mem,decide_eq_true_eq]
    refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by change 0 < 1; decide),
      List.mem_filterMap.mpr ⟨1,List.mem_range.mpr (by change 1 < 2; decide),?_⟩⟩
    change ((places target).base[(0,1)]?).map (·+0) = some target
    simp [places]

end SystemLink.Meaning.DriverNoResolvers.Tests
