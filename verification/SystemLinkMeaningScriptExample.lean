import SystemLinkMeaningScript

/-! A complete ELF64 image with a script-generated payload. No section
headers, symbol table, placement search or reference writer are needed. -/
namespace SystemLink.Meaning.ScriptExample
open Relr (octets)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 100000000

/-- The first 176 bytes are the ELF header and two program headers.
The last four bytes run in RAM and are copied from ROM. -/
def image (flags physical last : Nat) : ByteArray :=
  let elf := [127,69,76,70,2,1,1] ++ List.replicate 9 0 ++ [2,0,62,0,1,0,0,0] ++
    octets 8 0 ++ octets 8 64 ++ List.replicate 12 0 ++ [64,0,56,0,2,0,64,0,0,0,0,0]
  let load := octets 4 1 ++ octets 4 flags ++ [0,0x600000,physical,180,180,4096].flatMap (octets 8)
  let stack := octets 4 0x6474e551 ++ octets 4 6 ++ List.replicate 40 0 ++ octets 8 16
  ⟨((elf ++ load ++ stack ++ [0x42,0xab,0xcd,last]).map Nat.toUInt8).toArray⟩

def script (length : Nat) : Scripted.Source :=
  {banks := [⟨"RAM","rw",⟨0x6000b0,length⟩,0x6000b0⟩]
   headers := some [{name := "data", kind := 1, file := true, table := true, flags := some 6},
                    {name := "stack", kind := 0x6474e551, flags := some 6}]
   statements := [.output {name := ".data", bank := some "RAM", segments := ["data"], load := some (.atom "0x4000b0")
                           items := [.bytes 1 (.atom "66"), .fill (.atom "0xabcd"),
                             .assign {name := ".", value := .infixOp "+" (.atom ".") (.atom "3")}]}]}

def program (length : Nat) : Selection :=
  {options := {script := some (script length)}, link := Linkage.make {files := #[default], names := #[#[]], dropped := #[{}]}, atoms := #[]}

def run : Course :=
  {headers := 176, rooms := [{addr := 0x6000b0, stop := 0x6000b4}]
   final := {sections := [(".data",⟨0x6000b0,0x4000b0,4,1⟩)]}}

attribute [local cbv_eval] Std.HashMap.toList_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity
  Std.HashMap.size_emptyWithCapacity Std.HashSet.contains_emptyWithCapacity

def view (flags physical : Nat) : View :=
  let data : Relr.Mapping.Segment := ⟨1,0,0x600000,180,180⟩
  let stack : Relr.Mapping.Segment := ⟨0x6474e551,0,0,0,0⟩
  {machine := .x86, kind := 2, start := 0, segments := [data,stack]
   access := [(data,flags,4096),(stack,6,16)], physical := [(data,physical),(stack,0)]
   tags := [], interp := none, entries := [], sites := {}, versions := [], optional := [], own := []}

def places : Places := {startup := some (0,0)}

def sample (length flags physical last : Nat)
    (h : View.read (image flags physical last) .x86 places.startup = .ok (view flags physical)) : Case :=
  ⟨(program length).grown [],places,⟨_,_,(View.read_sound h).1,_,rfl⟩⟩

theorem read : View.read (image 6 0x400000 0xab) .x86 places.startup = .ok (view 6 0x400000) := by cbv

theorem filtered (f : String → Nat → Bool) :
    ((Std.HashMap.emptyWithCapacity 8 : Std.HashMap String Nat).filter f).toList = [] := by
  apply List.Perm.eq_nil
  have h := Std.HashMap.toList_filter (m := (Std.HashMap.emptyWithCapacity 8 : Std.HashMap String Nat)) (f := f)
  rw [Std.HashMap.toList_emptyWithCapacity,List.filter_nil] at h
  exact h

attribute [local cbv_opaque] Std.HashMap.filter
attribute [local cbv_eval] filtered Std.HashMap.getElem?_filter'

def good := sample 4 6 0x400000 0xab read

theorem meets : (good.conditionsWith (script 4) run).all Prod.snd = true := by
  simp only [Case.conditionsWith, Case.conditions, List.map_cons, List.map_nil, List.all_append,
    List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide_cbv

theorem follows : Follows (program 4) (script 4) (image 6 0x400000 0xab) := by
  refine ⟨by cbv,[],places,good.file,run,rfl,?_,List.all_eq_true.mp meets⟩
  unfold File.open
  split
  · rename_i v h
    cases read.symm.trans h
    rfl
  · rename_i e h
    cases read.symm.trans h

-- Change only the bound, the permissions, the LMA or the last byte of padding.
example : (sample 3 6 0x400000 0xab read).obeys (script 3) run = false := by cbv
example : (sample 4 4 0x400000 0xab (by cbv)).obeys (script 4) run = false := by cbv
example : (sample 4 6 0x400001 0xab (by cbv)).obeys (script 4) run = false := by cbv
example : (sample 4 6 0x400000 0xcd (by cbv)).obeys (script 4) run = false := by cbv

end SystemLink.Meaning.ScriptExample
