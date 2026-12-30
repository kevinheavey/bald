import PeLinkImported
import PeLinkShownDll

/-! **An example for the stage of the imports**, with the program of `PeLinkShownDll`. Its link has an object with one section of code, and three records of the import library. One of
them is of a DLL that is loaded at the first call. -/
namespace PeLink.Meaning.ImportedExample
open CoreLink ShownDll
set_option maxRecDepth 100000

def record (library symbol : String) (hint : Nat) : ImportFile := ⟨"windows.0.52.0.lib",.x64,library,symbol,.code,.named symbol hint⟩
def console := record "kernel32.dll" "GetStdHandle" 621
def write := record "kernel32.dll" "WriteFile" 1305
def box := record "user32.dll" "MessageBoxA" 513

/-- The object, but only with the function that loads DLLs, which the linker looks for by its name. -/
def object : ObjectFile :=
  { (default : ObjectFile) with
    path := "a.obj", machine := some .x64, sections := #[{ (default : Section) with name := ".text", flags := 0x60000020, size := 99 }]
    symbols := #[⟨"__delayLoadHelper2",.inside 0,96,2,false,none⟩] }

/-- The first file is the linker's own. -/
def link : Link :=
  { options := { (default : Options) with job := { (default : Link.Job) with style := .microsoft, machine := some .x64, library := true }, library := true, delayed := ["user32.dll"] }
    entry := none
    resolved := { (default : Resolved) with
      files := #[.object default,.object object,.import console,.import write,.import box]
      table := { files := #[], globals := #[⟨"__delayLoadHelper2",some ⟨1,0,.regular⟩,true,true⟩], index := (∅ : Std.HashMap String Nat).insert "__delayLoadHelper2" 0 } } }

/-- Where the code, the slots and the jumps are. -/
def places : List (Thing × Nat) := [(.part 1 0,4096),(.slot 2 0,8512),(.slot 3 0,8520),(.slot 4 0,12304),(.jump 3,4208),(.jump 4,4224)]
def image : Image := { place := places.foldr (fun p m => m.insert p.1 p.2) ∅ }

theorem at_place (t : Thing) : image.at t = (places.find? (·.1 == t)).map (·.2) := by
  unfold Image.at image
  dsimp only
  induction places with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    split
    · next h => rw [h]; rfl
    · next h => rw [Bool.not_eq_true] at h; rw [h]; exact ih

def early : List ImportNeed := [⟨"kernel32.dll","GetStdHandle",.named "GetStdHandle" 621⟩,⟨"kernel32.dll","WriteFile",.named "WriteFile" 1305⟩]
def late : List ImportNeed := [⟨"user32.dll","MessageBoxA",.named "MessageBoxA" 513⟩]
def soonSlot (s : String) : Option Nat := if s = "GetStdHandle" then some 8512 else if s = "WriteFile" then some 8520 else none
def lateSlot (s : String) : Option Nat := if s = "MessageBoxA" then some 12304 else none

theorem now_grants : ImportNeed.Grants now early soonSlot false := by
  constructor
  · intro n mem
    simp only [early,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨_,rfl,_,List.mem_cons_self,by decide +kernel,by decide +kernel⟩
  · intro m mem
    simp only [now,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst mem
    refine ⟨rfl,by decide +kernel,fun s hs => ?_⟩
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_,List.mem_cons_self,rfl,by decide +kernel,rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,by decide +kernel,rfl⟩

theorem late_grants : ImportNeed.Grants (later.map (·.1)) late lateSlot true := by
  constructor
  · intro n mem
    simp only [late,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst mem
    exact ⟨_,rfl,_,List.mem_cons_self,by decide +kernel,by decide +kernel⟩
  · intro m mem
    simp only [later,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst mem
    refine ⟨rfl,by decide +kernel,fun s hs => ?_⟩
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at hs
    subst hs
    exact ⟨_,List.mem_cons_self,rfl,by decide +kernel,rfl⟩

/-- Which slot a symbol has. `ImportNeed.join` puts it together from the two planners. -/
def slot : String → Option Nat := ImportNeed.both soonSlot lateSlot

theorem joined : ImportNeed.Grants now early slot false ∧ ImportNeed.Grants (later.map (·.1)) late slot true ∧ ImportNeed.Apart (early ++ late) slot :=
  ImportNeed.join now_grants late_grants ⟨by decide +kernel⟩ ⟨by decide +kernel⟩ (by decide +kernel) (by decide +kernel)

theorem split_ : ImportNeed.Split link early late := ⟨by decide +kernel,by decide +kernel⟩

theorem from_ : ImportNeed.From link (early ++ late) := by
  intro n mem
  simp only [early,late,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨2,console,rfl,rfl⟩
  · exact ⟨3,write,rfl,rfl⟩
  · exact ⟨4,box,rfl,rfl⟩

theorem slots (f n a : Nat) (h : image.at (.slot f n) = some a) : n = 0 ∧ ∃ i, link.resolved.files[f]? = some (.import i) ∧
    (⟨i.library,i.symbol,i.source⟩ : ImportNeed) ∈ early ++ late ∧ slot i.symbol = some a := by
  rw [at_place] at h
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_of_find?_eq_some found
  have is := List.find?_some found
  simp only [beq_iff_eq] at is
  simp only [places,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases is
  · exact ⟨rfl,console,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨rfl,write,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨rfl,box,rfl,by decide +kernel,by decide +kernel⟩

abbrev finished : Output := Confirm.read file view

/-- The code at an address below 4361 in the first section. -/
theorem code (a : Nat) (l : List UInt8) (low : 4096 ≤ a) (room : a+l.length ≤ 4361) (same : ∀ i (lt : i < l.length), Confirm.look ShownDll.pieces (1024+(a-4096)+i) = l[i].toNat) :
    Coded finished a l := Confirm.coded (r := view.regions.toList[0]) (List.getElem_mem _) rfl low room same

theorem jumps (f a : Nat) (h : image.at (.jump f) = some a) : ∃ slot, image.at (.slot f 0) = some slot ∧ finished.through a = some slot := by
  rw [at_place] at h
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_of_find?_eq_some found
  have is := List.find?_some found
  simp only [beq_iff_eq] at is
  simp only [places,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases is
  · exact ⟨8520,by rw [at_place]; decide +kernel,through_x64 (w := 0x10d2) sound rfl (code _ _ (by decide) (by decide) (by decide +kernel)) (by decide) (by decide)⟩
  · exact ⟨12304,by rw [at_place]; decide +kernel,through_x64 (w := 0x1f8a) sound rfl (code _ _ (by decide) (by decide) (by decide +kernel)) (by decide) (by decide)⟩

/-- What the slot of `MessageBoxA` has at first loads the DLL. -/
theorem resolver : finished.late 12304 = some (8200,4192) := by
  refine late_x64 (a := 4230) (t := 4242) (u := 0x1f83) (v := 0) (p := 0xf3c) (q := 0xffffff8f) (l := (List.range 119).map fun i => (Confirm.look ShownDll.pieces (1024+146+i)).toUInt8) sound rfl
    ⟨by decide +kernel,.inr (Confirm.moves (by decide +kernel))⟩ (code _ _ (by decide) (by decide) (by decide +kernel)) (code _ _ (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem helper : link.named link.options.helper = .ok (.place (.part 1 0) 96) := by
  have found : link.resolved.table.find? "__delayLoadHelper2" = some ⟨"__delayLoadHelper2",some ⟨1,0,.regular⟩,true,true⟩ := by
    unfold Table.find? link
    simp
  have is : link.options.helper = "__delayLoadHelper2" := by decide +kernel
  have there : link.resolved.definition 1 0 = some (1,0) := by
    unfold Resolved.definition
    rw [show 2*link.resolved.table.globals.size+2 = 3+1 from rfl]
    unfold Resolved.follow
    rw [show link.resolved.files[(1,0).1]? = some (.object object) from rfl]
    show ((link.resolved.table.find? "__delayLoadHelper2").bind (·.chosen)).bind (fun d =>
      if ((d.file,d.symbol) != (1,0)) = true then link.resolved.follow 3 (d.file,d.symbol) else some (1,0)) = _
    rw [found]
    rfl
  unfold Link.named Resolved.named
  rw [is,found]
  show (match link.resolved.definition 1 0 with | some (g,j) => link.meaning g j | none => _) = _
  rw [there]
  rfl

theorem loads : ∀ n ∈ late, ∀ a, slot n.symbol = some a → Loads link finished image (later.map (·.1)) a := by
  intro n mem a has
  simp only [late,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst mem
  cases has
  exact ⟨0,_,.named "MessageBoxA" 0,4192,rfl,by decide +kernel,resolver,_,_,helper,by unfold Image.reach; rw [at_place]; simp [places,image]⟩

/-- **The stage holds for the DLL that Bald linked.** -/
theorem stage : Imported link finished image :=
  imported formed.read (by decide +kernel) joined.1 joined.2.1 split_ joined.2.2 from_ slots loads jumps

#print axioms stage
end PeLink.Meaning.ImportedExample
