import Batteries.Tactic.OpenPrivate
import FrameCopied
import FrameWitness

/-! A program for the theorems about unwind data, with the Lean linker's view of its link: the object of [FrameWitness](FrameWitness.lean), which has one function. The program has
340 bytes: the function at 0x1000, its unwind records at 0x2000, and the search table at 0x2040. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning
namespace FrameRightsWitness
open private parse from SystemLinkAudit

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,0,16,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,64,0,0,0,0,0,1,0,0,0,5,
  0,0,0,232,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,1,0,0,0,0,0,0,0,32,0,0,
  0,0,0,0,0,32,0,0,0,0,0,0,84,0,0,0,0,0,0,0,84,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,80,229,116,100,4,0,0,0,64,1,0,0,0,0,0,0,64,32,0,0,0,0,0,0,64,32,0,0,0,0,0,
  0,20,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,
  1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0,20,0,0,0,28,0,0,0,224,239,255,255,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,27,3,59,188,
  255,255,255,1,0,0,0,192,239,255,255,216,255,255,255]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  let writable := fun (a n : Nat) => v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz
  v.machine == .x86 && v.allows 4 0x2000 52 && !writable 0x2000 52 && v.allows 4 0x2000 24 && !writable 0x2000 24 && v.allows 4 0x2018 24 && !writable 0x2018 24 &&
    ((List.range 53).all fun k => (List.range (53-k)).all fun m => v.offset bytes (0x2000+k) m == some (256+k)) &&
    (v.segments.find? (·.kind == 0x6474e550)).any (fun s => s.vaddr == 0x2040 && s.filesz == 20) && v.offset bytes 0x2040 20 == some 320 &&
    ((v.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x2000 && 0x2000 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x2000) else none) == some 84 &&
      v.offset bytes 0x2000 84 == some 256)

/-- The checks of a small program without writable data, for the kernel. -/
theorem opens_ {bytes : ByteArray} {facts : View → Bool} (checks : (match parse bytes .x86 (some (0,0)) with
      | .error _ => false
      | .ok w => w.writes bytes == [] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) &&
          facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true) :
    ∃ f, File.open bytes (some (0,0)) = .ok f ∧ facts f.view = true ∧ f.view.writes f.bytes = [] ∧ f.bytes = bytes := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 (some (0,0)) = .ok w ∧ w.writes bytes = [] ∧
      (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧ facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    split at checks
    · cases checks
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at checks
      exact ⟨w,ok,checks.1.1,by simp [checks.1.2],checks.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[] := by
      unfold View.spans
      rw [writes]
      simp
    rw [this]; decide
  have read : View.read bytes .x86 (some (0,0)) = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order]; rfl⟩
  cases h : File.open bytes (some (0,0)) with
  | error =>
    unfold File.open at h
    split at h
    · cases h
    · rename_i e; rw [read] at e; cases e
  | ok f =>
    unfold File.open at h
    split at h
    · rename_i e; rw [read] at e; cases e; cases h; exact ⟨_,rfl,all,writes,rfl⟩
    · cases h

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ facts f.view = true ∧ f.view.writes f.bytes = [] ∧ f.bytes = bytes := opens_ (by decide +kernel)

/-- The section with the code of the function. -/
def code : Contribution := ⟨1,".text",1,6,1,16,0,0,⟨(List.replicate 16 0xc3).toArray⟩,#[]⟩

def file : ObjectFile :=
  { path := "a.o", machine := .x86, flags := 0, sections := #[default,code,FrameWitness.reads],
    symbols := #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"",0,3,0,.inside 1,0,0,0⟩], comdats := [], groups := [], features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[] }

def resolved : Resolved := {files := #[file], names := #[#[none,none]]}

/-- One object with one function, which has one unwind record. The symbol of its code section is local. -/
def program : Selection := {options := {frameHeader := true}, atoms := #[⟨0,code⟩,⟨0,FrameWitness.reads⟩], link := ⟨resolved,#[0]⟩}

def places : Places := {base := (({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000, startup := some (0,0)}

theorem key_ : program.link.key 0 1 = 1 := by decide +kernel
theorem place_ : program.link.place 1 = .inside 0 1 0 := by decide +kernel
theorem kind_ : program.plan.kind 1 = 3 ∧ program.plan.dynamic 1 = false := by decide +kernel

theorem home (f : File) : (⟨program,places,f⟩ : Case).home (0,1) 0 = some 0x1000 := by
  change ((((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,1) : SystemLink.Meaning.Section)]?).map (·+0)) = _
  rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert_self]
  rfl

/-- The relocation of the record leads to the function, at 0x1000. -/
theorem stands (f : File) (symbol : Nat) : (⟨program,places,f⟩ : Case).stands 1 symbol 0 false = true ↔ symbol = 0x1000 := by
  have a : (⟨program,places,f⟩ : Case).place 1 = .inside 0 1 0 := place_
  have b : (⟨program,places,f⟩ : Case).dynamic 1 = false := by unfold Case.dynamic; rw [show (⟨program,places,f⟩ : Case).plan.dynamic 1 = false from kind_.2]; rfl
  have c : (⟨program,places,f⟩ : Case).indirect 1 = false := by unfold Case.indirect; rw [show (⟨program,places,f⟩ : Case).plan.kind 1 = 3 from kind_.1]; rfl
  have d : Case.mergeable (⟨program,places,f⟩ : Case).link.source.files[0]!.sections[1]! = false := by
    change (code.flags &&& 0x10 != 0) = false
    decide
  unfold Case.stands
  simp only [a,b,c,d,Bool.false_eq_true,ite_false,home f]
  rw [beq_iff_eq]
  exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

/-- The function moves with the file. -/
theorem moves (f : File) : (⟨program,places,f⟩ : Case).immobile 1 = false := by
  have a : (⟨program,places,f⟩ : Case).place 1 = .inside 0 1 0 := place_
  unfold Case.immobile
  rw [a]; exact Bool.and_false _

/-- The records of the input, the header and the description. -/
def header : SystemLink.Frames.Record := ⟨0,24,none,#[]⟩
def record : SystemLink.Frames.Record := ⟨24,24,some 0,#[{offset := 32, code := 2, symbol := 1, addend := 0}]⟩

theorem found_ : FrameWitness.found = #[header,record] := by
  have all : FrameWitness.found.toList.map (fun r => (r.start,r.size,r.cie,r.relocs.toList)) =
      [(0,24,none,[]),(24,24,some 0,[{offset := 32, code := 2, symbol := 1, addend := 0}])] := by decide +kernel
  generalize FrameWitness.found = rs at all
  obtain ⟨l⟩ := rs
  match l with
  | [] => cases all
  | [_] => simp at all
  | _ :: _ :: _ :: _ => simp at all
  | [⟨a,b,c,⟨d⟩⟩,⟨a',b',c',⟨d'⟩⟩] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at all
    obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := all
    rfl

section
variable (f : File)
/-- The link of the claim, with the finished file `f`. -/
abbrev link : Case := ⟨program,places,f⟩

theorem data_ : (link f).data 1 = FrameWitness.reads := by
  have no : FrameWitness.reads.code = false := by decide
  unfold Case.data
  change (if (!FrameWitness.reads.code) = true then FrameWitness.reads else _) = _
  rw [no]; rfl

end

/-- The function, as the claim describes it. -/
def function : SystemLink.Stages.Described := ⟨1,record,header,(0,1),0,16,0x1b⟩

section
variable {f : File} (own : f.bytes = bytes) (facts_ : facts f.view = true) (quiet : f.view.writes f.bytes = [])
include facts_ quiet

theorem constants : (link f).constant 0x2000 52 4 = true ∧ (link f).constant 0x2000 24 4 = true ∧ (link f).constant 0x2018 24 4 = true := by
  have still (a n : Nat) : f.still a n = true := by unfold File.still; rw [quiet]; rfl
  simp only [facts,Bool.and_eq_true,Bool.not_eq_true'] at facts_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,a⟩,a'⟩,b⟩,b'⟩,c⟩,c'⟩,_⟩,_⟩,_⟩,_⟩ := facts_
  refine ⟨?_,?_,?_⟩ <;> unfold Case.constant <;> simp only [Bool.and_eq_true,Bool.not_eq_true']
  · exact ⟨⟨a,a'⟩,still _ _⟩
  · exact ⟨⟨b,b'⟩,still _ _⟩
  · exact ⟨⟨c,c'⟩,still _ _⟩

omit quiet in
/-- From the first record on, the loader maps 84 bytes. -/
theorem starts : (f.view.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x2000 && 0x2000 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x2000) else none) = some 84 ∧
    f.view.offset bytes 0x2000 84 = some 256 := by
  unfold facts at facts_
  have both := (Bool.and_eq_true _ _ ▸ facts_).2
  exact ⟨eq_of_beq (Bool.and_eq_true _ _ ▸ both).1,eq_of_beq (Bool.and_eq_true _ _ ▸ both).2⟩

end

#print axioms found_
#print axioms opens
#print axioms stands
end FrameRightsWitness
