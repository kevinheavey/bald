import SystemExampleReadSecond

/-! The second object with a hidden `f`, as both readers see it. -/
namespace SystemExample.Hidden
open LinkShared Relr.Elf.Objects
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def infoOf (b : ByteArray) : FileInfo := match readInfoAs 8 1 b with | .ok i => i | .error _ => ⟨#[],0,#[]⟩
/-- `st_other` of the symbol after the empty one. -/
def place : Nat := (((infoOf second).sections.toList.find? fun (s : Section) => s.kind == 2).elim 0 fun s => s.start) + 24 + 5
def bytes : ByteArray := second.set! place 2
def info : FileInfo := infoOf bytes

theorem rows : info.symbols.toList = [⟨[],0,0,0,0,0⟩,⟨[102],1,16,2,0,0⟩] := by kernel_rfl
theorem old : readInfoAs 8 1 bytes = .ok info := by
  have ok : (readInfoAs 8 1 bytes).isOk = true := by decide +kernel
  unfold info infoOf
  split
  · assumption
  · rename_i h; rw [h] at ok; cases ok

/-- What the Lean linker reads. -/
theorem read : ∃ o, SystemLink.ObjectFile.read "c.o" bytes = .ok o ∧ o.machine = .x86 ∧
    o.symbols.toList.map (fun s => (s.name,s.binding,s.visibility)) = [("",0,0),("f",1,2)] := by
  rw [plain_is]
  have ok : (match plain "c.o" bytes with
    | .ok o => o.machine == .x86 && o.symbols.toList.map (fun s => (s.name,s.binding,s.visibility)) == [("",0,0),("f",1,2)]
    | .error _ => false) = true := by kernel_rfl
  split at ok
  · rename_i o h
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨o,h,ok⟩
  · cases ok

#print axioms read
end SystemExample.Hidden
