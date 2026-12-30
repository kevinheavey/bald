import GuardStage

/-! `registered` for an i386 program with one object, which registers one handler. `#guard` runs Bald's functions. -/
open Aeneas Aeneas.Std Result bald_pe_guard_rows
open PeLink PeLink.Meaning PeLink.Link
namespace GuardExample

/-- The handler is at byte 16 of the only section. -/
def object : ObjectFile where
  path := "handler.obj"
  machine := some .i386
  sections := #[{ (default : PeLink.Section) with «name» := ".text", flags := 0x60000020, align := some 16, size := 32 }]
  symbols := #[⟨"_handler",.inside 0,16,3,true,none⟩]
  directives := []
  features := 1
  handlers := #[0]

def link : Meaning.Link := ⟨{ job := { Style.microsoft.job with machine := some .i386, safe := true } },none,{ files := #[.object { (default : ObjectFile) with path := "own" },.object object] }⟩

/-- The section is at 0x1000. -/
def image : Image := { place := ({} : Std.HashMap Thing Nat).insert (.part 1 0) 0x1000 }

private theorem at_ : image.at (.part 1 0) = some 0x1000 := by simp [Image.at,image]
private theorem means : link.referent 1 0 = .ok (.place (.part 1 0) 16) := by decide +kernel
private theorem reach : link.reach image 1 0 (.part 1 0) 16 = some 0x1010 := by
  unfold PeLink.Meaning.Link.reach Image.reach
  rw [at_]
  simp [image]
theorem handlers : link.handlers image = [0x1010] := by
  unfold Meaning.Link.handlers
  rw [show List.range link.resolved.files.size = [0,1] by decide +kernel]
  simp only [List.flatMap_cons,List.flatMap_nil]
  rw [show ((link.object? 0).map (·.handlers.toList)).getD [] = [] by rfl,show ((link.object? 1).map (·.handlers.toList)).getD [] = [0] by rfl]
  simp [means,reach]

/-- The load configuration is at 8, and the table after it at 80. -/
def bytes : List UInt8 := List.replicate 8 0 ++ [72,0,0,0] ++ List.replicate 60 0 ++ [80,0,0x40,0,1,0,0,0] ++ [0x10,0x10,0,0] ++ List.replicate 12 0
def memory : Memory := ⟨⟨bytes.toArray⟩,.i386,0x400000,8192,#[⟨"",0,8192,0,96,true,false,false⟩],(Array.replicate 16 (0,0)).set! 10 (8,72),false,{}⟩

/-- The program may move and must not run data, and has handlers. -/
def output : Meaning.Output :=
  { bytes := ⟨bytes.toArray⟩, view := { (default : View) with protections := 0x140 }, relocations := {}, imports := {}, rows := {}, functions := {}, handlers := [0x1010], resources := [] }

def found : Slice (Option Std.U64) := .from [some 0x1010#u64] (by simp; scalar_tac)
def rows : alloc.vec.Vec Std.U32 := ⟨.from [0x1010#u32] (by simp; scalar_tac)⟩
def room : Slice Std.U8 := .from [0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)
def filled : Slice Std.U8 := .from [0x10#u8,0x10#u8,0#u8,0#u8] (by simp; scalar_tac)

#guard match (add ⟨.new Std.U32⟩ found).match with
  | .ok (.Ok (),out) => out.val == rows.val
  | _ => false
#guard match (finish .alone rows false).match with
  | .ok (_,out) => out.val == rows.val
  | _ => false
#guard match (store room rows.slice).match with
  | .ok out => out.val == filled.val
  | _ => false

theorem listed {par : bald_par.Par} {counts : alloc.vec.Vec (Std.U32 × Std.U32)} (added : add ⟨.new Std.U32⟩ found = ok (.Ok (),rows))
    (ended : finish par rows false = ok (counts,rows)) (wrote : store room rows.slice = ok filled) : Registered link output image memory [0x1010] := by
  have h := GuardStage.registered (l := link) (x := output) (im := image) (m := memory) (start := 80) added ended (by simp [rows,room,alloc.vec.Vec.val]) wrote ?_ ?_ (fun _ => by decide)
    (fun _ => ⟨8,72,72,by decide +kernel,by decide +kernel,by decide,by decide +kernel,by
      rw [show (rows.val.length : Nat) = 1 by simp [rows,alloc.vec.Vec.val]]; decide +kernel⟩)
  · simpa [rows,alloc.vec.Vec.val] using h
  · intro i b hb
    simp only [filled,Slice.from_val] at hb
    match i, hb with
    | 0, hb | 1, hb | 2, hb | 3, hb => cases hb; decide +kernel
  · rw [handlers]
    intro a mem
    obtain rfl : a = 0x1010 := by simpa using mem
    exact ⟨0x1010#u64,by simp [found],rfl⟩

#print axioms listed
end GuardExample
