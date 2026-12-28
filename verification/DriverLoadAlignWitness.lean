import DriverLoadAlign

/-! A code load and writable data sharing a file page. The data begins
184 bytes into an 8 KiB alignment unit, in both the file and memory. -/
namespace DriverLoadAlign.Witness
open LinkReference Relr.Elf SystemLink.Meaning SystemLink.Stages

private def text : LayoutPart := ⟨0,1,true,".text",8,16,true,false,false,false,false,none⟩
private def data : LayoutPart := ⟨0,2,true,".data",8,8,false,true,false,false,false,none⟩

def input : LayoutInput where
  setting := {shared := false, moves := false, page := 4096, relro := false, now := false, stack := none}
  parts := [text,data]
  extras := []
  names := []

def layout : LayoutResult where
  rooms := #[{name := ".text",size := 8,align := 16,code := true},
             {name := ".data",size := 8,align := 8,change := .always}]
  pieces := [⟨text,0,0⟩,⟨data,1,0⟩]
  seats := []
  image := {
    places := #[⟨0x4000b0,176,8⟩,⟨0x4020b8,184,8⟩]
    headers := [(⟨1,0,0x400000,184,184⟩,5,4096),(⟨1,184,0x4020b8,8,8⟩,6,8192)]
    finish := 192
    pointer := 0 }
  names := []

private def cells (addr align : Nat) : List Cell :=
  elfHeader 0 0x4000b0 2 0 0 ++
    programCells 64 (.linear ⟨1,0,0x400000,184,184⟩ 5 4096) ++
    programCells 120 (.linear ⟨1,184,addr,8,8⟩ 6 align) ++
    [⟨176,8,0x050f0000003cb8⟩,⟨184,8,42⟩]

-- These cells cover the entire file in order, with no holes.
private def bytes (addr align : Nat) : ByteArray :=
  ⟨((cells addr align).flatMap fun c => digits c.width c.val).toArray⟩

#guard Cell.pack 192 (cells 0x4020b8 8192) == some (bytes 0x4020b8 8192)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem serves : layout.Serves input := by
  unfold LayoutResult.Serves
  simp only [LayoutResult.conditions,LayoutRooms.parts,LayoutImage.parts,List.cons_append,
    List.nil_append,List.forall_mem_cons,List.not_mem_nil]
  repeat' apply And.intro
  -- Use pairwise separation for the two checks that sort multiple ranges.
  all_goals first | decide +kernel | exact fun _ h => h.elim | skip
  all_goals
    first | unfold LayoutImage.separate | unfold LayoutImage.files
    rw [Bool.and_eq_true]
    constructor <;> apply LayoutImage.pairs_apart <;> decide +kernel

private def succeeds (b : ByteArray) : Bool :=
  match File.open b (some (0,0)) with
  | .ok _ => true
  | .error _ => false

theorem multiLoad : ∃ f, File.open (bytes 0x4020b8 8192) (some (0,0)) = .ok f ∧
    f.view.access = layout.image.headers ∧ ∀ p w, (Case.mk p w f).stepped = true := by
  have facts : succeeds (bytes 0x4020b8 8192) = true ∧
      rows (bytes 0x4020b8 8192) = layout.image.headers ∧
      number (bytes 0x4020b8 8192) 16 2 = 2 := by decide +kernel
  obtain ⟨ok,written,fixed⟩ := facts
  unfold succeeds at ok
  split at ok
  · rename_i f h
    exact ⟨f,h,(opened h).1.trans written,ofOpen serves h written fixed (by simp [layout])⟩
  · cases ok

-- Each control still opens. The second is page-congruent but violates
-- the larger p_align. Neither failure depends on selection or places.
private theorem bad (addr align : Nat) (b : ByteArray)
    (ok : succeeds b = true)
    (wrong : (2 ^ align.log2 == align && addr % align == 184 % align) = false)
    (written : rows b =
      [(⟨1,0,0x400000,184,184⟩,5,4096),(⟨1,184,addr,8,8⟩,6,align)]) :
    ∃ f, File.open b (some (0,0)) = .ok f ∧
      ∀ p w, (Case.mk p w f).stepped = false := by
  unfold succeeds at ok
  split at ok
  · rename_i f h
    refine ⟨f,h,fun p w => ?_⟩
    have facts := (opened h).1.trans written
    apply Bool.eq_false_iff.mpr
    intro holds
    unfold Case.stepped Case.view at holds
    rw [facts,List.all_eq_true] at holds
    have second := holds _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Bool.and_eq_true] at second
    have check := second.1
    simp only [bne_self_eq_false,show (8 == (0 : Nat)) = false by decide,
      Bool.false_or,Bool.and_eq_true] at check
    rw [check.1.1.2,check.1.2] at wrong
    contradiction
  · contradiction

example : ∃ f, File.open (bytes 0x4020b8 12288) (some (0,0)) = .ok f ∧
    ∀ p w, (Case.mk p w f).stepped = false := by
  have facts : succeeds (bytes 0x4020b8 12288) = true ∧
      rows (bytes 0x4020b8 12288) =
        [(⟨1,0,0x400000,184,184⟩,5,4096),(⟨1,184,0x4020b8,8,8⟩,6,12288)] := by decide +kernel
  exact bad 0x4020b8 12288 (bytes 0x4020b8 12288) facts.1 (by decide) facts.2

example : ∃ f, File.open (bytes 0x4010b8 8192) (some (0,0)) = .ok f ∧
    ∀ p w, (Case.mk p w f).stepped = false := by
  have facts : succeeds (bytes 0x4010b8 8192) = true ∧
      rows (bytes 0x4010b8 8192) =
        [(⟨1,0,0x400000,184,184⟩,5,4096),(⟨1,184,0x4010b8,8,8⟩,6,8192)] := by decide +kernel
  exact bad 0x4010b8 8192 (bytes 0x4010b8 8192) facts.1 (by decide) facts.2

#print axioms multiLoad
end DriverLoadAlign.Witness
