import LayoutPlacement

/-! Deletion tables and compact placements at the inline offset limit. -/
open Aeneas Aeneas.Std Result bald_layout_placement
namespace DelStreamCases

def pairs : List (Nat × Nat) → List (Std.U32 × Std.U32) := List.map fun (a,b) => (⟨BitVec.ofNat _ a⟩,⟨BitVec.ofNat _ b⟩)

def table (l : List (Std.U32 × Std.U32)) (h : l.length ≤ 12) (rebase : List (Std.U32 × RebaseKind)) (r : rebase.length ≤ 1) : Option SectionDels :=
  match (SectionDels.try_with_sorted (.from l (by scalar_tac)) (.from rebase (by scalar_tac))).match with
  | .ok o => o
  | _ => none

/-- Two adjacent ranges, and a rebased site between them and the end. -/
def two := table (pairs [(8,4),(12,2)]) (by decide) [(20#u32,.RiscvTp)] (by decide)

/-- Adjacent ranges are accepted. -/
def DelAdjacent := two.isSome

/-- Offset 10 is inside the first range. -/
def LAY1 := two.bind fun t => match (SectionDels.remap_boundary t 10#u64).match with
  | .ok v => some v.val
  | _ => none

/-- Offset 14 ends the last range. -/
def DelErased := two.bind fun t => match (SectionDels.erased t 14#u64).match with
  | .ok b => some b
  | _ => none

def DelFirst := two.bind fun t => match (SectionDels.first_edit t).match with
  | .ok o => o.map UScalar.val
  | _ => none

def ask (t : Option SectionDels) (off : Std.U64) : Option (Nat × Bool × Bool) := t.bind fun t =>
  match (do let r ← SectionDels.remapper t; SectionRemapper.relocation r off).match with
  | .ok ((v,b,k),_) => some (v.val,b,k.isSome)
  | _ => none

/-- The rebased site. -/
def DelSite := ask two 20#u64

/-- An empty range starts at 4. -/
def DelEmpty := ask (table (pairs [(4,0)]) (by decide) [] (by decide)) 4#u64

/-- Twelve ranges of one byte before offset 100. -/
def DelJump := ask (table (pairs ((List.range 12).map fun i => (2 * i,1))) (by decide) [] (by decide)) 100#u64

/-- The second placement starts one byte below the sentinel. -/
private def placed : Placements :=
  ⟨.from [⟨11#u32,7#u32⟩,⟨8#u32,4294967294#u32⟩] (by simp; scalar_tac), .from [] (by simp)⟩

private def place (offset : Std.U64) : Option (Nat × Nat × Nat) :=
  match (do
    let t ← placed.set 1#usize ⟨9#u32,offset⟩
    let a ← t.at 0#usize
    let p ← t.at 1#usize
    ok (a.offset.val,p.out_sec.val,p.offset.val)).match with
  | .ok row => some row
  | _ => none

def PlacementBoundary := place 4294967295#u64
def PlacementIndex := place 4294967297#u64
def PlacementLow := place 17#u64
def PlacementTargetWord := place 4294967303#u64

end DelStreamCases
