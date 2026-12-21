import Eligible.Funs
import LinkReferenceUnique
import LinkTargetRow

/-! Image::globals and Image::named_globals use the same eligibility
predicate. On this static profile it selects precisely the global rows,
including absolute values and excluding local name collisions. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects Relr.Elf

namespace LinkReference.Binding
open bald_elf_replace_image
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def asImage (s : Sym) : bald_elf_replace_image.bald_elf_replace_elf.Symbol :=
  ⟨s.name,s.info,s.other,s.shndx,s.value,s.size⟩

theorem Reads.unique {b f i s x t y} (left : Reads b f i s x) (right : Reads b f i t y) :
    s = t ∧ x = y := by
  obtain ⟨_,_,h,g,_,_,p,start,read⟩ := left
  obtain ⟨_,_,h',g',_,_,q,start',read'⟩ := right
  rw [h] at h'
  cases h'
  rw [g] at g'
  cases g'
  have eq : p = q := UScalar.eq_of_val_eq (start.trans start'.symm)
  subst q
  rw [read,Result.ok.injEq,Option.some.injEq] at read'
  cases read'
  exact ⟨rfl,rfl⟩

private theorem selection (s : Sym) (localVis : bindOf s = 0#u8 → vis s = 0#u8) :
    bald_elf_replace_image.eligible (asImage s) = ok (bindOf s != 0#u8 && s.shndx != 0#u32) := by
  have binding' : bald_elf_replace_elf.Symbol.impl.binding (asImage s) = ok (bindOf s) := rfl
  have visible : bald_elf_replace_elf.Symbol.impl.visibility (asImage s) = ok (vis s) := rfl
  have undef : lift (core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF) = ok 0#u32 := by
    rw [bald_elf_types.SHN_UNDEF]; rfl
  rw [bald_elf_replace_image.eligible,binding',bind_ok,bald_elf_types.STB_LOCAL]
  split
  · rename_i loc
    rw [visible,bind_ok,localVis loc,bald_elf_replace_elf.STV_DEFAULT,ite_eq_left rfl]
    simp [loc]
  · rename_i global
    rw [undef,bind_ok]
    simp [asImage,global]

variable {r : Request} {j : Job} {out : ByteArray}

theorem eligible_row (ok : prepare r = .ok j) (image : Executable j out)
    {i : Nat} {sym : Objects.Symbol} (row : (outputTables j).decoded.symbols[i]? = some sym)
    {g : Sym} {spelling : Bytes} (same : SameSymbol g spelling sym) :
    bald_elf_replace_image.eligible (asImage g) = Result.ok (decide ((outputTables j).firstGlobal ≤ i)) := by
  obtain ⟨other,local'⟩ := row_binding row
  have loc : bindOf g = 0#u8 ↔ sym.binding = 0 :=
    ⟨fun h => same.header.1.symm.trans (congrArg UScalar.val h),
      fun h => UScalar.eq_of_val_eq (same.header.1.trans h)⟩
  -- Only local rows need default visibility. A defined global is eligible
  -- even when its declarations request hidden or protected visibility.
  have localVis (h : bindOf g = 0#u8) : vis g = 0#u8 := by
    have zero : sym.info / 16 = 0 := loc.mp h
    apply UScalar.eq_of_val_eq
    rw [same.header.2.2,other,Job.other,ite_eq_left zero]
    rfl
  rw [selection g localVis]
  by_cases before : i < (outputTables j).firstGlobal
  · simp [loc.mpr (local'.mp before),Nat.not_le_of_gt before]
  have first := Nat.le_of_not_gt before
  have nonlocal : bindOf g ≠ 0#u8 := fun h => before (local'.mpr (loc.mp h))
  obtain ⟨_,_,_,_,_,_,defined,_⟩ := published_global ok image row first
  have nonzero : g.shndx ≠ 0#u32 := fun h => defined (same.sect.symm.trans (congrArg UScalar.val h))
  rw [decide_eq_true first, (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr nonlocal,bne_iff_ne.mpr nonzero⟩]

def ImageGlobal (j : Job) (out : ByteArray) (spelling : Bytes) (g : Sym) : Prop :=
  let info := (outputTables j).decoded
  ∃ i, i < info.symbols.size ∧ Reads out info i g spelling ∧ bald_elf_replace_image.eligible (asImage g) = ok true

theorem image_winner (ok : prepare r = .ok j) (image : Executable j out)
    (fits : out.size ≤ Std.Usize.max) {g : Sym} {spelling : Bytes}
    (present : ImageGlobal j out spelling g) :
    ∃ d, lookup j.source.input (key (spelling.val.map UScalar.val)) = some d ∧
      g.value.val = target (layout j) d ∧ g.size.val = d.size ∧ tag g ≠ 10#u8 := by
  obtain ⟨i,lt,read,pass⟩ := present
  have row := Array.getElem?_eq_getElem lt
  obtain ⟨g',nm,raw,same⟩ := read_row fits (tables (readback ok image)) row
  obtain ⟨rfl,rfl⟩ := read.unique raw
  rw [eligible_row ok image row same,Result.ok.injEq,decide_eq_true_eq] at pass
  obtain ⟨d,win,addr,size,_,ty,_⟩ := published_global ok image row pass
  refine ⟨d,by rwa [same.spelling],same.value.trans addr,same.size.trans size,?_⟩
  have h := same.header.2.1.trans_le ty
  intro eq
  rw [eq] at h
  revert h; decide

end LinkReference.Binding
