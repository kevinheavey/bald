import DriverReadPages
import DriverStartupWordsTests

/-! An existing static executable with a live IRELATIVE relocation.
PT_NULL must survive reading but cannot grant access to its address. -/
namespace DriverReadPages.Tests
open SystemLink SystemLink.Meaning DriverStaticProtection
open SystemLink.Meaning.DriverStaticProtection.Tests (image good places sample witness readOnly checks)
open Relr.Dynamic.Place (Load)

def rows (flags : Nat) : List Segment :=
  [⟨1,5,0,0x400000,257,257,4096,0x400000⟩,
   ⟨1,flags,4096,0x401000,0,8,4096,0x401000⟩,
   ⟨0,4,4096,0x401000,0,0,1,0x401000⟩]

def rx : Load := ⟨0x400000,0,0x400000,5,257,257,[]⟩
def entry : Entry := ⟨0x401000,37,0,0x400100⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem prefixBytes (flags : Nat) :
    Serialized (image 0 flags 8) (rows flags) := by
  open Relr.Elf in
    refine ⟨Format.ident {} ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
      digits 8 0x400100, digits 12 0 ++ digits 2 64, digits 2 64 ++ digits 4 0,
      digits 8 0x401000 ++ digits 8 37 ++ digits 8 0x400100 ++ [0xc3],
      by decide,by decide,by decide,?_⟩
  simp [image,rows,encoded,program,DriverNoUnwindHeader.joined,
    Relr.Elf.Format.writeProgram,Relr.Elf.Format.encode]

private theorem transfer {b : ByteArray} {c : Case} {flags : Nat} (fit : flags < 256^4)
    (bytes : Serialized b (rows flags)) (ok : File.open b places.startup = .ok c.file) :
    Readback c.view (rows flags) ∧ c.view.allows 5 0x400100 1 = true ∧
    (∀ e, Writable c e → e.site+8 ≤ 0x400000 ∨ 0x400101 ≤ e.site) ∧
    (Writable c entry ↔ flags &&& 2 = 2) := by
  have fits : ∀ s ∈ rows flags, Fits s := by simp [rows,Fits,fit]
  have order : (loads (rows flags)).Pairwise DriverDataPages.before := by
    change [rx,⟨0x401000,4096,0x401000,flags,8,0,[]⟩].Pairwise DriverDataPages.before
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_singleton ..⟩
    rw [List.forall_mem_singleton]
    change CoreLink.Layout.alignUp (0x400000+257) 4096 ≤ 0x401000/4096*4096
    decide +kernel
  obtain ⟨exec,away,writes⟩ := protection (c := c) bytes (by simp [rows]) fits ok
    order (rx := rx) (by simp [loads,rows,rx]) rfl
  refine ⟨readback bytes (by simp [rows]) fits ok,exec _ _ (by decide) (by decide),away,?_⟩
  rw [writes]
  simp [loads,rows,entry]

theorem startup :
    File.open (image 0 6 8) places.startup = .ok good.file ∧
    Readback good.view (rows 6) ∧ good.view.entries = [entry] ∧
    good.view.allows 5 0x400100 1 = true ∧ Writable good entry ∧
    (∀ e, Writable good e → e.site+8 ≤ 0x400000 ∨ 0x400101 ≤ e.site) := by
  obtain ⟨r,exec,away,write⟩ := transfer (c := good) (flags := 6) (by decide) (prefixBytes 6) witness.1
  exact ⟨witness.1,r,DriverStartupWords.Tests.bss.1,exec,write.mpr rfl,away⟩

-- Recover the successful open from the checked projection without reducing the file again.
private theorem openedFile {x : Except String File} {f : File}
    (h : x.toOption = some f) : x = .ok f := by
  cases x <;> simp_all [Except.toOption]

/-- Just the low byte of the second p_flags changes. The same record
is still parsed, and now fails the full-word permission test. -/
theorem altered :
    ∃ f, File.open ((image 0 6 8).set! 124 4) places.startup = .ok f ∧
      Readback f.view (rows 4) ∧ f.view.segments = good.view.segments ∧
      f.view.entries = [entry] ∧ f.view.allows 5 0x400100 1 = true ∧
      ¬ Writable (sample f) entry ∧ (sample f).fillable = false := by
  rw [show (image 0 6 8).set! 124 4 = image 0 4 8 by kernel_rfl]
  have result := readOnly
  unfold checks at result
  have h : (File.open (image 0 4 8) places.startup).toOption.map (·.view.entries) =
      some [entry] := by decide +kernel
  obtain ⟨f,found,eq⟩ := Option.map_eq_some_iff.mp h
  have ok := openedFile found
  obtain ⟨r,exec,_,write⟩ := transfer (c := sample f) (flags := 4) (by decide) (prefixBytes 4) ok
  refine ⟨f,ok,r,?_,eq,exec,fun w => absurd (write.mp w) (by decide),?_⟩
  · change (sample f).view.segments = _
    rw [r.segments,startup.2.1.segments]
    rfl
  · simp [ok,Except.toOption] at result
    exact result.2

/-- Exercise the other parser branch. A writable PT_DYNAMIC precedes
the only LOAD, covers its final 16 bytes and has a different alignment.
Its flags must not make the read-only LOAD writable. -/
private def dynamicRows : List Segment :=
  [⟨2,6,176,0x4000b0,16,16,8,0x5000b0⟩,
   ⟨1,4,0,0x400000,192,192,4096,0x500000⟩]

open Relr.Elf in
private def dynamicFile : ByteArray :=
  ⟨(Format.ident {} ++ digits 9 0 ++ digits 2 3 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 0 ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++
    digits 2 2 ++ digits 2 64 ++ digits 4 0 ++ dynamicRows.flatMap encoded ++
    digits 16 0).toArray⟩

open Relr.Elf in
theorem dynamic :
    ∃ f, File.open dynamicFile none = .ok f ∧ Readback f.view dynamicRows ∧
      f.view.allows 4 0x4000b0 16 = true ∧ f.view.allows 2 0x4000b0 16 = false ∧
      f.view.loadedAt 0x4000b0 16 0x5000b0 = true := by
  have bytes : Serialized dynamicFile dynamicRows :=
    ⟨Format.ident {} ++ digits 9 0 ++ digits 2 3 ++ digits 2 62 ++ digits 4 1 ++ digits 8 0,
      digits 12 0 ++ digits 2 64,digits 2 64 ++ digits 4 0,digits 16 0,
      by decide,by decide,by decide,by simp [dynamicFile,dynamicRows]⟩
  have success : (File.open dynamicFile none).toOption.isSome = true := by decide +kernel
  obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp success
  have ok := openedFile found
  have r := readback bytes (by decide) (by simp [dynamicRows,Fits]) ok
  refine ⟨f,ok,r,?_⟩
  rw [View.allows,View.allows,View.loadedAt,r.access,r.physical]
  decide

#print axioms dynamic
#print axioms startup
#print axioms altered
end DriverReadPages.Tests
