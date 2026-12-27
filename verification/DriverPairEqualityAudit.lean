import DriverPairEqualityFields
import DriverPairEqualityFinish
import DriverEntryPairExamples
import DriverPCNumberExamples
import SystemLinkMeaningGrown

/-! Invert the meaning check on the selected two-object program. No
layout, addresses or field contents come from the reference writer. -/
namespace LinkReference.Equivalence.DriverPairEquality
open SystemLink SystemLink.Meaning Relr
open DriverPCNumber.Examples (code target pc32)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev selected := DriverPositiveExample.PC.case.program
private abbrev audit (w : SystemLink.Meaning.Places) (f : File) : Case := ⟨selected,w,f⟩

variable {w : SystemLink.Meaning.Places} {f : File} {s p : Nat}

private theorem source : (audit w f).data 0 = code := by
  change DriverPositiveExample.PC.case.data 0 = code
  kernel_rfl
private theorem destination : (audit w f).data 3 = target := by
  change DriverPositiveExample.PC.case.data 3 = target
  kernel_rfl

/-- The only accepted edit of the caller is the four-byte relative
field. In particular this LEA is neither a call nor a GOT relaxation. -/
private theorem relative {ch : Case.Change}
    (near : (audit w f).near (s+3) 4 = some p)
    (ok : (audit w f).field s 0 code pc32 (.whole .relative 4 .signed) = some ch) :
    ch = (3,4) ∧ f.still (s+3) 4 = true ∧
    w.base[(1,1)]? = some (((↑(s+3 : Nat) : Int)+disp f.bytes p-(-4)) % 2^64).toNat := by
  let c := audit w f
  have read : c.number (s+3) 4 = some (Elf.number f.bytes p 4) :=
    congrArg (Option.map (fun q => Elf.number f.bytes q 4)) near
  have where_ : c.place (c.link.key 0 2) = .inside 1 1 0 := DriverPositiveExample.PC.crossFile.2.1
  have direct : c.indirect (c.link.key 0 2) = false := by rfl
  have fixed : c.dynamic (c.link.key 0 2) = false := by rfl
  have plain : Case.mergeable c.link.source.files[1]!.sections[1]! = false := by
    change Case.mergeable target = false
    kernel_rfl
  have notCall : [0xe8,0xe9].contains (Elf.bytes code.data (3-1)) = false := by rfl
  change c.field _ _ _ _ _ = _ at ok
  unfold Case.field at ok
  simp only [Rule.whole,pc32,read,Option.bind_eq_bind,Option.bind_some,notCall,
    Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false] at ok
  obtain ⟨test,eq⟩ := Option.ite_some_none_eq_some.mp ok
  obtain ⟨⟨quiet,_⟩,stands⟩ := Bool.and_eq_true_iff.mp test |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨eq.symm,quiet,?_⟩
  simp only [Case.stands,where_,fixed,direct,plain,Bool.false_eq_true,ite_false,
    Case.home,Nat.add_zero,Option.map_id_fun',id,beq_iff_eq] at stands
  exact stands

private theorem row {cs : List Case.Change}
    (changes : (audit w f).changes s 0 code = some cs)
    (near : (audit w f).near (s+3) 4 = some p) :
    (∀ ch ∈ cs, ch = (3,4)) ∧ f.still (s+3) 4 = true ∧
    w.base[(1,1)]? = some (((↑(s+3 : Nat) : Int)+disp f.bytes p-(-4)) % 2^64).toNat := by
  obtain ⟨from_,_,_,skip,first,each,all⟩ := Short.changes_each changes
  have len : code.relocs.size = 1 := by rfl
  have one (ch : Case.Change) (found : Short.Found (audit w f) s 0 code from_ 0 (skip 1) ch) :
      (audit w f).field s 0 code pc32 (.whole .relative 4 .signed) = some ch := by
    unfold Short.Found at found
    rw [show code.relocs[0]! = pc32 by rfl] at found
    have normal : Case.threadCode pc32.code = false := rfl
    simp only [normal,Bool.false_eq_true,ite_false] at found
    obtain ⟨_,rule,lookup,field⟩ := found
    have eq : rule = .whole .relative 4 .signed := Option.some.inj (lookup.symm.trans rfl)
    rw [← eq]
    exact field
  have hit := each 0 (by omega)
  rw [ite_eq_right (by simp [first])] at hit
  obtain ⟨ch,_,found⟩ := hit
  refine ⟨?_,(relative near (one ch found)).2⟩
  intro x mem
  obtain ⟨i,lt,_,hx⟩ := all x mem
  obtain rfl : i = 0 := by omega
  exact (relative near (one x hx)).1

/-- All offsets are file offsets except the two virtual bases s and t.
The chosen bases refer to different input files, even though both
contributions have section number one. -/
structure Text (w : SystemLink.Meaning.Places) (f : File) (s t p q : Nat) : Prop where
  entry : Elf.number f.bytes 24 8 = s
  start : f.view.start = s
  caller : w.base[(0,1)]? = some s
  callee : w.base[(1,1)]? = some t
  separated : s+8 ≤ t ∨ t+1 ≤ s
  access : f.view.allows 5 s 8 = true ∧ f.view.allows 5 t 1 = true
  mapCaller : f.view.offset f.bytes s 8 = some p
  mapCallee : f.view.offset f.bytes t 1 = some q
  mapField : f.view.offset f.bytes (s+3) 4 = some (p+3)
  lea : Elf.bytes f.bytes p = 72 ∧ Elf.bytes f.bytes (p+1) = 141 ∧ Elf.bytes f.bytes (p+2) = 5
  returns : Elf.bytes f.bytes (p+7) = 195 ∧ Elf.bytes f.bytes q = 195
  quiet : f.still (s+3) 4 = true
  effective : (s : Int)+7+disp f.bytes (p+3) = t

theorem layout (read : File.open f.bytes w.startup = .ok f)
    (all : ∀ test ∈ (audit w f).conditions, test.2 = true) :
    ∃ s t p q, Text w f s t p q := by
  let c := audit w f
  have sections : c.sections = true := all _ (List.mem_of_getElem? (i := 0) rfl)
  have apart : c.apart = true := all _ (List.mem_of_getElem? (i := 2) rfl)
  have enters : c.enters = true := all _ (List.mem_of_getElem? (i := 4) rfl)
  have pages : c.pages = true := all _ (List.mem_of_getElem? (i := 26) rfl)
  let s := Elf.number f.bytes 24 8
  have caller : w.base[(0,1)]? = some s := by
    have h := (DriverEntryPair.decoded DriverPositiveExample.PC.selectedStart
      (w := w) read).mp enters
    simpa using h
  have a : (0,s) ∈ c.present := Short.mem_present.mpr ⟨by change 0 < 6; decide,by
    rw [show (c.program.atoms[0]!.file,c.program.atoms[0]!.data.index) = (0,1) by rfl]
    exact caller⟩
  have ac : Case.whole (c.data 0) = true := by
    rw [show c.data 0 = code from source]; kernel_rfl
  have asz : (c.data 0).size = 8 := by
    rw [show c.data 0 = code from source]; kernel_rfl
  have az : (c.data 0).zero = false := by
    rw [show c.data 0 = code from source]; kernel_rfl
  obtain ⟨p,cs,src,changes,copy,rx⟩ := stored sections a ac (by omega) az
  rw [asz] at src
  have field : c.near (s+3) 4 = some (p+3) :=
    Mapping.mapRange_subrange f.read.layout src 3 4 (by decide) (by decide)
  change (audit w f).changes s _ _ = _ at changes
  rw [show c.program.atoms[0]!.file = 0 by rfl,source] at changes
  obtain ⟨only,quiet,callee⟩ := row changes field
  generalize ht : (((↑(s+3 : Nat) : Int)+disp f.bytes (p+3)-(-4)) % 2^64).toNat = t at callee
  have b : (3,t) ∈ c.present := Short.mem_present.mpr ⟨by change 3 < 6; decide,by
    rw [show (c.program.atoms[3]!.file,c.program.atoms[3]!.data.index) = (1,1) by rfl]
    exact callee⟩
  have bc : Case.whole (c.data 3) = true := by
    rw [show c.data 3 = target from destination]; kernel_rfl
  have bsz : (c.data 3).size = 1 := by
    rw [show c.data 3 = target from destination]; kernel_rfl
  have bz : (c.data 3).zero = false := by
    rw [show c.data 3 = target from destination]; kernel_rfl
  obtain ⟨q,ds,dst,other,ret,ry⟩ := stored sections b bc (by omega) bz
  rw [bsz] at dst
  have sep := (Short.apart_two apart).1 _ _ _ _ a b (by decide) (by omega) (by omega)
    ac bc (by simp [az]) (by simp [bz])
  rw [asz,bsz] at sep
  have unchanged (j : Nat) (lt : j < 8) (gap : j < 3 ∨ 7 ≤ j) :
      Elf.bytes f.bytes (p+j) = Elf.bytes code.data j := by
    have eq := Short.copies_byte copy (j := j) (by omega) (by
      intro ch mem
      rw [only ch mem]
      simp only
      omega)
    rw [show c.data 0 = code from source] at eq
    exact eq
  have last : Elf.bytes f.bytes q = Elf.bytes target.data 0 := by
    obtain ⟨_,_,_,_,_,_,every⟩ := Short.changes_each other
    have eq := Short.copies_byte ret (j := 0) (by omega) (by
      intro ch mem
      obtain ⟨i,lt,_⟩ := every ch mem
      rw [show (c.data 3).relocs.size = 0 by
        rw [show c.data 3 = target from destination]; kernel_rfl] at lt
      omega)
    rw [show c.data 3 = target from destination] at eq
    exact eq
  rw [show c.data 0 = code from source,show code.writes = false by kernel_rfl,
    show code.code = true by kernel_rfl,show code.size = 8 by kernel_rfl] at rx
  rw [show c.data 3 = target from destination,show target.writes = false by kernel_rfl,
    show target.code = true by kernel_rfl,show target.size = 1 by kernel_rfl] at ry
  refine ⟨s,t,p,q,rfl,(DriverEntrySymbol.opened read).2,caller,callee,sep,⟨rx,ry⟩,src,dst,field,
    ⟨?_,?_,?_⟩,⟨?_,?_⟩,quiet,exactTarget (low pages src) (low pages dst) (range _ _) ht⟩
  · exact (unchanged 0 (by decide) (by decide)).trans (by rfl)
  · exact (unchanged 1 (by decide) (by decide)).trans (by rfl)
  · exact (unchanged 2 (by decide) (by decide)).trans (by rfl)
  · exact (unchanged 7 (by decide) (by decide)).trans (by rfl)
  · exact last.trans (by rfl)

#print axioms layout
end
end LinkReference.Equivalence.DriverPairEquality
