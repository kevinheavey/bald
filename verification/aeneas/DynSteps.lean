import DynDriver
import SectionCourse

/-! **The tables of a dynamic link are a step of the output sections** (`SectionCourse`): Bald adds sections for them, and those of the inputs stay as they were, if none of them has the
name of a table. That is so unless an input has it (`RoomNames.unclaimed`), and unless an earlier step makes such a section (`SectionCourse.Step.fresh`). -/
open Aeneas Aeneas.Std Result
namespace DynSteps
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_sections AllPaths
open LayoutSeats DynNames DynDriver
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection)
open SectionCourse (Sec Step)
variable {σ : Type} [Foreign σ] [Calls σ]

def bytes (n : List Std.U8) : List Nat := n.map (·.val)

theorem bytes_same {n m : List Std.U8} (h : bytes n = bytes m) : n = m :=
  List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h

/-- The plain view of a section. -/
def sec (s : OutputSection) : Sec := ⟨bytes s.name.val,s.size.val,s.align.val,s.flags.val,s.sh_type.val⟩
def secs (o : OutSecs) : List Sec := o.secs.val.map sec

theorem fresh {a : OutSecs} {m : List Std.U8} (free : ∀ s ∈ secs a, s.name ≠ bytes m) : Fresh a m := by
  intro k s f e
  exact free _ (List.mem_map_of_mem (List.mem_of_getElem? f)) (congrArg bytes e)

/-- Tables that no section is named after. -/
theorem step {a b : OutSecs} {n : Nat} {l : List (List Std.U8)} (h : Goes a b n l) (free : ∀ m ∈ l, Fresh a m) : Step (secs a) (secs b) (fun _ => 0) (l.map bytes) where
  kept k s f := by
    obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp (show (a.secs.val[k]?).map sec = some s by simpa [secs] using f)
    obtain ⟨t,g,e,same⟩ := h.kept k x at_
    obtain ⟨⟨size,align,-,flags⟩,type_⟩ := same fun m => free _ m k x at_ rfl
    refine ⟨sec t,by simp [secs,g],?_⟩
    have : sec t = sec x := by unfold sec; rw [e,size,align,flags,type_]
    rw [this]; exact .same _
  new k t le f := by
    obtain ⟨x,g,rfl⟩ := Option.map_eq_some_iff.mp (show (b.secs.val[k]?).map sec = some t by simpa [secs] using f)
    exact List.mem_map_of_mem (h.new k x (by simpa [secs] using le) g)

/-- **Each table that Bald makes** is a step: the words of the GOT (`LayoutSeats.got`), the code and the words of IFUNCs (`ifuncs`), the notes of Bald's own and the unwind records
(`OwnSeats`). -/
theorem makes {a b : OutSecs} {told : List Told} {ids} (h : Makes a b told ids) (names : PayloadSections.Names a) (free : ∀ t ∈ told, Fresh a t.2.1) :
    Step (secs a) (secs b) (fun _ => 0) ((told.map (·.2.1)).map bytes) :=
  step (h.goes names) fun m mm => by
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mm
    exact free t mt

private theorem data_bits {f : Std.U64} (h : f.val.testBit 0 = true ∧ f.val.testBit 1 = true) : ∀ i ∈ [0,1,2,10], (f ||| 3#u64).val.testBit i = f.val.testBit i := by
  intro i m
  rw [UScalar.val_or,Nat.testBit_or]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · rw [h.1]; rfl
  · rw [h.2]; rfl
  · rw [show (3#u64 : Std.U64).val.testBit 2 = false by decide,Bool.or_false]
  · rw [show (3#u64 : Std.U64).val.testBit 10 = false by decide,Bool.or_false]

/-- **The rooms for copies of a library's variables** are a step. They come behind what their section has, which `set_aside` has emptied in GNU mode. Alignments are powers of two. The
sections that get rooms are for data that the program can write, and no notes. -/
theorem copy_rooms {scripted : Bool} {a b : OutSecs} {slots : List bald_layout_dyn_copies.Slot} {ks : List bald_layout_merge_types.OutputSectionId} {offsets : List Std.U64}
    (h : CopyPlaces.Placed scripted a b slots ks offsets) (power : ∀ s ∈ a.secs.val, ∃ i, s.align.val = 2^i)
    (power' : ∀ k ∈ ks, k.val < a.secs.val.length → ∀ t, b.secs.val[k.val]? = some t → ∃ i, t.align.val = 2^i)
    (data : ∀ k ∈ ks, ∀ s, a.secs.val[k.val]? = some s → (s.flags.val.testBit 0 = true ∧ s.flags.val.testBit 1 = true) ∧ s.sh_type.val ≠ 7) :
    Step (secs a) (secs b) (fun _ => 0) (slots.map fun r => bytes (CopyPlaces.title scripted r)) where
  kept k s f := by
    obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp (show (a.secs.val[k]?).map sec = some s by simpa [secs] using f)
    obtain ⟨t,g,⟨called,size,align,-⟩,same⟩ := h.kept k x at_
    obtain ⟨flags,type_⟩ := h.limits k x t at_ g
    refine ⟨sec t,by simp [secs,g],?_⟩
    by_cases mine : ∃ j ∈ ks, j.val = k
    · obtain ⟨j,mj,rfl⟩ := mine
      obtain ⟨wa,note⟩ := data j mj x at_
      obtain ⟨m,em⟩ := power x (List.mem_of_getElem? at_)
      obtain ⟨n,en⟩ := power' j mj (List.getElem?_eq_some_iff.mp at_).1 t g
      refine ⟨by show bytes t.name.val = bytes x.name.val; rw [called],by simpa [sec] using size,Nat.dvd_zero _,⟨?_,fun _ => ?_⟩,?_,fun z => ?_,fun z => absurd z note⟩
      · show x.align.val ∣ t.align.val
        rw [em,en] at align ⊢
        exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp align)
      · show t.align.val ≠ 0
        rw [en]; exact (Nat.pow_pos (by decide)).ne'
      · show ∀ i ∈ [0,1,2,10], t.flags.val.testBit i = x.flags.val.testBit i
        rcases flags with e | e <;> rw [e]
        · exact fun _ _ => rfl
        · exact data_bits wa
      · rcases type_ with e | e
        · show x.sh_type.val = 8
          rw [← e]; exact z
        · exact absurd z (by show t.sh_type.val ≠ 8; rw [e]; unfold bald_elf_types.SHT_PROGBITS; decide)
    · obtain ⟨⟨s1,s2,s3,s4⟩,s5⟩ := same fun j mj e => mine ⟨j,mj,e⟩
      have : sec t = sec x := by unfold sec; rw [s1,s2,s3,s4,s5]
      rw [this]; exact .same _
  new k t le f := by
    obtain ⟨x,g,rfl⟩ := Option.map_eq_some_iff.mp (show (b.secs.val[k]?).map sec = some t by simpa [secs] using f)
    obtain ⟨r,mr,n⟩ := h.added k x (by simpa [secs] using le) g
    exact List.mem_map.mpr ⟨r,mr,congrArg bytes n.symm⟩

/-- **All tables of a dynamic x86-64 link** are such a step. -/
theorem tables {metadata : bald_layout_types.DynamicMetadata} {a : OutSecs} {resolution : bald_resolve_types.Resolution} {got : bald_got_types.GotTable} {iplt : bald_iplt_table.IpltTable}
    {plan : DynamicSectionPlan} {opts : bald_layout_dyn_options.DynamicOutputOptions} (U : Usual metadata a got iplt plan opts) (free : ∀ m ∈ made, ∀ s ∈ secs a, s.name ≠ bytes m) :
    Every (configure_dynamic_sections metadata a resolution got iplt plan opts) fun out => ∀ info n, out.1 = .Ok (info,n) → Step (secs a) (secs out.2.1) (fun _ => 0) (made.map bytes) :=
  fun out run info n e => step (named U out run info n e).1 fun m mm => fresh (free m mm)

#print axioms fresh
#print axioms step
#print axioms makes
#print axioms copy_rooms
#print axioms tables
end DynSteps
