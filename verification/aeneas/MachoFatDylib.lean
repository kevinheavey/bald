import MachoFatChoice
import ParseRun
import MachoLinkBaldFile

/-! **A dylib out of a universal file.** Bald and the Lean linker take the same slice for a link. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ControlFlow bald_macho_fat
open MachoLink (Arch)
open MachoLink.Read (universal slices archOf)
namespace MachoFatDylib
open ParseRun MachoFatChoice
open LinkBytes (bytes)
open MachoFatWords (big)

/-- Whether a file starts like a universal one. -/
def Marked (l : List Std.U8) : Prop := 8 ≤ l.length ∧ (big (Stub.field l 0 4) = 0xcafebabe ∨ big (Stub.field l 0 4) = 0xcafebabf)

theorem magic_ok (m : Std.U32) : ∃ o, IndexFormat.from_magic m = ok o ∧ (o = none ↔ ¬ (m.val = 0xcafebabe ∨ m.val = 0xcafebabf)) ∧ ∀ f, o = some f → (m.val = 0xcafebabf ↔ f = .Fat64) := by
  unfold IndexFormat.from_magic
  split
  · exact ⟨_,rfl,⟨fun h => (by cases h),fun h => absurd (.inl rfl) h⟩,by rintro f h; cases h; exact ⟨fun h => absurd h (by decide),fun h => by cases h⟩⟩
  · exact ⟨_,rfl,⟨fun h => (by cases h),fun h => absurd (.inr rfl) h⟩,by rintro f h; cases h; exact ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · rename_i a b
    have a : ¬ m.val = 0xcafebabe := fun e => a (UScalar.eq_of_val_eq e)
    have b : ¬ m.val = 0xcafebabf := fun e => b (UScalar.eq_of_val_eq e)
    exact ⟨_,rfl,by simp [a,b],by rintro f h; cases h⟩

theorem fat_ok {d : Slice Std.U8} {b} (h : is_fat d = ok b) : b = true ↔ Marked d.val := by
  unfold is_fat at h
  rcases tested h with ⟨c,h⟩ | ⟨c,h⟩
  · have c : 8 ≤ d.val.length := by have : 8 ≤ (Slice.len d).val := c; simpa using this
    obtain ⟨w,r1,w_⟩ := read32 d 0#usize (by simpa using (by omega : 4 ≤ d.val.length))
    rw [r1] at h
    obtain ⟨o,r2,none_,_⟩ := magic_ok w
    peel h with x hx
    have hx := same hx
    subst hx
    peel h with o1 h1
    have h1 : IndexFormat.from_magic w = ok o1 := h1
    rw [r2] at h1
    cases same h1
    rw [← same h]
    unfold Marked
    rw [show (0#usize : Std.Usize).val = 0 from rfl] at w_
    rw [← w_]
    cases o with
    | none => simp [core.option.Option.is_some,c]; have := none_.mp rfl; simpa using this
    | some f => simp only [core.option.Option.is_some,Option.isSome_some,true_iff]; exact ⟨c,Decidable.byContradiction fun no => by simp at none_; exact no (by omega)⟩
  · have c : ¬ 8 ≤ d.val.length := by intro k; exact c (show 8 ≤ (Slice.len d).val by simpa using k)
    rw [← same h]; simp [Marked,c]

theorem universal_ok {l : List Std.U8} : universal (bytes l) = true ↔ Marked l ∧ big (Stub.field l 4 4) < 43 := by
  unfold universal
  have r1 := MachoFatWords.read l 0 4
  have r2 := MachoFatWords.read l 4 4
  constructor
  · intro h
    split at h
    · rename_i m n e1 e2
      obtain ⟨_,rfl⟩ := (r1 m (by decide)).mp e1
      obtain ⟨c,rfl⟩ := (r2 n (by decide)).mp e2
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      exact ⟨⟨c,h.1⟩,h.2⟩
    · cases h
  · rintro ⟨⟨c,m⟩,n⟩
    rw [(r1 _ (by decide)).mpr ⟨by omega,rfl⟩,(r2 _ (by decide)).mpr ⟨c,rfl⟩]
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨m,n⟩

/-- An image doesn't start like a universal file. -/
theorem image_unmarked {l : List Std.U8} {h} (image : MachoLink.Read.readHeader (bytes l) = .ok h) : ¬ Marked l := by
  rintro ⟨c,m⟩
  obtain ⟨_,_,_,_,_,magic,_⟩ := MachoLink.Read.header_walk image
  match l, c with
  | a::b::c::d::rest, _ =>
    have small (x : Std.U8) : x.val < 256 := by scalar_tac
    have := small a; have := small b; have := small c; have := small d
    have value : CoreLink.field (bytes (a::b::c::d::rest)) 0 4 = .ok (Stub.unsigned [a,b,c,d]) := LinkFields.field_unsigned _ 0 4 (by simp)
    rw [value] at magic
    have magic := Except.ok.inj magic
    simp only [Stub.field,List.drop_zero,List.take_succ_cons,List.take_zero] at m
    simp only [MachoFatWords.big_cons,show big [] = 0 from rfl,List.length_cons,List.length_nil] at m
    simp only [Stub.unsigned] at magic
    omega

/-- What a link for an architecture asks for. -/
def Target (arch : Arch) (cpu : Std.I32) (sub : Option Std.I32) : Prop := match arch with
  | .x64 => cpu.val = 0x01000007 ∧ ∀ s, sub = some s → s.bv.toNat % 2^24 = 3
  | .arm64 => cpu.val = 0x0100000c ∧ ∀ s, sub = some s → s.bv.toNat % 2^24 = 0
  | .arm64e => cpu.val = 0x0100000c ∧ ∃ s, sub = some s ∧ s.bv.toNat % 2^24 = 2

def cpuOf : Arch → Nat
  | .x64 => 0x01000007
  | _ => 0x0100000c
def subOf : Arch → Nat
  | .x64 => 3
  | .arm64 => 0
  | .arm64e => 2

theorem target_ok {arch cpu sub} (t : Target arch cpu sub) : cpu.bv.toNat = cpuOf arch ∧ ∃ r, wanted_subtype cpu sub = ok r ∧ r.bv.toNat = subOf arch := by
  obtain ⟨r,run,is⟩ := wanted_exact cpu sub
  have at_ (n : Std.I32) (e : cpu.val = n.val) : cpu = n := IScalar.eq_of_val_eq e
  cases arch with
  | x64 =>
    obtain ⟨c,rest⟩ := t
    obtain rfl := at_ 0x01000007#i32 c
    refine ⟨rfl,r,run,is.trans ?_⟩
    cases sub with
    | none => rfl
    | some s => exact rest s rfl
  | arm64 =>
    obtain ⟨c,rest⟩ := t
    obtain rfl := at_ 0x0100000c#i32 c
    refine ⟨rfl,r,run,is.trans ?_⟩
    cases sub with
    | none => rfl
    | some s => exact rest s rfl
  | arm64e =>
    obtain ⟨c,s,rfl,rest⟩ := t
    obtain rfl := at_ 0x0100000c#i32 c
    exact ⟨rfl,r,run,is.trans rest⟩

/-- Slices with code, for the kinds of ARM processors that Apple's tools know. -/
def Usual (all : List (Nat × Nat × ByteArray)) : Prop := ∀ s ∈ all, s.2.2.size ≠ 0 ∧ (s.1 = 0x0100000c → s.2.1 % 2^24 = 0 ∨ s.2.1 % 2^24 = 2)

theorem find_same {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x::l, h => by rw [List.find?_cons,List.find?_cons,h x (by simp),find_same fun y m => h y (List.mem_cons_of_mem _ m)]

theorem arch_x64 (c s : Nat) : (archOf c s == some .x64) = decide (c = 0x01000007 ∧ s % 2^24 = 3) := by
  unfold archOf
  split <;> simp_all
theorem arch_arm (c s : Nat) (h : c = 0x0100000c → s % 2^24 = 0 ∨ s % 2^24 = 2) : (archOf c s == some .arm64) = decide (c = 0x0100000c ∧ s % 2^24 = 0) := by
  unfold archOf
  split <;> simp_all
theorem arch_arme (c s : Nat) : (archOf c s == some .arm64e) = decide (c = 0x0100000c ∧ s % 2^24 = 2) := by
  unfold archOf
  split <;> simp_all

/-- The Lean linker's choice is the slice for the subtype, or else the first for the CPU. -/
theorem second_ok {all : List (Nat × Nat × ByteArray)} (usual : Usual all) (arch : Arch) {b}
    (h : (((all.find? fun s => archOf s.1 s.2.1 == some arch).map (·.2.2)).or (match arch with
      | .x64 => none
      | .arm64 => (all.find? fun s => archOf s.1 s.2.1 == some .arm64e).map (·.2.2)
      | .arm64e => (all.find? fun s => archOf s.1 s.2.1 == some .arm64).map (·.2.2))) = some b) :
    ((all.find? fun s => s.1 = cpuOf arch ∧ s.2.1 % 2^24 = subOf arch).or (all.find? fun s => s.1 = cpuOf arch)).map (·.2.2) = some b := by
  have e1 := find_same (l := all) (p := fun s => archOf s.1 s.2.1 == some .x64) (q := fun s => decide (s.1 = 0x01000007 ∧ s.2.1 % 2^24 = 3)) fun s _ => arch_x64 _ _
  have e2 := find_same (l := all) (p := fun s => archOf s.1 s.2.1 == some .arm64) (q := fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = 0)) fun s m => arch_arm _ _ (usual s m).2
  have e3 := find_same (l := all) (p := fun s => archOf s.1 s.2.1 == some .arm64e) (q := fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = 2)) fun s _ => arch_arme _ _
  -- If there is none for the subtype, any slice for the CPU has the other one.
  have other {x y : Nat} (xy : ∀ s ∈ all, s.1 = 0x0100000c → s.2.1 % 2^24 = x ∨ s.2.1 % 2^24 = y) (no : all.find? (fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = x)) = none) :
      all.find? (fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = y)) = all.find? fun s => decide (s.1 = 0x0100000c) := by
    refine find_same fun s m => ?_
    have n := List.find?_eq_none.mp no s m
    have := xy s m
    simp only [decide_eq_true_eq] at n
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun h => h.1,fun h => ⟨h,(this h).resolve_left fun k => n ⟨h,k⟩⟩⟩
  cases arch with
  | x64 =>
    simp only [e1,Option.or_none] at h
    show ((all.find? fun s => decide (s.1 = 0x01000007 ∧ s.2.1 % 2^24 = 3)).or _).map _ = _
    obtain ⟨x,a,e⟩ := Option.map_eq_some_iff.mp h
    rw [a]; exact congrArg some e
  | arm64 =>
    simp only [e2,e3] at h
    show ((all.find? fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = 0)).or (all.find? fun s => decide (s.1 = 0x0100000c))).map _ = _
    cases a : all.find? fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = 0) with
    | some x => rw [a] at h; exact h
    | none => rw [a,other (fun s m => (usual s m).2) a] at h; simpa using h
  | arm64e =>
    simp only [e2,e3] at h
    show ((all.find? fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = 2)).or (all.find? fun s => decide (s.1 = 0x0100000c))).map _ = _
    cases a : all.find? fun s => decide (s.1 = 0x0100000c ∧ s.2.1 % 2^24 = 2) with
    | some x => rw [a] at h; exact h
    | none => rw [a,other (fun s m => ((usual s m).2 · |>.symm)) a] at h; simpa using h

theorem select_ok {nm : Str} {d s : Slice Std.U8} {cpu : Std.I32} {sub : Option Std.I32} {arch : Arch} (t : Target arch cpu sub) (run : fat_slice_for nm d cpu sub = ok (.Ok s)) {b : ByteArray}
    (lean : MachoLink.Read.choose arch (bytes d.val) = .ok b) (u : universal (bytes d.val) = true) (usual : ∀ all, slices (bytes d.val) = .ok all → Usual all.toList) : bytes s.val = b := by
  obtain ⟨⟨long,magic⟩,count⟩ := universal_ok.mp u
  unfold MachoLink.Read.choose at lean
  rw [u] at lean
  simp only [Bool.not_true,Bool.false_eq_true,ite_false] at lean
  obtain ⟨all,e1,lean⟩ := CoreLink.bind_ok.mp lean
  have us := usual all e1
  obtain ⟨cpu_,want,w1,w2⟩ := target_ok t
  unfold fat_slice_for at run
  peel run with r h1
  peel run with cf go
  rcases branched.mp go with ⟨x,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual run).elim
  cases x with
  | Err why =>
    exfalso
    simp only at run
    repeat (replace run := ParseRun.bind_ok.mp run; obtain ⟨_,_,run⟩ := run)
    cases same run
  | Ok y =>
  cases same run
  unfold select_slice at h1
  obtain ⟨m,m1,m_⟩ := read32 d 0#usize (by simpa using (by omega : 4 ≤ d.val.length))
  obtain ⟨n,n1,n_⟩ := read32 d 4#usize long
  have be {p : Std.Usize} {w : Std.U32} (e : bald_binary_read.read_u32_be d p = ok (some w)) {r} (h : be32 d p = ok r) : r = .Ok w := by
    unfold be32 at h
    rw [e] at h
    peel h with o ho
    cases same ho
    exact (same h).symm
  peel h1 with r1 k1
  obtain rfl := be m1 k1
  peel h1 with cf go
  rcases branched.mp go with ⟨_,eq,rfl⟩ | ⟨e,eq,_⟩
  case inr => cases eq
  cases eq
  obtain ⟨o,o1,none_,wide⟩ := magic_ok m
  peel h1 with o' k2
  obtain rfl : o = o' := same (o1.symm.trans k2)
  have magic : m.val = 0xcafebabe ∨ m.val = 0xcafebabf := by rw [m_]; exact magic
  cases o with
  | none => exact absurd magic (none_.mp rfl)
  | some f =>
  peel h1 with r2 k3
  cases same k3
  peel h1 with cf go
  rcases branched.mp go with ⟨_,eq,rfl⟩ | ⟨e,eq,_⟩
  case inr => cases eq
  cases eq
  peel h1 with r3 k4
  obtain rfl := be n1 k4
  peel h1 with cf go
  rcases branched.mp go with ⟨_,eq,rfl⟩ | ⟨e,eq,_⟩
  case inr => cases eq
  cases eq
  peel h1 with nfat k5
  have nfat_ : nfat.val = n.val := by rw [← same k5]; simp
  rcases tested h1 with ⟨over,_⟩ | ⟨_,h1⟩
  · have over : 64 < nfat.val := over
    have n_ : n.val = big (Stub.field d.val 4 4) := n_
    omega
  peel h1 with i k6
  obtain rfl : want = i := same (w1.symm.trans k6)
  peel h1 with r4 k7
  obtain ⟨found,c1,c2⟩ := choose_reference d f nfat ⟨cpu,want⟩ (by rw [← wide f rfl,m_]; rfl) (nfat_.trans n_) long e1 (fun s m => (us s m).1)
  obtain rfl : _ = r4 := same (c1.symm.trans k7)
  peel h1 with r5 k8
  cases same k8
  peel h1 with cf go
  rcases branched.mp go with ⟨_,eq,rfl⟩ | ⟨e,eq,_⟩
  case inr => cases eq
  cases eq
  rw [cpu_,w2] at c2
  -- The Lean linker's choice.
  have there := second_ok us arch (b := b) (by
    simp only [Array.find?_toList]
    cases arch <;> simp only at lean ⊢ <;> split at lean <;> first | (rename_i e; cases lean; exact e) | cases lean)
  rw [there] at c2
  cases found with
  | none => cases c2
  | some p =>
  obtain ⟨start,stop⟩ := p
  peel h1 with cut_ k9
  cases same h1
  have part_ : s.val = Stub.field d.val start.val (stop.val-start.val) ∧ start.val ≤ stop.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at k9
    split at k9
    · rename_i le
      cases same k9
      exact ⟨by simp [Stub.field,List.slice],le.1⟩
    · exact (failed k9).elim
  have c2 : (bytes d.val).extract start.val stop.val = b := Option.some.inj c2
  rw [part_.1,← LinkFields.bytes_extract,← c2]
  congr 1
  omega

/-- What the last steps return is the image, or an error. -/
macro "returned " h:ident : tactic =>
  `(tactic| (peel $h:ident with _kind _k1
             peel $h:ident with _good _k2
             rcases tested $h:ident with ⟨_,$h:ident⟩ | ⟨_,$h:ident⟩
             · cases same $h:ident; rfl
             rcases tested $h:ident with ⟨_,$h:ident⟩ | ⟨_,$h:ident⟩
             · peel $h:ident with _good _k2
               rcases tested $h:ident with ⟨_,$h:ident⟩ | ⟨_,$h:ident⟩
               · cases same $h:ident; rfl
               exfalso
               repeat (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨_,_,$h:ident⟩ := $h:ident)
               cases same $h:ident
             · exfalso
               repeat (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨_,_,$h:ident⟩ := $h:ident)
               cases same $h:ident))

/-- **Bald takes the image of a dylib that the Lean linker takes**, whether or not it is in a universal file. -/
theorem dylib_slice_ok {exec : Bool} {nm : Str} {d s : Slice Std.U8} {cpu : Std.I32} {sub : Option Std.I32} {arch : Arch} (t : Target arch cpu sub) (run : dylib_slice exec nm d cpu sub = ok (.Ok s)) {b : ByteArray} {h}
    (lean : MachoLink.Read.choose arch (bytes d.val) = .ok b) (image : MachoLink.Read.readHeader b = .ok h) (usual : universal (bytes d.val) = true → ∀ all, slices (bytes d.val) = .ok all → Usual all.toList) :
    bytes s.val = b := by
  have whole : universal (bytes d.val) = false → b = bytes d.val := by
    intro no
    unfold MachoLink.Read.choose at lean
    rw [no] at lean
    exact (Except.ok.inj lean).symm
  unfold dylib_slice at run
  peel run with f hf
  have f_ := fat_ok hf
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · peel run with r e1
    peel run with cf go
    rcases branched.mp go with ⟨x,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    case inr => exact (residual run).elim
    have x_ : x = s := by returned run
    subst x_
    cases u : universal (bytes d.val) with
    | true => exact select_ok t e1 lean u (usual u)
    | false => rw [whole u] at image; exact absurd (f_.mp yes) (image_unmarked image)
  · have x_ : d = s := by returned run
    subst x_
    refine (whole ?_).symm
    cases u : universal (bytes d.val) with
    | true => exact absurd (f_.mpr (universal_ok.mp u).1) no
    | false => rfl
#print axioms dylib_slice_ok
end MachoFatDylib
