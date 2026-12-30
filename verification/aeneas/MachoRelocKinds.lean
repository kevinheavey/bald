import MachoRelocEach
import MachoRelocSelector
import MachoRelocSigned
import MachoRelocX64Aim

/-! Every kind of relocation, in a section whose other fields may be done already. What Bald's tables have to answer is only about the
contents of the object file. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Rule Form)
open MachoLink.InPlace (Want Mild through want Touches)
namespace MachoRelocKinds
open MachoRelocBytes MachoRelocNames MachoRelocNear MachoRelocEach MachoRelocPointer MachoRelocData

variable {N E L T : Type}

/-! ### What the claim wants -/

/-- A call goes where `via` says. -/
def turn (via : Int → Int) (r : Rule) (a : MachoLink.Reloc.Aim) : MachoLink.Reloc.Aim :=
  match r.reach, a with
  | .call, .address t direct => .address (via t) direct
  | _, a => a

theorem turn_mild (via : Int → Int) : Mild (turn via) := by
  intro r a t h
  unfold turn at h
  split at h
  · cases h; exact ⟨_,rfl⟩
  · exact ⟨t,h⟩

theorem applyVia_through (via : Int → Int) (c : Context) (s : Site) (f : MachoLink.Fixup) (data : ByteArray) :
    applyVia via c s f data = through (turn via) c s f data := rfl

/-- What the claim wants of a fixup, if calls may go through a thunk. -/
def Wanted (via : Int → Int) (c : Context) (s : Site) (f : MachoLink.Fixup) : Want := want (turn via) (turn_mild via) c s f

/-! ### Bytes that are still as they were -/

variable {now data : Slice Std.U8} {f : Fixup} {c : Context} {s : Site} {pcrel : Bool} {target : MachoLink.Target}

/-- The bytes of a fixup are those of the object file. -/
def Fresh (c : Context) (f : MachoLink.Fixup) (now data : Slice Std.U8) : Prop :=
  now.val.length = data.val.length ∧ ∀ j, Touches c.arch f j → (bytes now.val).data[j]? = (bytes data.val).data[j]?

theorem Fresh.byte {g : MachoLink.Fixup} (h : Fresh c g now data) {j : Nat} (own : Touches c.arch g j) : now.val[j]? = data.val[j]? := by
  have := h.2 j own
  rw [bytes_get,bytes_get] at this
  exact Option.map_injective raw_injective this

theorem word_same {l m : List Std.U8} {p n : Nat} (same : ∀ j, p ≤ j → j < p+n → l[j]? = m[j]?) : word l p n = word m p n := by
  unfold word Stub.field
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_take]
  split
  · rw [List.getElem?_drop,List.getElem?_drop]; exact same _ (by omega) (by omega)
  · rfl

theorem Fresh.word {g : MachoLink.Fixup} (h : Fresh c g now data) {n : Nat} (n_le : n ≤ g.kind.width) :
    word now.val g.offset n = word data.val g.offset n :=
  word_same fun _ lo hi => h.byte ⟨by omega,by omega⟩

/-! ### arm64 -/

/-- What Bald's tables answer about an arm64 relocation, which refers to `target` in the object file. -/
inductive Arm (find : Names N E) (names : N) (c : Context) (s : Site) (f : Fixup) (pcrel : Bool) (data : Slice Std.U8) :
    MachoLink.Target → Prop
  /-- An instruction, or the distance to a slot. -/
  | code {i : Nat} {d : Resolved} {r : Rule} (entry : MachoRelocArm64.Entry f.kind.val r)
      (sym : Symbol find names c i d r.reach f.addend.val) (four : f.width.val = 4) (place : s.address = f.place.val)
      (suits : MachoRelocArm64.Suits r.form (BitVec.ofNat 32 (word data.val f.at.val 4)))
      (near : ∀ r' a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word data.val f.at.val 4) = .ok (r',a) → Near a) :
      Arm find names c s f pcrel data (.symbol i)
  | pointer {i : Nat} {d : Resolved} (kind : f.kind.val = 0 ∨ f.kind.val = 11)
      (sym : Symbol find names c i d .address f.addend.val) (whole : s.template = none)
      (sum : Sums (MachoRelocSigned.held f data) f.addend.val)
      (narrow : f.width.val = 4 → Fixed c d ∧
        ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word data.val f.at.val f.width.val) = .ok (r,a) → Near a)
      (signature : f.kind.val = 11 → ∀ v, d.home ≠ .constant v) : Arm find names c s f pcrel data (.symbol i)
  /-- A pointer to a place in a section. -/
  | inside {i : Nat} {base : Std.U64} (kind : f.kind.val = 0 ∨ f.kind.val = 11) (sec : Section find names c i base)
      (whole : s.template = none) (sum : Sums (MachoRelocSigned.held f data) f.addend.val)
      (narrow : f.width.val = 4 → c.slides = false ∧
        ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word data.val f.at.val f.width.val) = .ok (r,a) → Near a) :
      Arm find names c s f pcrel data (.section_ i)

variable {find : Names N E} {names : N} {sites : section.Sites T N E} {index : Std.Usize} {Kept : T → Prop} {via : Int → Int}

/-- Bald sends a branch to its target, to a thunk for it, or reports that no thunk serves it. -/
def Routes (sites : section.Sites T N E) (Kept : T → Prop) (via : Int → Int) (index : Std.Usize) (at_ : Std.U64) : Prop :=
  ∀ v (t : Std.U64), Kept v → (∃ w v', sites.route v index at_ t = ok (.Ok w,v') ∧ (w.val : Int) = via t.val ∧ Kept v') ∨
    ∃ e v', sites.route v index at_ t = ok (.Err e,v') ∧ Kept v'

theorem arm_goes (arm : c.arch ≠ .x64) (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true)
    (room : f.at.val + f.width.val ≤ data.val.length) (known : Arm find names c s f pcrel data target)
    (routes : f.kind.val = 2 → Routes sites Kept via index f.place) (now : Slice Std.U8) (v : T) (kept : Kept v)
    (fresh : Fresh c (fixup f pcrel target) now data) :
    ∃ y next v', arm64.apply find sites now f names index v = ok (y,next,v') ∧ Kept v' ∧
      (f.kind.val = 2 ∧ MachoRelocArm64.Lost sites v index f.place y ∨ Does now next y ((Wanted via c s (fixup f pcrel target)).out (bytes now.val))) := by
  have whole : word now.val f.at.val f.width.val = word data.val f.at.val f.width.val := fresh.word (Nat.le_refl _)
  have room : f.at.val + f.width.val ≤ now.val.length := by rw [fresh.1]; exact room
  have held (kind : f.kind.val = 0 ∨ f.kind.val = 11) : MachoRelocSigned.held f now = MachoRelocSigned.held f data := by
    obtain ⟨_,auth,_⟩ := MachoRelocSigned.legal_width arm kind legal
    unfold MachoRelocSigned.held
    split
    · rename_i k; rw [(auth k).2] at whole; rw [whole]
    · rw [whole]
  cases known with
  | code entry sym four place suits near =>
    rw [four] at whole room
    rw [← whole] at suits near
    exact MachoRelocArm64.instruction_symbol arm entry sym legal place room four suits near kept fun call t => routes call v t kept
  | pointer kind sym plain sum narrow signature =>
    rw [← whole] at narrow
    rw [← held kind] at sum
    obtain ⟨y,next,run,does⟩ := MachoRelocSigned.pointer_symbol (via := via) (sites := sites) (index := index) (v := v)
      arm kind sym legal plain room sum narrow signature
    exact ⟨y,next,v,run,kept,.inr does⟩
  | inside kind sec plain sum narrow =>
    rw [← whole] at narrow
    rw [← held kind] at sum
    obtain ⟨y,next,run,does⟩ := MachoRelocSigned.pointer_section (via := via) (sites := sites) (index := index) (v := v)
      arm kind sec legal plain room sum narrow
    exact ⟨y,next,v,run,kept,.inr does⟩

/-! ### x86-64 -/

/-- The same for x86-64. -/
inductive X64 (find : Names N E) (names : N) (c : Context) (s : Site) (f : Fixup) (pcrel : Bool) (data : Slice Std.U8) :
    MachoLink.Target → Prop
  | relative {i : Nat} {d : Resolved} {r : Rule} {past : Nat} (entry : MachoRelocX64.Entry f.kind.val r past)
      (sym : Symbol find names c i d r.reach (MachoRelocX64.held f data past)) (positive : ∀ v, d.home = .constant v → 0 ≤ v)
      (place : s.address = f.place.val) (four : f.width.val = 4) (code : MachoRelocX64.Code r f data) :
      X64 find names c s f pcrel data (.symbol i)
  /-- The distance to a place in a section. -/
  | within {i : Nat} {base : Std.U64} {r : Rule} {past : Nat} (entry : MachoRelocX64.Entry f.kind.val r past)
      (sec : Section find names c i base) (place : s.address = f.place.val) (source : s.source = f.input.val) (four : f.width.val = 4) :
      X64 find names c s f pcrel data (.section_ i)
  | pointer {i : Nat} {d : Resolved} (kind : f.kind.val = 0) (sym : Symbol find names c i d .address f.addend.val)
      (whole : s.template = none) (sum : Sums (MachoRelocX64.stored f data) f.addend.val)
      (narrow : f.width.val = 4 → Fixed c d ∧
        ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word data.val f.at.val f.width.val) = .ok (r,a) → Near a) :
      X64 find names c s f pcrel data (.symbol i)
  | inside {i : Nat} {base : Std.U64} (kind : f.kind.val = 0) (sec : Section find names c i base) (whole : s.template = none)
      (sum : Sums (MachoRelocX64.stored f data) f.addend.val)
      (narrow : f.width.val = 4 → c.slides = false ∧
        ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word data.val f.at.val f.width.val) = .ok (r,a) → Near a) :
      X64 find names c s f pcrel data (.section_ i)

theorem x64_goes (x64 : c.arch = .x64) (alone : f.addend.val = 0) (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true)
    (room : f.at.val + f.width.val ≤ data.val.length) (known : X64 find names c s f pcrel data target) (now : Slice Std.U8)
    (fresh : Fresh c (fixup f pcrel target) now data) :
    ∃ y next, x86_64.apply find now f names = ok (y,next) ∧
      Does now next y ((Wanted id c s (fixup f pcrel target)).out (bytes now.val)) := by
  have whole : word now.val f.at.val f.width.val = word data.val f.at.val f.width.val := fresh.word (Nat.le_refl _)
  have room : f.at.val + f.width.val ≤ now.val.length := by rw [fresh.1]; exact room
  change ∃ y next, _ ∧ Does now next y (applyVia id c s (fixup f pcrel target) (bytes now.val))
  rw [applyVia_id]
  cases known with
  | @relative i d r past entry sym positive place four code =>
    rw [four] at whole room
    have held : MachoRelocX64.held f now past = MachoRelocX64.held f data past := by unfold MachoRelocX64.held; rw [whole]
    rw [← held] at sym
    have loads (kind : f.kind.val = 3 ∨ f.kind.val = 9) : MachoRelocX64.Loads now f.at.val ↔ MachoRelocX64.Loads data f.at.val := by
      unfold MachoRelocX64.Loads
      refine and_congr_right fun two => ?_
      rw [fresh.byte (j := f.at.val - 2) ⟨?_,?_⟩]
      · rw [ite_eq_left ⟨x64,kind⟩]; change f.at.val ≤ _; omega
      · change _ < f.at.val + f.width.val; omega
    have kinds (load : r.load = true) : f.kind.val = 3 ∨ f.kind.val = 9 := by
      rcases entry with ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ <;>
        first | exact .inl k | exact .inr k | cases load
    refine MachoRelocX64.relative_symbol x64 entry alone sym positive legal place room four
      ⟨fun k => (loads (.inr k)).mpr (code.thread k),fun load h => ?_⟩
    obtain ⟨p,lea⟩ := code.load load ((loads (kinds load)).mp h)
    refine ⟨p,?_⟩
    have same := MachoLink.InPlace.lea_same (c := c) (f := fixup f pcrel (.symbol i)) (a := bytes data.val) (b := bytes now.val)
      (by simpa using fresh.1) x64 (kinds load) (by change 0 < f.width.val; omega) fresh.2
    exact same.trans lea
  | within entry sec place source four =>
    rw [four] at room
    exact MachoRelocX64.relative_section x64 entry alone sec legal place source room four
  | pointer kind sym plain sum narrow =>
    have held : MachoRelocX64.stored f now = MachoRelocX64.stored f data := by unfold MachoRelocX64.stored; rw [whole]
    rw [← whole] at narrow
    rw [← held] at sum
    exact MachoRelocX64.absolute_symbol x64 kind sym legal plain room sum narrow
  | inside kind sec plain sum narrow =>
    have held : MachoRelocX64.stored f now = MachoRelocX64.stored f data := by unfold MachoRelocX64.stored; rw [whole]
    rw [← whole] at narrow
    rw [← held] at sum
    exact MachoRelocX64.absolute_section x64 kind sec legal plain room sum narrow

#print axioms arm_goes
#print axioms x64_goes

end MachoRelocKinds
