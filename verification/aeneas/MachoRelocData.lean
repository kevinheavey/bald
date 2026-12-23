import MachoRelocPointer
import MachoRelocAims

/-! A pointer in data, on any architecture: what remains to prove once Bald's
choice and its field are known. -/
open Aeneas Aeneas.Std Result bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Rule Form rule)
namespace MachoRelocData
open MachoRelocBytes MachoRelocNames MachoRelocPointer

variable {N E : Type} {find : Names N E} {names : N}

/-- A pointer that the reader of objects accepts, in its section. `held` is what
the field adds. -/
structure Pointer (c : Context) (s : Site) (f : Fixup) (pcrel : Bool) (target : MachoLink.Target) (out : Slice Std.U8) (held : Int) : Prop where
  legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true
  table : rule c.arch (fixup f pcrel target).kind = some ⟨.address,.number f.width.val,false⟩
  width : f.width.val = 4 ∨ f.width.val = 8
  auth : f.kind.val = 11 → c.arch = .arm64e ∧ f.width.val = 8
  room : f.at.val + f.width.val ≤ out.val.length
  total : MachoRelocAims.total c (fixup f pcrel target) ⟨.address,.number f.width.val,false⟩ (word out.val f.at.val f.width.val) =
    held + f.addend.val
  /-- Bald turns addresses in thread-local descriptors into offsets afterwards. -/
  whole : s.template = none

/-- The symbol's address is known when linking. -/
def Fixed (c : Context) (d : Resolved) : Prop := c.slides = false ∧ d.home ≠ .outside ∧ d.coalesced = false

variable {via : Int → Int} {c : Context} {s : Site} {i : Nat} {d : Resolved} {f : Fixup} {pcrel : Bool} {out : Slice Std.U8} {held : Int}
  {run : Result (core.result.Result Unit (Failure E) × Slice Std.U8)}

private theorem flag {arch : MachoLink.Arch} (auth : f.kind.val = 11 → arch = .arm64e ∧ f.width.val = 8) :
    (arch == .arm64e && f.kind.val == 11) = decide (f.kind.val = 11) := by
  by_cases k : f.kind.val = 11
  · rw [(auth k).1,k]; rfl
  · simp [k]

theorem symbol_core (p : Pointer c s f pcrel (.symbol i) out held) (sym : Symbol find names c i d .address f.addend.val)
    (sum : Sums held f.addend.val)
    (narrow : f.width.val = 4 → Fixed c d ∧
      ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val f.width.val) = .ok (r,a) → Near a)
    (signature : f.kind.val = 11 → ∀ v, d.home ≠ .constant v)
    (bound : d.home = .outside → run = ok (.Ok (),out))
    (written : ∀ u place, d.home ≠ .outside → find.address names = ok (.Ok u) →
      (f.width.val = 4 → ∀ t, place = .ok t → -2 ^ 63 ≤ t ∧ t < 2 ^ 63) →
      (∀ a : Std.I64, a.val = held → ∃ x, pointer_value find a u f.addend names = ok x ∧ Holds x place) →
      ∃ x after, run = ok (x,after) ∧ Fills out after x f.at.val f.width.val (place >>= numbered f.width.val)) :
    ∃ x after, run = ok (x,after) ∧ Does out after x (applyVia via c s (fixup f pcrel (.symbol i)) (bytes out.val)) := by
  obtain ⟨legal,table,width,auth,room,total,whole⟩ := p
  have ordinary := sym.ordinary nofun
  have aimed := MachoRelocAims.pointed (s := s) (stored := word out.val f.at.val f.width.val) table rfl rfl sym.known ordinary rfl rfl
  rw [total] at aimed
  have expected : applyVia via c s (fixup f pcrel (.symbol i)) (bytes out.val) =
      MachoLink.Reloc.emit c s (fixup f pcrel (.symbol i)) (bytes out.val) (word out.val f.at.val f.width.val) (.number f.width.val)
        (match d.home with
          | .outside => .bound i (held + f.addend.val)
          | .constant v => .constant (v + (held + f.addend.val))
          | .image a => if d.coalesced then .bound i (held + f.addend.val)
              else .address (c.offset i a (held + f.addend.val)) false) := by
    unfold applyVia
    rw [legal]
    change (CoreLink.field (bytes out.val) f.at.val f.width.val >>= _) = _
    rw [read room]
    change (MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val f.width.val) >>= _) = _
    rw [aimed]
    change (CoreLink.require (f.width.val == f.width.val) _ >>= _) = _
    rw [beq_self_eq_true]; rfl
  rw [expected]
  have at_ := sym.address
  have value (u : Std.U64) (found : find.address names = ok (.Ok u)) (a : Std.I64) (va : a.val = held) :
      ∃ x, pointer_value find a u f.addend names = ok x ∧ Holds x (c.place (.symbol i) (held + f.addend.val)) := by
    have := value_symbol sym ordinary found a f.addend (by rw [va]; exact sum)
    rwa [va] at this
  cases home : d.home with
  | outside =>
    have eight : f.width.val = 8 := width.resolve_left fun w => (narrow w).1.2.1 home
    refine ⟨.Ok (),out,bound home,?_⟩
    rw [eight] at room ⊢
    exact bound_does i _ _ room
  | constant v =>
    rw [home] at at_
    obtain ⟨u,found,is⟩ := at_
    have k : ¬f.kind.val = 11 := fun k => signature k v home
    have placed : c.place (.symbol i) (held + f.addend.val) = .ok (v + (held + f.addend.val)) := by
      simp only [Context.place,sym.known,ordinary,home]; rfl
    obtain ⟨x,after,did,fills⟩ := written u (c.place (.symbol i) (held + f.addend.val)) (by rw [home]; nofun) found (fun w t h => by
        rw [placed] at h; cases h
        exact (narrow w).2 _ _ (by rw [aimed,home])) (value u found)
    rw [placed] at fills
    refine ⟨x,after,did,?_⟩
    unfold MachoLink.Reloc.emit
    change Does out after x (do CoreLink.require (!(c.arch == .arm64e && f.kind.val == 11)) _; _)
    rw [flag auth,decide_eq_false k]
    exact stored_does _ fills
  | image a =>
    rw [home] at at_
    obtain ⟨u,found,is,_⟩ := at_
    have placed : c.place (.symbol i) (held + f.addend.val) = .ok (c.offset i a (held + f.addend.val)) := by
      simp only [Context.place,sym.known,ordinary,home]; rfl
    obtain ⟨x,after,did,fills⟩ := written u (c.place (.symbol i) (held + f.addend.val)) (by rw [home]; nofun) found (fun w t h => by
        rw [placed] at h; cases h
        have := (narrow w).2 _ _ (by rw [aimed,home,(narrow w).1.2.2])
        exact ⟨by have := this.1; omega,this.2⟩) (value u found)
    rw [placed] at fills
    refine ⟨x,after,did,?_⟩
    cases coalesced : d.coalesced with
    | true =>
      have eight : f.width.val = 8 := width.resolve_left fun w => by
        have := (narrow w).1.2.2; rw [coalesced] at this; cases this
      have := pointer_does (pointee := .bound i (held + f.addend.val)) (auth := if c.arch == .arm64e && f.kind.val == 11 then
        some (MachoLink.Reloc.authOf (word out.val f.at.val f.width.val)) else none) _ eight nofun fills
      rw [eight] at this ⊢
      exact this
    | false =>
      exact address_does (flag auth) whole _ (fun w => (narrow w).1.1) width (fun k => (auth (of_decide_eq_true k)).2) fills

theorem section_core {base : Std.U64} (p : Pointer c s f pcrel (.section_ i) out held) (sec : Section find names c i base)
    (sum : Sums held f.addend.val)
    (narrow : f.width.val = 4 → c.slides = false ∧
      ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word out.val f.at.val f.width.val) = .ok (r,a) → Near a)
    (missing : ∀ e, find.address names = ok (.Err e) → ∃ e after, run = ok (.Err e,after))
    (written : ∀ u place, find.address names = ok (.Ok u) →
      (f.width.val = 4 → ∀ t, place = .ok t → -2 ^ 63 ≤ t ∧ t < 2 ^ 63) →
      (∀ a : Std.I64, a.val = held → ∃ x, pointer_value find a u f.addend names = ok x ∧ Holds x place) →
      ∃ x after, run = ok (x,after) ∧ Fills out after x f.at.val f.width.val (place >>= numbered f.width.val)) :
    ∃ x after, run = ok (x,after) ∧ Does out after x (applyVia via c s (fixup f pcrel (.section_ i)) (bytes out.val)) := by
  obtain ⟨legal,table,width,auth,room,total,whole⟩ := p
  have aimed := MachoRelocAims.sectioned (s := s) (stored := word out.val f.at.val f.width.val) table rfl rfl (.inl rfl)
  rw [total] at aimed
  have expected : applyVia via c s (fixup f pcrel (.section_ i)) (bytes out.val) =
      (c.place (.section_ i) (held + f.addend.val) >>= fun t => MachoLink.Reloc.emit c s (fixup f pcrel (.section_ i)) (bytes out.val)
        (word out.val f.at.val f.width.val) (.number f.width.val) (.address t false)) := by
    unfold applyVia
    rw [legal]
    change (CoreLink.field (bytes out.val) f.at.val f.width.val >>= _) = _
    rw [read room]
    change (MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word out.val f.at.val f.width.val) >>= _) = _
    rw [aimed]
    cases c.place (.section_ i) (held + f.addend.val) with
    | error _ => rfl
    | ok t =>
      change (CoreLink.require (f.width.val == f.width.val) _ >>= _) = _
      rw [beq_self_eq_true]; rfl
  rw [expected]
  rcases sec.place with ⟨u,found,_⟩ | ⟨⟨e,found⟩,none_⟩
  · obtain ⟨x,after,did,fills⟩ := written u (c.place (.section_ i) (held + f.addend.val)) found
      (fun w t h => by
        have := (narrow w).2 _ _ (by rw [aimed,h]; rfl)
        exact ⟨by have := this.1; omega,this.2⟩)
      (fun a va => by have := value_section sec found a f.addend (by rw [va]; exact sum); rwa [va] at this)
    refine ⟨x,after,did,?_⟩
    cases placed : c.place (.section_ i) (held + f.addend.val) with
    | error _ => rw [placed] at fills; exact fills
    | ok t =>
      rw [placed] at fills
      exact address_does (flag auth) whole _ (fun w => (narrow w).1) width (fun k => (auth (of_decide_eq_true k)).2) fills
  · obtain ⟨e,after,did⟩ := missing e found
    refine ⟨_,_,did,?_⟩
    simp only [Context.place,none_]
    exact (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)

end MachoRelocData
