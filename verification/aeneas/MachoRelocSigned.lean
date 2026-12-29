import MachoRelocArm64
import MachoRelocData

/-! arm64 and arm64e pointers against the reference's `apply`. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Reach Rule Form rule)
namespace MachoRelocSigned
open MachoRelocBytes MachoRelocNames MachoRelocPointer MachoRelocArm64 MachoRelocData
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {N E T : Type} {find : Names N E} {names : N}
  {sites : section.Sites T N E} {v : T} {index : Std.Usize}

/-- The addend is the signed lower half of the field. -/
theorem decoded (x : Std.U64) : ∃ a v, bald_macho_chain_encoding.decode_auth x = ok (a,v) ∧
    v.val = (BitVec.ofNat 32 x.val).toInt := by
  refine ⟨_,_,by straight [bald_macho_chain_encoding.decode_auth,core.num.U32.cast_signed],?_⟩
  have half : ((UScalar.cast .U32 (x &&& 4294967295#u64)).bv : BitVec 32) = BitVec.ofNat 32 x.val := by
    apply BitVec.eq_of_toNat_eq
    change ((x.bv &&& 4294967295#64).setWidth 32).toNat = (BitVec.ofNat 32 x.bv.toNat).toNat
    have : x.bv.toNat &&& (4294967295#64).toNat = x.bv.toNat % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod _ 32
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,this,BitVec.toNat_ofNat]; omega
  have same (y : Std.I32) : (core.convert.num.FromI64I32.from y).val = y.val := by simp
  rw [← half]
  exact same _

/-- What the field adds to the address: all of it, or the lower half of a signed one. -/
def held (f : Fixup) (out : Slice Std.U8) : Int :=
  if f.kind.val = 11 then (BitVec.ofNat 32 (word out.val f.at.val 8)).toInt
  else (BitVec.ofNat (8 * f.width.val) (word out.val f.at.val f.width.val)).toInt

theorem written (out : Slice Std.U8) (f : Fixup) (u : Std.U64) (width : f.width.val = 4 ∨ f.width.val = 8)
    (eight : f.kind.val = 11 → f.width.val = 8)
    (room : f.at.val + f.width.val ≤ out.val.length) (place : CoreLink.Result Int)
    (near : f.width.val = 4 → ∀ t, place = .ok t → -2 ^ 63 ≤ t ∧ t < 2 ^ 63)
    (value : ∀ s : Std.I64, s.val = held f out → ∃ x, pointer_value find s u f.addend names = ok x ∧ Holds x place) :
    ∃ x after, arm64.plain_or_signed find out f u names = ok (x,after) ∧
      Fills out after x f.at.val f.width.val (place >>= numbered f.width.val) := by
  by_cases k : f.kind.val = 11
  · have kind := kind_is (by decide) k
    have w := eight k
    rw [w] at room ⊢
    rw [held,ite_eq_left k] at value
    obtain ⟨a,back,run,old,same,put⟩ := inside E 8#usize (n := 8) rfl out f.at room
    obtain ⟨auth,s,split,vs⟩ := decoded (core.num.U64.from_le_bytes a)
    have test : (f.kind != 11#u8) = false := by rw [kind]; rfl
    obtain ⟨x,asked,is⟩ := value s (by rw [vs,Stub.word64,old])
    cases place with
    | error _ =>
      obtain ⟨e,rfl⟩ := is
      exact ⟨_,_,by follow [arm64.plain_or_signed,bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER,test,run,split,asked],_,rfl⟩
    | ok t =>
      obtain ⟨v,rfl,is⟩ := is
      refine ⟨_,_,by follow [arm64.plain_or_signed,bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER,test,run,split,asked],rfl,room,?_⟩
      have := put (core.num.U64.to_le_bytes v)
      rwa [LeFields.value64,mod64 v t is] at this
  · have test : (f.kind != 11#u8) = true := bne_iff_ne.mpr fun h => k (by rw [h]; rfl)
    rw [held,ite_eq_right k] at value
    obtain ⟨x,after,run,is⟩ := pointer_is out f u width room place near value
    exact ⟨x,after,by follow [arm64.plain_or_signed,bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER,test,run],is⟩

theorem legal_width {arch : MachoLink.Arch} (arm : arch ≠ .x64) {f : Fixup} {pcrel : Bool} {target : MachoLink.Target}
    (kind : f.kind.val = 0 ∨ f.kind.val = 11) (legal : MachoLink.Reloc.legal arch (fixup f pcrel target) = true) :
    (f.width.val = 4 ∨ f.width.val = 8) ∧ (f.kind.val = 11 → arch = .arm64e ∧ f.width.val = 8) ∧
      rule arch (fixup f pcrel target).kind = some ⟨.address,.number f.width.val,false⟩ := by
  unfold MachoLink.Reloc.legal at legal
  change (match MachoLink.Reloc.shape arch f.kind.val with
    | none => false
    | some s => pcrel == s.pcrel && s.widths.contains f.width.val && _) = true at legal
  have form : (fixup f pcrel target).kind = ⟨f.kind.val,f.width.val,pcrel,none⟩ := rfl
  rcases kind with k | k <;> rw [k] at legal <;> rw [form,k] <;> cases arch <;>
    simp_all [MachoLink.Reloc.shape,rule]

theorem held_total {c : Context} {f : Fixup} {pcrel : Bool} {target : MachoLink.Target} {out : Slice Std.U8}
    (auth : f.kind.val = 11 → c.arch = .arm64e ∧ f.width.val = 8) :
    MachoRelocAims.total c (fixup f pcrel target) ⟨.address,.number f.width.val,false⟩ (word out.val f.at.val f.width.val) =
      held f out + f.addend.val := by
  unfold MachoRelocAims.total held
  change (if c.arch = .arm64e ∧ f.kind.val = 11 then _ else _) + f.addend.val = _
  by_cases k : f.kind.val = 11
  · rw [ite_eq_left ⟨(auth k).1,k⟩,ite_eq_left k,(auth k).2]
  · rw [ite_eq_right (fun h => k h.2),ite_eq_right k]

/-- Bald reaches the function that writes pointers. -/
theorem reaches {out : Slice Std.U8} {f : Fixup} (kind : f.kind.val = 0 ∨ f.kind.val = 11) {u : Std.U64}
    (here : find.imported names = ok false) (run : find.address names = ok (.Ok u)) :
    arm64.apply find sites out f names index v = (do
      let (x,after) ← arm64.plain_or_signed find out f u names
      ok (x,after,v)) := by
  have aimed : arm64.aim find f.kind f.addend names = ok (.Ok (.Place u false)) := by
    rcases kind with k | k <;> rw [kind_is (by decide) k] <;> follow [arm64.aim,here,place,run]
  have yes : ∀ g : Bool → Result (core.result.Result Unit (Failure E) × Slice Std.U8 × T),
      (do let b ← (match f.kind with
            | 0#uscalar => ok true
            | 11#uscalar => ok true
            | _ => ok false : Result Bool)
          g b) = g true := by
    intro g
    rcases kind with k | k <;> rw [kind_is (by decide) k] <;> simp only [bind_ok]
  simp only [arm64.apply,aimed,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact (yes _).trans (by simp only [ite_true])

/-- A pointer to a symbol. Bald refuses other pointers of four bytes
beforehand, and a signature on a constant. -/
theorem pointer_symbol {via : Int → Int} {c : Context} {s : Site} {i : Nat} {d : Resolved} {f : Fixup} {pcrel : Bool} {out : Slice Std.U8}
    (arm : c.arch ≠ .x64) (kind : f.kind.val = 0 ∨ f.kind.val = 11)
    (sym : Symbol find names c i d .address f.addend.val)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.symbol i)) = true) (whole : s.template = none)
    (room : f.at.val + f.width.val ≤ out.val.length) (sum : Sums (held f out) f.addend.val)
    (narrow : f.width.val = 4 → Fixed c d ∧
      ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val f.width.val) = .ok (r,a) → Near a)
    (signature : f.kind.val = 11 → ∀ v, d.home ≠ .constant v) :
    ∃ x after, arm64.apply find sites out f names index v = ok (x,after,v) ∧
      Does out after x (applyVia via c s (fixup f pcrel (.symbol i)) (bytes out.val)) := by
  obtain ⟨width,auth,table⟩ := legal_width arm kind legal
  refine symbol_core (run := fun x after => arm64.apply find sites out f names index v = ok (x,after,v)) ⟨legal,table,width,auth,room,held_total auth,whole⟩ sym sum narrow signature ?_ ?_
  · intro home
    have imported := sym.imported
    have aim_ : arm64.aim find f.kind f.addend names = ok (.Ok .Bound) := by
      rcases kind with k | k <;> rw [kind_is (by decide) k] <;> follow [arm64.aim,imported,home]
    follow [arm64.apply,aim_,bound_width width]
  · intro u place home run near value
    have imported := sym.imported
    simp only [home,decide_false] at imported
    obtain ⟨x,after,did,fills⟩ := written out f u width (fun k => (auth k).2) room place near value
    exact ⟨x,after,(reaches kind imported run).trans (by simp only [did,bind_ok,uncurry]),fills⟩

/-- The same for a place in a section, whose address in the object file the
field holds. -/
theorem pointer_section {via : Int → Int} {c : Context} {s : Site} {i : Nat} {base : Std.U64} {f : Fixup} {pcrel : Bool}
    {out : Slice Std.U8} (arm : c.arch ≠ .x64) (kind : f.kind.val = 0 ∨ f.kind.val = 11) (sec : Section find names c i base)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.section_ i)) = true) (whole : s.template = none)
    (room : f.at.val + f.width.val ≤ out.val.length) (sum : Sums (held f out) f.addend.val)
    (narrow : f.width.val = 4 → c.slides = false ∧
      ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word out.val f.at.val f.width.val) = .ok (r,a) → Near a) :
    ∃ x after, arm64.apply find sites out f names index v = ok (x,after,v) ∧
      Does out after x (applyVia via c s (fixup f pcrel (.section_ i)) (bytes out.val)) := by
  obtain ⟨width,auth,table⟩ := legal_width arm kind legal
  refine section_core (run := fun x after => arm64.apply find sites out f names index v = ok (x,after,v)) ⟨legal,table,width,auth,room,held_total auth,whole⟩ sec sum narrow ?_ ?_
  · intro e run
    have aim_ : arm64.aim find f.kind f.addend names = ok (.Err (.Name e)) := by
      rcases kind with k | k <;> rw [kind_is (by decide) k] <;> follow [arm64.aim,sec.imported,place,run]
    exact ⟨_,_,by follow [arm64.apply,aim_]⟩
  · intro u place run near value
    obtain ⟨x,after,did,fills⟩ := written out f u width (fun k => (auth k).2) room place near value
    exact ⟨x,after,(reaches kind sec.imported run).trans (by simp only [did,bind_ok,uncurry]),fills⟩

#print axioms written
#print axioms pointer_symbol
#print axioms pointer_section

end MachoRelocSigned
