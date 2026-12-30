import MachoRelocX64
import MachoRelocArm64
import MachoRelocDifference
import MachoLinkInPlace

/-! Whatever a relocation does, it only touches its own bytes, also if it is refused in the end. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field
namespace MachoRelocNear
open MachoRelocBytes MachoRelocNames

/-- What holds of a computation's result if it has one. -/
def Every {α : Type} (P : α → Prop) (m : Result α) : Prop := ∀ a, m = ok a → P a

theorem Every.ok {α : Type} {P : α → Prop} {a : α} (h : P a) : Every P (ok a) := fun b e => by
  have : a = b := by simpa using e
  exact this ▸ h

theorem Every.bind {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β} (h : ∀ a, m = Result.ok a → Every P (f a)) :
    Every P (Std.bind m f) := by
  intro b e
  cases m with
  | ret a => exact h a rfl b (by simpa using e)
  | vis e' k => simp at e
  | div => simp at e

theorem Every.pair {α γ β : Type} {P : β → Prop} {m : Result (α × γ)} {f : α × γ → Result β}
    (h : ∀ a c, m = Result.ok (a,c) → Every P (f (a,c))) : Every P (Std.bind m f) := .bind fun ⟨a,c⟩ e => h a c e

/-- Only bytes in `T` differ. -/
structure Near (T : Nat → Prop) (out after : Slice Std.U8) : Prop where
  size : after.val.length = out.val.length
  others : ∀ j, ¬T j → after.val[j]? = out.val[j]?

theorem Near.refl {T : Nat → Prop} (out : Slice Std.U8) : Near T out out := ⟨rfl,fun _ _ => rfl⟩

theorem Near.trans {T : Nat → Prop} {a b c : Slice Std.U8} (h : Near T a b) (k : Near T b c) : Near T a c :=
  ⟨k.size.trans h.size,fun j no => (k.others j no).trans (h.others j no)⟩

theorem Near.wider {T U : Nat → Prop} {a b : Slice Std.U8} (h : Near T a b) (sub : ∀ j, T j → U j) : Near U a b :=
  ⟨h.size,fun j no => h.others j fun t => no (sub j t)⟩

variable {E N S : Type}

/-- The bytes from `p` up to `p+n`. -/
def Span (p n : Nat) (j : Nat) : Prop := p ≤ j ∧ j < p+n

theorem bytes_get (l : List Std.U8) (j : Nat) : (LinkBytes.bytes l).data[j]? = l[j]?.map LinkBytes.raw := by simp [LinkBytes.bytes]

theorem raw_injective : Function.Injective LinkBytes.raw := by
  intro a b h
  have : a.bv = b.bv := congrArg UInt8.toBitVec h
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat this)

/-- A field that is left alone. -/
theorem refused {n : Std.Usize} {out : Slice Std.U8} {p : Std.Usize} {a : Std.Array Std.U8 n} {back}
    (room : p.val + n.val ≤ out.val.length) (run : field E n out p = ok (.Ok a,back)) (e) : back (.Err e) = back (.Ok a) := by
  have small : n.val ≤ (out.drop p).val.length := by simp; omega
  have start : p ≤ out.length := by simp only [Slice.length]; omega
  simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
    core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte] at run
  obtain ⟨h,rfl⟩ : _ ∧ _ = back := by simpa using run
  cases h
  rfl

theorem field_near {n : Std.Usize} {out : Slice Std.U8} {p : Std.Usize} {r} {back} (run : field E n out p = ok (r,back)) (x) :
    Near (Span p.val n.val) out (back x) := by
  have stored {b : Slice Std.U8} {v : Nat} (h : Stored out b p.val n.val v) : Near (Span p.val n.val) out b := by
    obtain ⟨size,room,_,rest⟩ := CoreLink.Patch.put_exact h
    have wide : (CoreLink.putFixed n.val v).size = n.val := by rw [← MachoLink.InPlace.le_fixed]; exact MachoLink.InPlace.le_size _ _
    rw [wide] at rest
    refine ⟨by simpa using size,fun j no => ?_⟩
    have := rest j (by unfold Span at no; omega)
    rw [bytes_get,bytes_get] at this
    exact Option.map_injective raw_injective this
  by_cases room : p.val + n.val ≤ out.val.length
  · obtain ⟨a,back',run',_,same,put⟩ := inside E n rfl out p room
    rw [run'] at run
    obtain ⟨rfl,rfl⟩ : .Ok a = r ∧ back' = back := by simpa using run
    cases x with
    | Ok b => exact stored (put b)
    | Err e => rw [refused room run' e,same]; exact .refl _
  · obtain ⟨back',run',same⟩ := outside E n rfl out p room
    rw [run'] at run
    obtain ⟨_,rfl⟩ : _ ∧ back' = back := by simpa using run
    rw [same]; exact .refl _

/-- Goes through every branch of a translated function. `leaf` is for a slice that it returns. -/
macro "every" leaf:tactic : tactic => `(tactic|
  repeat' first
    | exact Every.ok (Near.refl _)
    | (refine Every.ok ?_; $leaf)
    | (refine Every.pair fun _ _ _ => ?_; try dsimp only [Std.uncurry])
    | refine Every.bind fun _ _ => ?_
    | split)

theorem arm_store (out : Slice Std.U8) (f : Fixup) (t : Std.U64) (d : Bool) :
    Every (fun x => Near (Span f.at.val 4) out x.2) (arm64.store E out f t d) := by
  unfold arm64.store
  every exact field_near (n := 4#usize) (by assumption) _

theorem difference_near {L : Type} {find : Names N E} {asks : section.Link L N E} {link : L} {one two : bald_macho_types.RelocationInfo}
    (out : Slice Std.U8) {p w : Std.Usize} (at_ : lift (IScalar.hcast .Usize one.r_address) = ok p)
    (wide : bald_macho_types.RelocationInfo.field_width one = ok w) (ends : difference.Ends) (a : Std.I64) (names : N) :
    Every (fun x => Near (Span p.val w.val) out x.2) (difference.store find asks out link one two ends a names) := by
  unfold difference.store
  simp only [at_,wide,bind_ok]
  split
  · rename_i h; subst h
    every exact field_near (n := 8#usize) (by assumption) _
  · split
    · exact Every.ok (Near.refl _)
    · have : w = 4#usize := by simpa [UScalar.eq_equiv] using (by assumption : ¬(w != 4#usize) = true)
      subst this
      every exact field_near (n := 4#usize) (by assumption) _

theorem pointer_near {find : Names N E} (out : Slice Std.U8) (f : Fixup) (u : Std.U64) (names : N) :
    Every (fun x => Near (Span f.at.val f.width.val) out x.2) (pointer find out f u names) := by
  unfold pointer
  split
  · rename_i h; rw [h]
    every exact field_near (n := 8#usize) (by assumption) _
  · split
    · exact Every.ok (Near.refl _)
    · have : f.width = 4#usize := by simpa [UScalar.eq_equiv] using (by assumption : ¬(f.width != 4#usize) = true)
      rw [this]
      every exact field_near (n := 4#usize) (by assumption) _

theorem signed_near {find : Names N E} (out : Slice Std.U8) (f : Fixup) (u : Std.U64) (names : N) (eight : f.kind.val = 11 → f.width.val = 8) :
    Every (fun x => Near (Span f.at.val f.width.val) out x.2) (arm64.plain_or_signed find out f u names) := by
  unfold arm64.plain_or_signed
  split
  · exact pointer_near out f u names
  · rename_i h
    have : f.kind.val = 11 := by
      rw [bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER] at h
      simpa [UScalar.eq_equiv] using h
    rw [eight this]
    every exact field_near (n := 8#usize) (by assumption) _

/-- The bytes of a relocation as the claim has them. -/
def Own (x64 : Bool) (f : Fixup) (j : Nat) : Prop :=
  f.at.val ≤ j+(if x64 = true ∧ (f.kind.val = 3 ∨ f.kind.val = 9) then 3 else 0) ∧ j < f.at.val+f.width.val

theorem arm_near {find : Names N E} {sites : section.Sites S N E} (out : Slice Std.U8) (f : Fixup) (names : N) (index : Std.Usize) (v : S)
    (eight : f.kind.val = 11 → f.width.val = 8) (four : 4 ≤ f.width.val) :
    Every (fun x => Near (Own false f) out x.2.1) (arm64.apply find sites out f names index v) := by
  have span {o} (h : Near (Span f.at.val f.width.val) out o) : Near (Own false f) out o := h.wider fun j t => ⟨by have := t.1; omega,t.2⟩
  have word {t d x o} (h : arm64.store E out f t d = ok (x,o)) : Near (Own false f) out o :=
    span ((arm_store out f t d _ h).wider fun j t => ⟨t.1,by have := t.2; omega⟩)
  unfold arm64.apply
  every first | exact word (by assumption) | exact span (signed_near out f _ _ eight _ (by assumption))

private theorem opcode_near {out : Slice Std.U8} {q : Std.Usize} {o back}
    (run : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) out q = ok (o,back)) (x : Option Std.U8) :
    Near (· = q.val) out (back x) := by
  have : back = fun x => out.set_opt q x := by
    simp only [core.slice.Slice.get_mut,core.slice.index.Usize.get_mut] at run
    obtain ⟨_,rfl⟩ : _ ∧ _ = back := by simpa using run
    rfl
  subst this
  have set (l : List Std.U8) : ∀ i, (l.set_opt i x).length = l.length ∧ ∀ j, ¬j = i → (l.set_opt i x)[j]? = l[j]? := by
    induction l with
    | nil => intro i; exact ⟨rfl,fun _ _ => rfl⟩
    | cons a l ih =>
      intro i
      rw [List.set_opt]
      split
      · rename_i h; subst h
        refine ⟨rfl,fun j no => ?_⟩
        cases j with
        | zero => exact absurd rfl no
        | succ j => rfl
      · refine ⟨by simp [(ih _).1],fun j no => ?_⟩
        cases j with
        | zero => rfl
        | succ j => simpa using (ih (i-1)).2 j (by omega)
  have all := set out.val q.val
  exact ⟨by simp [Slice.set_opt],fun j no => by simpa [Slice.set_opt] using all.2 j no⟩

theorem relax_near (out : Slice Std.U8) (f : Fixup) (aim : Aim) (load : ∀ a, aim = .Place a true → f.kind.val = 3 ∨ f.kind.val = 9)
    (four : 4 ≤ f.width.val) :
    Every (fun x => Near (Own true f) out x.2) (x86_64.relax E out f aim) := by
  have at_ {q : Std.Usize} (sub : lift (Usize.checked_sub f.at 2#usize) = ok (some q)) (kind : f.kind.val = 3 ∨ f.kind.val = 9) :
      ∀ j, j = q.val → Own true f j := by
    have spec := Usize.checked_sub_bv_spec f.at 2#usize
    rw [show Usize.checked_sub f.at 2#usize = some q by simpa [lift] using sub] at spec
    have : q.val = f.at.val - 2 := spec.2.1
    have : 2 ≤ f.at.val := spec.1
    rintro j rfl
    exact ⟨by rw [ite_eq_left ⟨rfl,kind⟩]; omega,by omega⟩
  have thread (h : ¬(f.kind != bald_macho_types.X86_64_RELOC_TLV) = true) : f.kind.val = 3 ∨ f.kind.val = 9 :=
    .inr (by rw [bald_macho_types.X86_64_RELOC_TLV] at h; simpa [UScalar.eq_equiv] using h)
  unfold x86_64.relax
  cases aim with
  | Place a d =>
    cases d with
    | true =>
      simp only [bind_ok,ite_true]
      every exact (opcode_near (by assumption) _).wider (at_ (by assumption) (load a rfl))
    | false =>
      simp only [bind_ok,Bool.false_eq_true,ite_false]
      every exact (opcode_near (by assumption) _).wider (at_ (by assumption) (thread (by assumption)))
  | _ =>
    simp only [bind_ok,Bool.false_eq_true,ite_false]
    every exact (opcode_near (by assumption) _).wider (at_ (by assumption) (thread (by assumption)))

theorem store_near {find : Names N E} (out : Slice Std.U8) (f : Fixup) (aim : Aim) (names : N)
    (load : ∀ a, aim = .Place a true → f.kind.val = 3 ∨ f.kind.val = 9) (four : 4 ≤ f.width.val) :
    Every (fun x => Near (Own true f) out x.2) (x86_64.store find out f aim names) := by
  have field {o r} {back : core.result.Result (Std.Array Std.U8 4#usize) (Failure E) → Slice Std.U8} (mid : Near (Own true f) out o) (run : field E 4#usize o f.at = ok (r,back)) (x) : Near (Own true f) out (back x) :=
    mid.trans ((field_near run x).wider fun j t => ⟨by have := t.1; omega,by have := t.2; change j < f.at.val+4 at this; omega⟩)
  have relaxed {x o} (h : x86_64.relax E out f aim = ok (x,o)) : Near (Own true f) out o := relax_near out f aim load four _ h
  unfold x86_64.store
  every first
    | exact relaxed (by assumption)
    | exact field (relaxed (by assumption)) (by assumption) _

/-- Only a load can become a computation of the address. -/
theorem aim_loads {find : Names N E} (out : Slice Std.U8) (f : Fixup) (names : N) :
    Every (fun x => ∀ a, x = .Ok (.Place a true) → f.kind.val = 3 ∨ f.kind.val = 9) (x86_64.aim find out f names) := by
  have never : Every (fun x => ∀ a, x = .Ok (.Place a true) → f.kind.val = 3 ∨ f.kind.val = 9) (place find names false) := by
    unfold place
    every (intro a h; cases h)
  have fine {m : Result (core.result.Result Aim (Failure E))} (k : f.kind.val = 3 ∨ f.kind.val = 9) :
      Every (fun x => ∀ a, x = .Ok (.Place a true) → f.kind.val = 3 ∨ f.kind.val = 9) m := fun _ _ _ _ => k
  unfold x86_64.aim
  refine Every.bind fun _ _ => ?_
  split
  case h_4 h => exact fine (.inl (by rw [h]; rfl))
  case h_5 h => exact fine (.inr (by rw [h]; rfl))
  case h_3 h =>
    have got : f.kind = bald_macho_types.X86_64_RELOC_GOT := by rw [h,bald_macho_types.X86_64_RELOC_GOT]; rfl
    simp only [got,ite_true]
    every (intro a h; cases h)
  all_goals
    repeat' first
      | exact never
      | (refine Every.ok ?_; intro a h; cases h)
      | refine Every.bind fun _ _ => ?_
      | split

theorem x64_near {find : Names N E} (out : Slice Std.U8) (f : Fixup) (names : N) (four : 4 ≤ f.width.val) :
    Every (fun x => Near (Own true f) out x.2) (x86_64.apply find out f names) := by
  unfold x86_64.apply
  refine Every.bind fun r aimed => ?_
  have load := aim_loads out f names r aimed
  cases r with
  | Err e =>
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact Every.bind fun _ _ => .ok (.refl _)
  | Ok aim =>
    have store := store_near (find := find) out f aim names (fun a h => load a (by rw [h])) four
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases aim with
    | Bound => exact Every.bind fun _ _ => .ok (.refl _)
    | Cell _ => exact store
    | Place u d =>
      dsimp only
      split
      · exact fun x h => (pointer_near out f u names x h).wider fun j t => ⟨by have := t.1; omega,t.2⟩
      · exact store

#print axioms arm_near
#print axioms x64_near
#print axioms difference_near

end MachoRelocNear
