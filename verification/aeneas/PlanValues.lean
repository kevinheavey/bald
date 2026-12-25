import FieldRestore
import PcRebase
import PlanFits

/-! **The values of moved relocations.** `section_fits` takes as given that the check of the plan computes, for each field that moves, the value that the new link
has there (`Values`). Here this follows from what a relocation does: it writes the address of its target, or the distance from the field to it (`Writes`). If
an edit leaves the targets where they were (`Moves`), an address stays as it is, and a distance changes by how far the field moved, which is what `PcRebase`
proves of `project_pc`. -/
open Aeneas Aeneas.Std Result
open PatchedLink (Piece)
open bald_input_patch_relocs (number unsigned_inj)
namespace PlanValues

open PlanFits
abbrev Kind := bald_input_cache_patch_plan.bald_input_patch_relocs.PatchReloc

/-- The bytes that a field has. -/
def wide : Kind → Nat
  | .Abs .B2 | .Pc .B2 | .Fixed .B2 => 2
  | .Abs .B4 | .Pc .B4 | .Fixed .B4 | .Branch26 _ => 4
  | .Abs .B8 | .Pc .B8 | .Fixed .B8 => 8
  | .Fixed .B1 => 1

/-- Is the field a distance from its own place? -/
def relative : Kind → Bool
  | .Pc _ => true
  | _ => false

/-- **What a relocation writes** at offset `at_` of a piece: the number `target`, or its distance from the field, as far as it fits into the field. -/
def Writes (big : Bool) (q : Piece Std.U8) (kind : Kind) (at_ : Nat) (target : Int) : Prop :=
  ∃ bytes : List Std.U8, bytes.length = wide kind ∧ (∀ i, i < wide kind → q.field (at_ + i) = bytes[i]?) ∧
    number (wide kind) big bytes = Int.bmod (if relative kind then target - (q.start + at_) else target) (2 ^ (8 * wide kind))

/-- One relocation in both links. An instruction stays where it is, with the same bytes. Any other field may move, and its target stays. -/
def Moves (big : Bool) (p q : Piece Std.U8) (t : P.Move) : Prop :=
  match t.reloc with
  | .Fixed _ | .Branch26 _ => ∀ i, i < wide t.reloc → (p.field (t.old_offset.val + i)).isSome ∧ q.field (t.old_offset.val + i) = p.field (t.old_offset.val + i)
  | _ => ∃ target, Writes big p t.reloc t.old_offset.val target ∧ Writes big q t.reloc t.new_offset.val target

private theorem width {t : Kind} {n} (h : bald_output_patch_validate.bald_input_patch_relocs.PatchReloc.width (PlanFits.V.ofReloc t) = ok n) : n.val = wide t := by
  rcases t with c | c | c | c <;> cases c <;> (cases ok_injective h; rfl)

/-! To the types of `PcRebase`. -/
def ofScalar : bald_input_cache_patch_plan.bald_input_patch_relocs.width.ScalarWidth → bald_input_patch_relocs.width.ScalarWidth
  | .B2 => .B2 | .B4 => .B4 | .B8 => .B8
def ofFixed : bald_input_cache_patch_plan.bald_input_patch_relocs.width.FixedWidth → bald_input_patch_relocs.width.FixedWidth
  | .B1 => .B1 | .B2 => .B2 | .B4 => .B4 | .B8 => .B8
def ofKind : Kind → bald_input_patch_relocs.PatchReloc
  | .Abs w => .Abs (ofScalar w) | .Pc w => .Pc (ofScalar w) | .Fixed w => .Fixed (ofFixed w) | .Branch26 b => .Branch26 b
def ofMove (t : P.Move) : bald_input_patch_relocs.RelocTransplant := ⟨t.old_offset,t.new_offset,ofKind t.reloc⟩

/-- Both translations of `project_pc` are the same. -/
private theorem projected (t : P.Move) (s : Slice Std.U8) (big : Bool) :
    bald_output_patch_validate.bald_input_patch_relocs.width.RelocTransplant.project_pc (V.ofMove t) s big =
      bald_input_patch_relocs.width.RelocTransplant.project_pc (ofMove t) s big := by
  obtain ⟨o,n,kind⟩ := t
  rcases kind with w | w | w | b
  · cases w <;> rfl
  · cases w <;> rfl
  · cases w <;> rfl
  · rfl

/-- Fields with the same number have the same bytes. -/
private theorem same_bytes {n : Nat} {big : Bool} {x y : List Std.U8} (lx : n ≤ x.length) (ly : n ≤ y.length) (h : number n big x = number n big y) :
    x.take n = y.take n := by
  have bound (l : List Std.U8) (len : l.length = n) : (Stub.unsigned l : Int) < 2 ^ (8 * n) := by
    have := bald_input_patch_relocs.unsigned_lt l; rw [len] at this; exact_mod_cast this
  have inj (a b : List Std.U8) (la : a.length = n) (lb : b.length = n)
      (e : Int.bmod (Stub.unsigned a) (2 ^ (8 * n)) = Int.bmod (Stub.unsigned b) (2 ^ (8 * n))) : a = b := by
    have e : Int.bmod (Stub.unsigned a) (2 ^ (8 * n)) % ((2 ^ (8 * n) : Nat) : Int) = Int.bmod (Stub.unsigned b) (2 ^ (8 * n)) % ((2 ^ (8 * n) : Nat) : Int) := by rw [e]
    rw [Int.bmod_emod,Int.bmod_emod] at e
    push_cast at e
    rw [Int.emod_eq_of_lt (by omega) (bound a la),Int.emod_eq_of_lt (by omega) (bound b lb)] at e
    exact unsigned_inj _ _ (la.trans lb.symm) (by exact_mod_cast e)
  have tx : (x.take n).length = n := by simp [lx]
  have ty : (y.take n).length = n := by simp [ly]
  unfold number at h
  cases big with
  | false => exact inj _ _ tx ty h
  | true => exact List.reverse_injective (inj _ _ (by simpa using lx) (by simpa using ly) h)

private theorem reduced (n : Nat) (big : Bool) (l : List Std.U8) : Int.bmod (number n big l) (2 ^ (8 * n)) = number n big l := by
  unfold number; exact Int.bmod_bmod

/-- The number of a distance after its field moved by `t`. -/
private theorem rebased {t : P.Move} {w} (kind : t.reloc = .Pc w) {s : Slice Std.U8} {big : Bool} {out : Std.Array Std.U8 8#usize} (room : s.val.length = wide t.reloc)
    (run : bald_input_patch_relocs.width.RelocTransplant.project_pc (ofMove t) s big = ok (some out)) :
    number (wide t.reloc) big out.val = Int.bmod (number (wide t.reloc) big s.val + (t.old_offset.val - t.new_offset.val)) (2 ^ (8 * wide t.reloc)) := by
  rw [kind] at room ⊢
  cases w with
  | B2 =>
    obtain ⟨o,go,is⟩ := bald_input_patch_relocs.pc16_keeps_its_target (ofMove t) s big (by simp [ofMove,kind,ofKind,ofScalar]) (by change s.val.length = 2 at room; omega)
    obtain rfl := ok_injective (go.symm.trans run)
    have is : number 2 big out.val = number 2 big s.val + bald_input_patch_relocs.drift (ofMove t) := is
    rw [show wide (.Pc .B2) = 2 from rfl,← reduced 2 big out.val,is]; rfl
  | B4 =>
    obtain ⟨o,go,is⟩ := bald_input_patch_relocs.pc32_keeps_its_target (ofMove t) s big (by simp [ofMove,kind,ofKind,ofScalar]) (by change s.val.length = 4 at room; omega)
    obtain rfl := ok_injective (go.symm.trans run)
    have is : number 4 big out.val = number 4 big s.val + bald_input_patch_relocs.drift (ofMove t) := is
    rw [show wide (.Pc .B4) = 4 from rfl,← reduced 4 big out.val,is]; rfl
  | B8 =>
    obtain ⟨o,go,is⟩ := bald_input_patch_relocs.pc64_keeps_its_target (ofMove t) s big (by simp [ofMove,kind,ofKind,ofScalar]) (by change s.val.length = 8 at room; omega)
    obtain rfl := Option.some.inj (ok_injective (go.symm.trans run))
    exact is

/-- `Moves` holds for a distance to 205 whose field moves from 101 to 105: it held 104 and then holds 100. -/
example : Moves false ⟨100,[],120,fun k => if 1 ≤ k then [104#u8,0#u8,0#u8,0#u8][k - 1]? else none⟩ ⟨100,[],120,fun k => if 5 ≤ k then [100#u8,0#u8,0#u8,0#u8][k - 5]? else none⟩
    ⟨1#u32,5#u32,.Pc .B4⟩ := by
  refine ⟨205,⟨[104#u8,0#u8,0#u8,0#u8],rfl,fun i lt => ?_,by decide⟩,⟨[100#u8,0#u8,0#u8,0#u8],rfl,fun i lt => ?_,by decide⟩⟩ <;>
    (change i < 4 at lt; interval_cases i <;> rfl)

variable {τ : Type} [bald_output_patch_validate.Foreign τ] [bald_output_patch_validate.Calls τ]

omit [bald_output_patch_validate.Calls τ] in
/-- **The check computes the values of the new link**, if each move is that of a relocation whose target stays, the old file has what relocations left in the old
link, and each byte that a relocation writes in the new link belongs to a move. -/
theorem values_hold {map : Slice Std.U8} {moves : List P.Move} {p q : Piece Std.U8} (start : q.start = p.start)
    (file : ∀ k v, p.field k = some v → map.val[p.start + k]? = some v)
    (moved : ∀ big, PlanSections.Order map big → ∀ t ∈ moves, Moves big p q t)
    (covered : ∀ k, (q.field k).isSome → ∃ t ∈ moves, t.new_offset.val ≤ k ∧ k < t.new_offset.val + wide t.reloc) :
    Values map PlanWhole.none_ moves q := by
  constructor
  · intro t m o x w here run i lt
    obtain ⟨n,a,b,old,big,_,en,ea,eb,read,ws,we,holds,order⟩ := PlanSections.transplant_sound run
    have n_ : n.val = wide t.reloc := width en
    have ea : a.val = o.val + t.old_offset.val := ea
    have small : wide t.reloc ≤ 8 := by rcases t.reloc with c | c | c | c <;> cases c <;> simp [wide]
    have ws : w.output.start.val = o.val + t.new_offset.val := ws
    have we : w.output.end.val = o.val + t.new_offset.val + n.val := we
    have lt : i < wide t.reloc := by omega
    obtain ⟨answer,_,go,_,is⟩ := FieldRestore.field_exact map ⟨a,b⟩ PlanWhole.none_ (by simp [FieldRestore.Proper,PlanWhole.none_]) (by dsimp only; omega) (Array.repeat 8#usize 0#u8)
    have same := (Prod.mk.inj (ok_injective (go.symm.trans read))).1
    obtain ⟨len,bytes⟩ := is _ same
    dsimp only at len bytes
    have len : old.val.length = wide t.reloc := by omega
    have had : ∀ j v, j < wide t.reloc → p.field (t.old_offset.val + j) = some v → old.val[j]? = some v := fun j v l e => by
      rw [bytes j (by omega)]
      simp only [PlanWhole.none_,FieldRestore.byte,Slice.from_val,List.find?_nil]
      rw [show a.val + j = p.start + (t.old_offset.val + j) by omega]
      exact file _ _ e
    have moves := moved big order t m
    have kept (still : w.bytes.val.take old.val.length = old.val) : w.bytes.val[i]? = old.val[i]? := by
      rw [← still,List.getElem?_take_of_lt (by omega)]
    have stays (e : t.old_offset.val = t.new_offset.val) (still : w.bytes.val.take old.val.length = old.val)
        (each : ∀ i, i < wide t.reloc → (p.field (t.old_offset.val + i)).isSome ∧ q.field (t.old_offset.val + i) = p.field (t.old_offset.val + i)) :
        q.field (t.new_offset.val + i) = w.bytes.val[i]? := by
      obtain ⟨some_,eq⟩ := each i lt
      obtain ⟨v,ev⟩ := Option.isSome_iff_exists.mp some_
      rw [← e,eq,ev,kept still,had i v lt ev]
    -- The old number, and the new one.
    have numbers (h : ∃ target, Writes big p t.reloc t.old_offset.val target ∧ Writes big q t.reloc t.new_offset.val target) :
        ∃ target new, new.length = wide t.reloc ∧ q.field (t.new_offset.val + i) = new[i]? ∧
          number (wide t.reloc) big old.val = Int.bmod (if relative t.reloc then target - (p.start + t.old_offset.val) else target) (2 ^ (8 * wide t.reloc)) ∧
          number (wide t.reloc) big new = Int.bmod (if relative t.reloc then target - (q.start + t.new_offset.val) else target) (2 ^ (8 * wide t.reloc)) := by
      obtain ⟨target,⟨u,lu,iu,nu⟩,⟨v,lv,iv,nv⟩⟩ := h
      have : old.val = u := by
        apply List.ext_getElem?; intro j
        by_cases l : j < wide t.reloc
        · have e : u[j]? = some u[j] := List.getElem?_eq_getElem (by omega)
          rw [e]; exact had j _ l ((iu j l).trans e)
        · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      exact ⟨target,v,lv,iv i lt,this ▸ nu,nv⟩
    have ended {new : List Std.U8} (ln : new.length = wide t.reloc) (eq : number (wide t.reloc) big new = number (wide t.reloc) big w.bytes.val) :
        new[i]? = w.bytes.val[i]? := by
      have eight : w.bytes.val.length = 8 := w.bytes.property
      have := congrArg (·[i]?) (same_bytes (by omega) (by omega) eq)
      simpa [List.getElem?_take_of_lt lt] using this
    unfold Moves at moves
    unfold PlanSections.Holds at holds
    obtain ⟨from_,to_,kind⟩ := t
    cases kind with
    | Abs c =>
      obtain ⟨target,new,ln,e,no,nn⟩ := numbers moves
      have holds : w.bytes.val.take old.val.length = old.val := holds
      rw [e]
      refine ended ln (nn.trans (no.symm.trans ?_))
      rw [len] at holds
      rw [← holds]; unfold number; simp [List.take_take]
    | Pc c =>
      obtain ⟨target,new,ln,e,no,nn⟩ := numbers moves
      obtain ⟨s,rfl_,run'⟩ : ∃ s : Slice Std.U8, s.val = old.val ∧ _ := holds
      obtain rfl := Slice.ext _ _ rfl_
      have run' := (projected ⟨from_,to_,.Pc c⟩ s big).symm.trans run'
      rw [e]
      refine ended ln ?_
      rw [rebased rfl len run',nn,no]
      simp only [relative,ite_true,Int.bmod_add_bmod]
      congr 1
      rw [start]; ring
    | Fixed c => exact stays holds.1 holds.2 moves
    | Branch26 c => exact stays holds.1 holds.2 moves
  · intro k some_
    obtain ⟨t,m,lo,hi⟩ := covered k some_
    obtain ⟨n,e⟩ : ∃ n, bald_output_patch_validate.bald_input_patch_relocs.PatchReloc.width (V.ofReloc t.reloc) = ok n := by
      rcases t.reloc with c | c | c | c <;> cases c <;> exact ⟨_,rfl⟩
    exact ⟨t,m,n,e,lo,by rw [width e]; exact hi⟩

open bald_input_cache_patch_plan (Foreign Calls)
open PlanParts (Record Id)

/-- **A resized section fits the new link.** `section_fits` for a section that changes in its slot, with the values of its relocations: the plan covers the
section's piece if the slot is the room of the piece, relocations write inside of it, their targets stay (`Moves`), and each byte that they write in the
new link belongs to a planned move. -/
theorem resized_fits {σ : Type} [Foreign σ] [Calls σ] {pb : Record} {fp : bald_input_cache_patch_plan.bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8}
    {i : Std.Usize} {s : Id} {sec : P.Sec} {w : bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion} {blob : Std.Usize} {incremental : Bool}
    {old : bald_input_cache_patch_plan.Previous} {seen : bald_input_cache_patch_plan.bald_input_patch_compare.Comparison} {kind : Option bald_input_cache_patch_plan.Table}
    {l : WindowGaps.Windows} {p q : Piece Std.U8} {made tail routes} (file : PlanFiles.File (σ := τ))
    (own : ∀ d, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok d → d = data)
    (called : Called (σ := σ)) (r : PlanMeant.Recalls pb data output i s sec w old l p q) (order : WindowGaps.Ordered sec.body.len.val 0 l)
    (asked : PlanStep.Asked pb fp data output i s sec w seen kind)
    (good : PlanStep.Planned.Good pb fp data output i s sec w blob incremental old seen kind made (.Grown tail routes))
    (inside : ∀ k, (p.field k).isSome → k < p.bytes.length) :
    ∃ part o new slot moves snap copy, made = [part] ∧ part.output = some o ∧ o.mode = .Resize new slot moves snap copy ∧
      bald_input_cache_patch_plan.bald_incremental_slots.checked_incremental_slot new = ok (some slot) ∧
      (q.start + slot.val = q.stop → (∀ big, PlanSections.Order output big → ∀ t ∈ moves.val, Moves big p q t) →
        (∀ k, (q.field k).isSome → ∃ t ∈ moves.val, t.new_offset.val ≤ k ∧ k < t.new_offset.val + wide t.reloc) →
        PlanWhole.Covers (image output) output (file,V.ofPart o) [(p,q)]) := by
  obtain ⟨part,o,new,slot,moves,snap,copy,one,out,mode,slotted,fits⟩ := (section_fits (map := output) file own called r order asked good).2.2 _ _ rfl
  refine ⟨part,o,new,slot,moves,snap,copy,one,out,mode,slotted,fun room moved covered => fits room (values_hold r.start (fun k v e => ?_) moved covered)⟩
  rw [r.file k (inside k (by rw [e]; rfl)),e]; rfl

#print axioms values_hold
#print axioms resized_fits

end PlanValues
