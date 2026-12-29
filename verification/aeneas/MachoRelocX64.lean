import MachoRelocPointer
import MachoRelocAims
import MachoRelocWords

/-! x86-64 relocations of the shipped Rust against the reference's `apply`. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Reach Rule Form rule)
namespace MachoRelocX64
open MachoRelocBytes MachoRelocNames MachoRelocPointer
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {N E : Type} {find : Names N E} {names : N}

/-- A PC-relative relocation, its entry in the reference's table, and how far
the program counter is from the start of the field. -/
def Entry (kind : Nat) (r : Rule) (past : Nat) : Prop :=
  (kind = 1 ∧ r = ⟨.address,.relative 4,false⟩ ∧ past = 4) ∨ (kind = 2 ∧ r = ⟨.call,.relative 4,false⟩ ∧ past = 4) ∨
  (kind = 3 ∧ r = ⟨.slot,.relative 4,true⟩ ∧ past = 4) ∨ (kind = 4 ∧ r = ⟨.slot,.relative 4,false⟩ ∧ past = 4) ∨
  (kind = 6 ∧ r = ⟨.address,.relative 5,false⟩ ∧ past = 5) ∨ (kind = 7 ∧ r = ⟨.address,.relative 6,false⟩ ∧ past = 6) ∨
  (kind = 8 ∧ r = ⟨.address,.relative 8,false⟩ ∧ past = 8) ∨ (kind = 9 ∧ r = ⟨.thread,.relative 4,true⟩ ∧ past = 4)

theorem kind_is {k : Std.U8} {n : Nat} (small : n < 256) (h : k.val = n) : k = ⟨BitVec.ofNat 8 n⟩ :=
  UScalar.eq_of_val_eq (by rw [h]; change n = (BitVec.ofNat 8 n).toNat; rw [BitVec.toNat_ofNat]; omega)

theorem entry_rule {kind width past : Nat} {pcrel : Bool} {minus : Option MachoLink.Target} {r : Rule} (h : Entry kind r past) :
    rule .x64 ⟨kind,width,pcrel,minus⟩ = some r ∧ r.form = .relative past ∧ 4 ≤ past ∧ past ≤ 8 := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    exact ⟨rfl,rfl,by decide,by decide⟩

/-- The instruction before the field has the opcode of a load. -/
def Loads (out : Slice Std.U8) (p : Nat) : Prop := 2 ≤ p ∧ out.val[p - 2]? = some 0x8b#u8

instance (out : Slice Std.U8) (p : Nat) : Decidable (Loads out p) := by unfold Loads; infer_instance

private theorem set_none {α} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih => rw [List.set_opt]; split <;> simp [ih]

private theorem set_some {α} (l : List α) (i : Nat) (v : α) : l.set_opt i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [List.set_opt]
    cases i with
    | zero => simp
    | succ i => simp [ih]

theorem opcode (out : Slice Std.U8) (q : Std.Usize) :
    ∃ back, core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) out q = ok (out.val[q.val]?,back) ∧
      back out.val[q.val]? = out ∧ back none = out ∧
      ∀ v : Std.U8, q.val < out.val.length → (back (some v)).val = out.val.set q.val v := by
  refine ⟨_,by simp only [core.slice.Slice.get_mut,core.slice.index.Usize.get_mut]; rfl,?_,?_,?_⟩
  · apply Slice.ext
    cases h : out.val[q.val]? with
    | none => simp [Slice.set_opt,set_none]
    | some b =>
      obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp h
      simp [Slice.set_opt,set_some]
  · apply Slice.ext
    simp [Slice.set_opt,set_none]
  · intro v _
    simp [Slice.set_opt,set_some]

/-- `movq` becomes `leaq` if there is no slot. -/
theorem relaxes (out : Slice Std.U8) (f : Fixup) (aim : Aim) (direct : Bool)
    (is : direct = match aim with | .Place _ d => d | _ => false) (moves : f.kind.val = 9 → Loads out f.at.val) :
    ∃ x mid, x86_64.relax E out f aim = ok (x,mid) ∧
      if direct = false then x = .Ok () ∧ mid = out
      else if Loads out f.at.val then x = .Ok () ∧ mid.val = out.val.set (f.at.val - 2) 0x8d#u8
      else ∃ e, x = .Err e := by
  have flag : ∀ g : Bool → Result (core.result.Result Unit (Failure E) × Slice Std.U8), (do
      let d ← (match (generalizing := false) aim with
        | .Bound => ok false
        | .Cell _ => ok false
        | .Place _ b => if b then ok true else ok false : Result Bool)
      g d) = g direct := by
    intro g
    subst is
    cases aim with
    | Place _ d => cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok]
    | _ => simp only [bind_ok]
  by_cases plain : direct = false ∧ f.kind.val ≠ 9
  · obtain ⟨rfl,k⟩ := plain
    have test : (f.kind != 9#u8) = true := bne_iff_ne.mpr fun h => k (by rw [h]; rfl)
    exact ⟨_,_,by unfold x86_64.relax; refine (flag _).trans ?_; follow [bald_macho_types.X86_64_RELOC_TLV,test],by simp⟩
  have test : direct = false → (f.kind != 9#u8) = false := by
    intro h
    have : f.kind.val = 9 := by simpa [h] using plain
    rw [kind_is (by decide) this]; rfl
  have none_ := Usize.checked_sub_bv_spec f.at 2#usize
  cases sub : Usize.checked_sub f.at 2#usize with
  | none =>
    rw [sub] at none_
    replace none_ : f.at.val < 2 := none_
    have no : ¬Loads out f.at.val := fun h => by have := h.1; omega
    cases direct with
    | false => exact absurd (moves (by simpa using plain)) no
    | true => exact ⟨_,_,by unfold x86_64.relax; refine (flag _).trans ?_; follow [sub],by simp [no]⟩
  | some q =>
    rw [sub] at none_
    have vq : q.val = f.at.val - 2 := none_.2.1
    have two : 2 ≤ f.at.val := none_.1
    obtain ⟨back,run,same,gone,put⟩ := opcode out q
    rw [vq] at run same put
    cases there : out.val[f.at.val - 2]? with
    | none =>
      have no : ¬Loads out f.at.val := fun h => by have := h.2; rw [there] at this; cases this
      cases direct with
      | false => exact absurd (moves (by simpa using plain)) no
      | true => exact ⟨_,_,by unfold x86_64.relax; refine (flag _).trans ?_; follow [sub,run,there],by simp [no]⟩
    | some b =>
      rw [there] at run same
      by_cases load : b = 0x8b#u8
      · subst load
        have yes : Loads out f.at.val := ⟨two,there⟩
        have inside_ : f.at.val - 2 < out.val.length := (List.getElem?_eq_some_iff.mp there).1
        have lea : x86_64.LEA = 0x8d#u8 := by unfold x86_64.LEA; rfl
        have other : (0x8b#u8 != x86_64.MOV) = false := by unfold x86_64.MOV; rfl
        cases direct with
        | false =>
          exact ⟨_,_,by unfold x86_64.relax; refine (flag _).trans ?_; follow [bald_macho_types.X86_64_RELOC_TLV,test,sub,run,other],by simp [same]⟩
        | true =>
          exact ⟨_,_,by unfold x86_64.relax; refine (flag _).trans ?_; follow [sub,run,other],by rw [ite_eq_right (by decide),ite_eq_left yes]; exact ⟨rfl,lea ▸ put x86_64.LEA inside_⟩⟩
      · have no : ¬Loads out f.at.val := fun h => load (by have := h.2; rw [there] at this; exact Option.some.inj this)
        have other : (b != x86_64.MOV) = true := by unfold x86_64.MOV; exact bne_iff_ne.mpr load
        cases direct with
        | false => exact absurd (moves (by simpa using plain)) no
        | true => exact ⟨_,_,by unfold x86_64.relax; refine (flag _).trans ?_; follow [sub,run,other],by simp [no]⟩

/-! ### The field -/

theorem behind_is {kind : Std.U8} {r : Rule} {past : Nat} (entry : Entry kind.val r past) :
    ∃ b : Std.I64, x86_64.behind E kind = ok (.Ok b) ∧ b.val = (past : Int) - 4 := by
  rcases entry with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;>
    rw [kind_is (by decide) k] <;> exact ⟨_,rfl,rfl⟩

/-- Bald computes the reference's address exactly, or both refuse. -/
def Exact (y : core.result.Result Std.I128 (Failure E)) (place : CoreLink.Result Int) : Prop :=
  match place with
  | .ok t => (∃ v, y = .Ok v ∧ v.val = t) ∧ -2 ^ 80 ≤ t ∧ t < 2 ^ 80
  | .error _ => ∃ e, y = .Err e

/-- What the field adds: its contents, and the bytes behind it that the assembler took off. -/
def held (f : Fixup) (out : Slice Std.U8) (past : Nat) : Int :=
  (BitVec.ofNat 32 (word out.val f.at.val 4)).toInt + ((past : Int) - 4)

theorem held_small (f : Fixup) (out : Slice Std.U8) {past : Nat} (h : 4 ≤ past ∧ past ≤ 8) :
    -2 ^ 31 ≤ held f out past ∧ held f out past < 2 ^ 31 + 4 := by
  have := (BitVec.ofNat 32 (word out.val f.at.val 4)).le_toInt
  have := (BitVec.ofNat 32 (word out.val f.at.val 4)).toInt_lt
  unfold held; omega

theorem word_set (l : List Std.U8) (k p n : Nat) (v : Std.U8) (h : k < p) : word (l.set k v) p n = word l p n := by
  unfold word Stub.field
  rw [List.drop_set_of_lt h]

theorem stored_set (out mid : Slice Std.U8) (k : Nat) (v : Std.U8) (h : k < out.val.length) (is : mid.val = out.val.set k v) :
    Stored out mid k 1 v.val := by
  have := LinkFields.patched out.val [v] k (by simpa using h)
  have one : bytes [v] = CoreLink.putFixed 1 v.val := by
    have := LinkFields.fixed [v]
    rwa [show Stub.unsigned [v] = v.val by simp [Stub.unsigned]] at this
  rw [Stored,← one,this,is]
  congr 2
  rw [List.setSlice!]
  have : min [v].length (out.val.length - k) = 1 := by simp; omega
  rw [this,List.set_eq_take_append_cons_drop]
  simp [h]

/-- The distance in the field, or a refusal. -/
def distance_word (past : Nat) (place t : Int) : CoreLink.Result Nat :=
  if MachoLink.Reloc.fits 32 (t - (place + past)) then .ok (BitVec.ofInt 32 (t - (place + past))).toNat else .error ""

/-- The field itself, once the opcode is right. -/
theorem fills {f : Fixup} {past : Nat} {r : Rule} (entry : Entry f.kind.val r past) (out mid : Slice Std.U8) (aim : Aim)
    (relaxed : x86_64.relax E out f aim = ok (.Ok (),mid)) (room : f.at.val + 4 ≤ mid.val.length) (small : 4 ≤ past ∧ past ≤ 8)
    (goal : CoreLink.Result Int)
    (value : ∀ a : Std.I64, a.val = held f mid past → ∃ y, x86_64.target find aim a f.input names = ok y ∧ Exact y goal) :
    ∃ x after, x86_64.store find out f aim names = ok (x,after) ∧
      Fills mid after x f.at.val 4 (goal >>= distance_word past f.place.val) := by
  obtain ⟨b,back_,vb⟩ := behind_is (E := E) entry
  obtain ⟨a,back,run,old,same,put⟩ := inside E 4#usize (n := 4) rfl mid f.at room
  have near := held_small f mid small
  have vi : (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = (BitVec.ofNat 32 (word mid.val f.at.val 4)).toInt := by
    rw [show (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = (core.num.I32.from_le_bytes a).val by simp,fromI32,old]
  obtain ⟨z,p1,p1',vz⟩ := WideInts.plus64 _ b vi vb (by unfold held at near; omega)
  obtain ⟨y,asked,is⟩ := value z vz
  cases goal with
  | error _ =>
    obtain ⟨e,rfl⟩ := is
    exact ⟨_,_,by follow [x86_64.store,back_,relaxed,run,p1,p1',asked],_,rfl⟩
  | ok t =>
    obtain ⟨⟨v,rfl,vv⟩,lo,hi⟩ := is
    obtain ⟨vp,_,big⟩ := WideInts.nat64 f.place
    have four : (4#i128 : Std.I128).val = 4 := rfl
    obtain ⟨q,p2,p2',vq⟩ := WideInts.plus _ _ vp four (by omega)
    obtain ⟨n,p3,p3',vn⟩ := WideInts.plus q (core.convert.num.FromI128I64.from b) vq (b := (past : Int) - 4) (by simp [vb]) (by omega)
    obtain ⟨d,p4,p4',vd⟩ := WideInts.minus v n vv vn (by omega)
    obtain ⟨w,made,fine⟩ := MachoRelocWords.signed32_is (E := E) d
    have vd : d.val = t - (f.place.val + past) := by rw [vd]; omega
    change ∃ x after, _ ∧ Fills mid after x f.at.val 4 (distance_word past f.place.val t)
    unfold distance_word
    rw [vd] at fine
    cases fits : MachoLink.Reloc.fits 32 (t - (f.place.val + past)) with
    | false =>
      rw [fits] at fine
      obtain ⟨e,rfl⟩ := fine
      exact ⟨_,_,by follow [x86_64.store,back_,relaxed,run,p1,p1',asked,p2,p2',p3,p3',p4,p4',made],_,rfl⟩
    | true =>
      rw [fits] at fine
      obtain ⟨w,rfl,vw⟩ := fine
      refine ⟨_,_,by follow [x86_64.store,back_,relaxed,run,p1,p1',asked,p2,p2',p3,p3',p4,p4',made],rfl,room,?_⟩
      have := put (core.num.U32.to_le_bytes w)
      rw [LeFields.value32] at this
      exact (show w.val = _ from vw) ▸ this

/-- The reference's bytes for a value, with the opcode if there is no slot. -/
theorem store_is {c : Context} {s : Site} {f : Fixup} {pcrel : Bool} {target : MachoLink.Target} {r : Rule} {past : Nat}
    {out : Slice Std.U8} (x64 : c.arch = .x64) (entry : Entry f.kind.val r past) (place : s.address = f.place.val)
    (room : f.at.val + 4 ≤ out.val.length) (aim : Aim) (direct : Bool)
    (is : direct = match aim with | .Place _ d => d | _ => false) (moves : f.kind.val = 9 → Loads out f.at.val)
    (lea : direct = true → if Loads out f.at.val then
        MachoLink.Reloc.loadToLea (bytes out.val) f.at.val = .ok ⟨f.at.val - 2,1,0x8d⟩
      else ∃ e, MachoLink.Reloc.loadToLea (bytes out.val) f.at.val = .error e)
    (goal : CoreLink.Result Int)
    (value : ∀ a : Std.I64, a.val = held f out past → ∃ y, x86_64.target find aim a f.input names = ok y ∧ Exact y goal) :
    ∃ x after, x86_64.store find out f aim names = ok (x,after) ∧
      Does out after x (goal >>= fun t => MachoLink.Reloc.store c s (fixup f pcrel target) (bytes out.val) (.relative past)
        (word out.val f.at.val 4) t direct) := by
  obtain ⟨_,_,lo,hi⟩ := entry_rule (width := 4) (pcrel := true) (minus := none) entry
  obtain ⟨b,back_,vb⟩ := behind_is (E := E) entry
  obtain ⟨x,mid,relaxed,how⟩ := relaxes (E := E) out f aim direct is moves
  have formula (t : Int) : MachoLink.Reloc.store c s (fixup f pcrel target) (bytes out.val) (.relative past) (word out.val f.at.val 4) t direct =
      ((MachoLink.Reloc.lower (.relative past) direct (word out.val f.at.val 4) f.place.val t) >>= fun w =>
        if direct then MachoLink.Reloc.loadToLea (bytes out.val) f.at.val >>= fun o => .ok (.store [o,⟨f.at.val,4,w⟩])
        else .ok (.store [⟨f.at.val,4,w⟩])) := by
    unfold MachoLink.Reloc.store
    rw [place,x64]
    cases direct <;> rfl
  have low (t : Int) : ∃ m, MachoLink.Reloc.lower (.relative past) direct (word out.val f.at.val 4) f.place.val t =
      if MachoLink.Reloc.fits 32 (t - (f.place.val + past)) then .ok (BitVec.ofInt 32 (t - (f.place.val + past))).toNat else .error m := by
    have written : MachoLink.Reloc.lower (.relative past) direct (word out.val f.at.val 4) f.place.val t =
      (Form.relative past).write (word out.val f.at.val 4) f.place.val t := by cases direct <;> rfl
    refine ⟨"PC-relative target is out of range",?_⟩
    rw [written]
    simp only [Form.write]
    cases MachoLink.Reloc.fits 32 (t - (f.place.val + past)) <;> rfl
  cases direct with
  | false =>
    rw [ite_eq_left rfl] at how
    obtain ⟨rfl,rfl⟩ := how
    obtain ⟨x,after,run,done⟩ := fills entry mid mid aim relaxed room ⟨lo,hi⟩ goal value
    refine ⟨x,after,run,?_⟩
    cases goal with
    | error _ => exact done
    | ok t =>
      obtain ⟨m,low⟩ := low t
      change Does mid after x (MachoLink.Reloc.store c s (fixup f pcrel target) (bytes mid.val) (.relative past) (word mid.val f.at.val 4) t false)
      change Fills mid after x f.at.val 4 (distance_word past f.place.val t) at done
      unfold distance_word at done
      rw [formula,low]
      cases fits : MachoLink.Reloc.fits 32 (t - (f.place.val + past)) with
      | false => rw [fits] at done; exact done
      | true =>
        rw [fits] at done
        obtain ⟨ok_,_,put⟩ := done
        exact ⟨ok_,(stores_one _ _ _ _).trans put⟩
  | true =>
    rw [ite_eq_right (by decide)] at how
    have lea := lea rfl
    by_cases load : Loads out f.at.val
    · rw [ite_eq_left load] at how lea
      obtain ⟨rfl,set⟩ := how
      have inside_ : f.at.val - 2 < out.val.length := (List.getElem?_eq_some_iff.mp load.2).1
      have two := load.1
      have same : word mid.val f.at.val 4 = word out.val f.at.val 4 := by rw [set]; exact word_set _ _ _ _ _ (by omega)
      have held_same : held f mid past = held f out past := by unfold held; rw [same]
      obtain ⟨x,after,run,done⟩ := fills entry out mid aim relaxed (by rw [set]; simpa using room) ⟨lo,hi⟩ goal (held_same ▸ value)
      refine ⟨x,after,run,?_⟩
      cases goal with
      | error _ => exact done
      | ok t =>
        obtain ⟨m,low⟩ := low t
        change Does out after x (MachoLink.Reloc.store c s (fixup f pcrel target) (bytes out.val) (.relative past) (word out.val f.at.val 4) t true)
        change Fills mid after x f.at.val 4 (distance_word past f.place.val t) at done
        unfold distance_word at done
        rw [formula,low]
        cases fits : MachoLink.Reloc.fits 32 (t - (f.place.val + past)) with
        | false => rw [fits] at done; exact done
        | true =>
          rw [fits] at done
          obtain ⟨ok_,_,put⟩ := done
          change Does out after x (MachoLink.Reloc.loadToLea (bytes out.val) f.at.val >>= fun o => .ok (.store [o,⟨f.at.val,4,_⟩]))
          rw [lea]
          refine ⟨ok_,?_⟩
          have first := stored_set out mid (f.at.val - 2) 0x8d#u8 inside_ set
          have first : CoreLink.Patch.put (bytes out.val) (f.at.val - 2) (CoreLink.putFixed 1 0x8d) = .ok (bytes mid.val) := first
          change (CoreLink.Patch.put (bytes out.val) (f.at.val - 2) (CoreLink.putFixed 1 0x8d) >>= fun b => stores b [⟨f.at.val,4,_⟩]) = _
          rw [first]
          exact (stores_one _ _ _ _).trans put
    · rw [ite_eq_right load] at how lea
      obtain ⟨e,rfl⟩ := how
      obtain ⟨m,lea⟩ := lea
      refine ⟨_,_,by follow [x86_64.store,back_,relaxed],?_⟩
      cases goal with
      | error _ => exact (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)
      | ok t =>
        obtain ⟨n,low⟩ := low t
        change Does out mid _ (MachoLink.Reloc.store c s (fixup f pcrel target) (bytes out.val) (.relative past) (word out.val f.at.val 4) t true)
        rw [formula,low]
        cases MachoLink.Reloc.fits 32 (t - (f.place.val + past)) with
        | false => exact (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)
        | true =>
          change Does out mid _ (MachoLink.Reloc.loadToLea (bytes out.val) f.at.val >>= fun o => .ok (.store [o,⟨f.at.val,4,_⟩]))
          rw [lea]
          exact (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)

#print axioms behind_is
#print axioms relaxes

end MachoRelocX64
