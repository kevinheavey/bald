import ApplyTlsWritten
import ApplyTlsModule
import ApplyTlsSlot
import GotWritten
import ApplyStatic
import ThreadWholeBlock

/-! Where Bald changes an access to a thread-local variable, the new code is one of the forms that the claim about whole links accepts (`Case.access`). `ApplyTls` and the files
behind it have the bytes that Bald writes, and `ThreadRelax` when such code is right. Both take the forms from `LinkReference.TlsLower`. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace ThreadWritten
open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference.TlsLower
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {s t : Slice Std.U8} {i : ApplyInput (σ := σ)}
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc}

/-- The section of the input is what Bald reads, and so is the relocation. -/
structure Site (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (base : Nat) (d : Contribution) (r : Reloc) : Prop where
  code : r.code = i.rtype.val
  addend : r.addend = i.addend.val
  offset : r.offset = i.off.val
  same : i.rela.r_offset.val = i.off.val
  size : d.size = i.src.val.length
  data : ∀ k (h : k < i.src.val.length), Relr.Elf.bytes d.data k = (i.src.val[k]).val
  place : Apply.Is i.place (base+r.offset : Nat)
  room : i.off.val+4 ≤ s.val.length

theorem input_is (site : Site s i base d r) {q n : Nat} (inside : q+n ≤ d.size) : ThreadRelax.input d q n = ((i.src.val.drop q).take n).map (·.val) := by
  have inside' : q+n ≤ i.src.val.length := by rw [← site.size]; exact inside
  unfold ThreadRelax.input
  rw [ite_eq_left inside]
  apply List.ext_getElem (by simp; omega)
  intro k a b
  have lt : k < n := by simpa using a
  simp only [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
  exact site.data (q+k) (by omega)

theorem before_is (site : Site s i base d r) (inside : i.rela.r_offset.val ≤ i.src.val.length) (n : Nat) : ThreadRelax.before d r n = Apply.ahead i.src.val i.rela.r_offset.val n := by
  unfold ThreadRelax.before Apply.ahead
  rw [site.offset,← site.same]
  split
  · exact input_is site (by rw [site.size]; omega)
  · rfl

theorem after_is (site : Site s i base d r) (inside : i.rela.r_offset.val+4 ≤ i.src.val.length) : ThreadRelax.after d r = Apply.next i.src.val (i.rela.r_offset.val+4) 15 := by
  unfold ThreadRelax.after Apply.next
  have size := site.size
  rw [site.offset,← site.same,input_is site (by omega),size]
  congr 1
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take,List.getElem?_drop]
  split <;> split
  · rfl
  · omega
  · rw [List.getElem?_eq_none (by omega)]
  · rfl

/-! ## The bytes of a form -/

theorem codes_val {l : List Nat} (small : ∀ x ∈ l, x < 256) : (Apply.codes l).map (·.val) = l := by
  unfold Apply.codes
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  refine List.map_congr_left fun x mem => ?_
  show (Apply.byte x).val = x
  rw [GotWritten.byte_is]; exact Nat.mod_eq_of_lt (small x mem)

/-- A form whose field lies inside its code, which is all bytes. -/
structure Sound (f : Form) : Prop where
  small : ∀ x ∈ f.code, x < 256
  field : ∀ k, f.imm = some k → 0 < k ∧ k+4 ≤ f.code.length
  some_ : 0 < f.code.length

/-- The file has the bytes that Bald left at the instruction, and something follows them. -/
structure Filed (c : Case) (base : Nat) (t : Slice Std.U8) (off back n : Nat) : Prop where
  code : Code c (base+off-back) (((t.val.drop (off-back)).take n).map (·.val))
  more : (c.near (base+off-back+n) 0).isSome = true

/-- What the changed section has where the instruction was. -/
theorem taken {l : List Std.U8} {f : Form} {off k : Nat} {v : Int} (_ : f.back ≤ off) (room : off-f.back+f.code.length ≤ l.length) (sound : Sound f) (imm : f.imm = some k) :
    (((Apply.replaced l f off v).drop (off-f.back)).take f.code.length).map (·.val) = f.code.take k++four (CoreLink.Patch.word 4 v)++f.code.drop (k+4) := by
  obtain ⟨some_,le⟩ := sound.field k imm
  have key : ((Apply.replaced l f off v).drop (off-f.back)).take f.code.length = Apply.codes (f.code.take k)++Apply.little 4 (CoreLink.Patch.word 4 v)++Apply.codes (f.code.drop (k+4)) := by
    unfold Apply.replaced
    rw [imm]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    have size : (Apply.codes f.code).length = f.code.length := by simp [Apply.codes]
    split
    case isFalse => rw [List.getElem?_eq_none (by simp [Apply.codes,Apply.little_length]; omega)]
    next lt =>
    rw [List.getElem?_drop,Apply.edited,Apply.edited,Apply.edited_length,Apply.little_length,size]
    by_cases one : j < k
    · rw [ite_eq_right (by omega),ite_eq_left ⟨by omega,by omega,by omega⟩,List.append_assoc,List.getElem?_append_left (by simp [Apply.codes]; omega),show off-f.back+j-(off-f.back) = j by omega]
      simp [Apply.codes,List.getElem?_take,one]
    by_cases two : j < k+4
    · rw [ite_eq_left ⟨by omega,by omega,by omega⟩,List.append_assoc,List.getElem?_append_right (by simp [Apply.codes]; omega),List.getElem?_append_left (by simp [Apply.codes,Apply.little_length]; omega)]
      congr 1; simp [Apply.codes]; omega
    · rw [ite_eq_right (by omega),ite_eq_left ⟨by omega,by omega,by omega⟩,List.getElem?_append_right (by simp [Apply.codes,Apply.little_length]; omega),show off-f.back+j-(off-f.back) = j by omega]
      simp only [Apply.codes,List.map_take,List.map_drop,List.getElem?_map,List.getElem?_drop,List.length_append,List.length_map,List.length_take,Apply.little_length]
      congr 2; omega
  rw [key]
  simp only [List.map_append,GotWritten.four_codes]
  rw [codes_val fun x mem => sound.small x (List.mem_of_mem_take mem),codes_val fun x mem => sound.small x (List.mem_of_mem_drop mem)]

/-- **The bytes that Bald writes are the form**, with this number in its field. -/
theorem replaced {l : List Std.U8} {f : Form} {k : Nat} {v : Int} (far : f.back ≤ i.off.val) (room : i.off.val-f.back+f.code.length ≤ l.length) (sound : Sound f) (imm : f.imm = some k)
    (is : t.val = Apply.replaced l f i.off.val v) (offset : r.offset = i.off.val) (filed : Filed c base t i.off.val f.back f.code.length)
    (fits : Apply.Small 32 (SystemLink.reduce .signed v)) : ThreadRelax.Replaced c base r f (SystemLink.reduce .signed v) := by
  obtain ⟨some_,le⟩ := sound.field k imm
  obtain ⟨code,more⟩ := filed
  rw [is,taken far room sound imm,← offset] at code
  rw [← offset] at more
  have long : (f.code.take k++four (CoreLink.Patch.word 4 v)++f.code.drop (k+4)).length = f.code.length := by simp [GotChanged.length_four]; omega
  refine ⟨by rw [offset]; exact far,?_,?_⟩
  · have := GotChanged.still_at code 0 f.code.length sound.some_ (by omega)
    simpa using this
  · rw [imm]
    refine ⟨?_,?_,?_⟩
    · have := code.has 0 (f.code.take k) (by simp; omega) (by rw [long]; simp)
      rw [Nat.add_zero] at this
      rw [this,List.drop_zero,List.append_assoc,List.take_left' (by simp)]
      simp
    · by_cases last : f.code.length = k+4
      · have none_ : f.code.drop (k+4) = [] := List.drop_eq_nil_of_le (by omega)
        rw [none_]
        unfold Case.has
        rw [show base+r.offset-f.back+k+4 = base+r.offset-f.back+f.code.length by omega]
        obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp more
        rw [List.length_nil,hp]; rfl
      · have := code.has (k+4) (f.code.drop (k+4)) (by simp; omega) (by rw [long]; simp; omega)
        rw [show base+r.offset-f.back+k+4 = base+r.offset-f.back+(k+4) by omega,this,List.drop_left' (by simp [GotChanged.length_four]; omega)]
        simp
    · have holds := GotChanged.holds_at (y := SystemLink.reduce .signed v) code (k := k) (by rw [long]; omega) (by
        rw [List.append_assoc,List.drop_left' (by simp; omega),List.take_left' (GotChanged.length_four _),GotWritten.word_near])
      unfold Case.displacement
      rw [holds.number,Option.map_some,FieldMeans.signed_back (w := 4) (by omega) fits.1 fits.2]

/-! ## General dynamic -/

/-- The two forms, and the bytes before the field that they need. -/
theorem general_shape {before4 before3 behind : List Nat} {f : Form} {k : Callee} (h : (gdForm before4 behind).or (gdForm before3 behind) = some (f,k)) :
    Sound f ∧ f.imm = some 12 ∧ (f.back = 4 ∨ f.back = 3) ∧ f.code.take 4 = [0x64,0x48,0x8b,0x04] := by
  have one : ∀ b, ∀ f k, gdForm b behind = some (f,k) → Sound f ∧ f.imm = some 12 ∧ (f.back = 4 ∨ f.back = 3) ∧ f.code.take 4 = [0x64,0x48,0x8b,0x04] := by
    intro b f k h
    unfold gdForm at h
    dsimp only at h
    have small : Sound ⟨4,loadTP++addOffset,some 12⟩ := ⟨by decide,by intro k e; cases e; decide,by decide⟩
    have large : Sound ⟨3,loadTP++addOffset++[0x66,0x0f,0x1f,0x44,0,0],some 12⟩ := ⟨by decide,by intro k e; cases e; decide,by decide⟩
    split at h
    · cases h; exact ⟨small,rfl,.inl rfl,rfl⟩
    split at h
    · cases h; exact ⟨small,rfl,.inl rfl,rfl⟩
    split at h
    · cases h; exact ⟨large,rfl,.inr rfl,rfl⟩
    · cases h
  cases e : gdForm before4 behind with
  | none => rw [e,Option.none_or] at h; exact one _ _ _ h
  | some x => rw [e,Option.some_or] at h; cases h; exact one _ _ _ e

/-- And the bytes before the field are those of `lea`. -/
theorem general_lea {l : List Std.U8} {p : Nat} {behind : List Nat} {f : Form} {k : Callee} (h : (gdForm (Apply.ahead l p 4) behind).or (gdForm (Apply.ahead l p 3) behind) = some (f,k)) (inside : p ≤ l.length) :
    2 ≤ p ∧ (l[p-2]?).map (·.val) = some 0x8d := by
  have four (e : (Apply.ahead l p 4)[2]? = some 0x8d) : 2 ≤ p ∧ (l[p-2]?).map (·.val) = some 0x8d := by
    by_cases le : 4 ≤ p
    · rw [Apply.ahead_at l p 4 2 le (by decide),show p-4+2 = p-2 by omega] at e
      exact ⟨by omega,e⟩
    · unfold Apply.ahead at e; rw [ite_eq_right le] at e; cases e
  have three (e : (Apply.ahead l p 3)[1]? = some 0x8d) : 2 ≤ p ∧ (l[p-2]?).map (·.val) = some 0x8d := by
    by_cases le : 3 ≤ p
    · rw [Apply.ahead_at l p 3 1 le (by decide),show p-3+1 = p-2 by omega] at e
      exact ⟨by omega,e⟩
    · unfold Apply.ahead at e; rw [ite_eq_right le] at e; cases e
  have short : (Apply.ahead l p 3).length ≤ 3 := by unfold Apply.ahead; split <;> simp
  have long : (Apply.ahead l p 4).length ≤ 4 := by unfold Apply.ahead; split <;> simp
  cases e : gdForm (Apply.ahead l p 4) behind with
  | some x =>
    unfold gdForm at e
    dsimp only at e
    split at e
    · next a => simp only [Bool.and_eq_true,beq_iff_eq] at a; exact four (by rw [a.1]; rfl)
    split at e
    · next a => simp only [Bool.and_eq_true,beq_iff_eq] at a; exact four (by rw [a.1]; rfl)
    split at e
    · next a =>
      simp only [Bool.and_eq_true,beq_iff_eq] at a
      have size := congrArg List.length a.1
      have at_ := congrArg (·[1]?) a.1
      simp only [List.length_drop,List.length_cons,List.length_nil,List.getElem?_drop,List.getElem?_cons_succ,List.getElem?_cons_zero] at size at_
      by_cases le : 4 ≤ p
      · by_cases full : (Apply.ahead l p 4).length = 4
        · exact four (by rwa [show (Apply.ahead l p 4).length-3+1 = 2 by omega] at at_)
        · unfold Apply.ahead at full
          rw [ite_eq_left le] at full
          simp only [List.length_map,List.length_take,List.length_drop] at full
          omega
      · unfold Apply.ahead at size; rw [ite_eq_right le] at size; simp at size
    · cases e
  | none =>
    rw [e,Option.none_or] at h
    unfold gdForm at h
    dsimp only at h
    split at h
    · next a => simp only [Bool.and_eq_true,beq_iff_eq] at a; rw [a.1] at short; simp at short
    split at h
    · next a => simp only [Bool.and_eq_true,beq_iff_eq] at a; rw [a.1] at short; simp at short
    split at h
    · next a =>
      simp only [Bool.and_eq_true,beq_iff_eq] at a
      have size := congrArg List.length a.1
      have at_ := congrArg (·[1]?) a.1
      simp only [List.length_drop,List.length_cons,List.length_nil,List.getElem?_drop,List.getElem?_cons_succ,List.getElem?_cons_zero] at size at_
      exact three (by rwa [show (Apply.ahead l p 3).length-3+1 = 1 by omega] at at_)
    · cases h

/-- The section may only change an instruction if its bytes differ from those of the input. -/
theorem not_kept {n k v w : Nat} (inside : k < n) (now : c.number (base+r.offset-n+k) 1 = some v) (le : n ≤ r.offset) (was : Relr.Elf.bytes d.data (r.offset-n+k) = w) (room : r.offset ≤ d.size)
    (other : v ≠ w) : ThreadRelax.kept c base d r n = false := by
  unfold ThreadRelax.kept
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have has := h.1.2
  unfold ThreadRelax.before ThreadRelax.input at has
  rw [ite_eq_left le,ite_eq_left (by omega)] at has
  unfold Case.has at has
  rw [Option.any_eq_true] at has
  obtain ⟨p,near,same⟩ := has
  simp only [List.length_map,List.length_range,beq_iff_eq] at near same
  have at_ := congrArg (·[k]?) same
  simp only [List.getElem?_map,List.getElem?_range inside,Option.map_some,Option.some.injEq] at at_
  have near' : c.near (base+r.offset-n+k) 1 = some (p+k) := by
    unfold Case.near View.offset at near ⊢
    exact Relr.Mapping.mapRange_subrange c.file.read.layout near k 1 inside (by omega)
  unfold Case.number at now
  rw [near',Option.map_some] at now
  have := Option.some.inj now
  simp only [Relr.Elf.number,Relr.Store.read,List.range_one,List.map_cons,List.map_nil,Relr.value,Nat.add_zero,Nat.mul_zero] at this
  rw [this,was] at at_
  exact other at_

/-- The second byte of the instruction is another one. -/
theorem general_changed (site : Site s i base d r) {f : Form} {l : List Nat} (start : f.back ≤ i.off.val) (inside : i.rela.r_offset.val ≤ i.src.val.length) (backs : f.back = 4 ∨ f.back = 3)
    (code : Code c (base+i.off.val-f.back) l) (first : ∀ j < 4, l[j]? = [0x64,0x48,0x8b,0x04][j]?) (two : 2 ≤ i.rela.r_offset.val)
    (lea : (i.src.val[i.rela.r_offset.val-2]?).map (·.val) = some 0x8d) : ThreadRelax.kept c base d r 3 = false := by
  have offs : r.offset = i.off.val := site.offset
  have same := site.same
  have size := site.size
  rw [← offs] at code
  have new : ∃ v, c.number (base+r.offset-3+1) 1 = some v ∧ v ≠ 0x8d := by
    rcases backs with back | back
    · refine ⟨0x8b,?_,by decide⟩
      have := GotChanged.byte_at code (first 2 (by decide))
      rwa [back,show base+r.offset-4+2 = base+r.offset-3+1 by omega] at this
    · refine ⟨0x48,?_,by decide⟩
      have := GotChanged.byte_at code (first 1 (by decide))
      rwa [back] at this
  obtain ⟨v,now_,other⟩ := new
  have three : 3 ≤ r.offset := by omega
  have lt : r.offset-3+1 < i.src.val.length := by omega
  refine not_kept (k := 1) (w := 0x8d) (by decide) now_ three ?_ (by omega) other
  rw [site.data _ lt]
  rw [show i.rela.r_offset.val-2 = r.offset-3+1 by omega,List.getElem?_eq_getElem lt] at lea
  exact Option.some.inj lea

/-- In GNU mode, the number in the code of local exec is the distance of the variable from the thread pointer. -/
theorem distance {x p : Int} (gnu : i.layout.lld = false) (symbol : Apply.Is i.symbol x) (pointer : Apply.Is i.thread_pointer p) :
    ∃ v, tls.local_offset i = ok v ∧ Apply.Is v (x-p) := by
  obtain ⟨y,number⟩ := Apply.symbol_number i.rela
  refine ⟨_,?_,((symbol.sub pointer).add (Apply.Is.self 0#i64)).eq (by simp)⟩
  simp only [tls.local_offset,tls.tls_symbol,tls.tls_bias,bald_output_apply_types.RelocationLayout.tls_symbol,gnu,number,bald_input_types.InputSectionId.impl.file,
    bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,Bool.false_eq_true,ite_false,ite_self,lift,bind_ok,bind_tc_ok]

/-- **General dynamic becomes local exec.** `owns` says that the number leads from the thread pointer to the variable. -/
theorem general_right {I : Bool} {x : Int} (site : Site s i base d r) (h : Apply.Local s i x) (type_ : i.rtype.val = 19) {f : Form} {k : Callee} (exec : tls.shared_initial_exec i = ok false)
    (form : (gdForm (Apply.ahead i.src.val i.rela.r_offset.val 4) (Apply.next i.src.val (i.rela.r_offset.val+4) 15)).or
      (gdForm (Apply.ahead i.src.val i.rela.r_offset.val 3) (Apply.next i.src.val (i.rela.r_offset.val+4) 15)) = some (f,k))
    (inside : i.rela.r_offset.val+12 ≤ i.src.val.length) (room : i.off.val+f.code.length ≤ s.val.length+f.back) (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .GeneralDynamic = ok (.Ok true,t) ∧ t.val = Apply.replaced s.val f i.off.val x ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat),
      Filed c base t i.off.val f.back f.code.length → ThreadRelax.Calls c file r y k → c.shared = false →
      c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+SystemLink.reduce .signed x) 0 = true →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = true ∧ a.descriptor = none := by
  obtain ⟨t,run,is⟩ := Apply.general_dynamic I s i h exec form inside room start
  refine ⟨t,run,is,fun c file y from_ filed calls program owns => ?_⟩
  obtain ⟨sound,imm,backs,first⟩ := general_shape form
  have now := replaced (c := c) (base := base) (r := r) start (by omega) sound imm is site.offset filed h.fits
  have twelve := sound.field 12 imm
  obtain ⟨two,lea⟩ := general_lea form (by omega)
  refine ThreadRelax.general_local (by rw [site.code]; exact type_) ?_ (by rw [before_is site (by omega),before_is site (by omega),after_is site (by omega)]; exact form) calls now program owns
  refine general_changed site start (by omega) backs filed.code ?_ two lea
  intro j lt
  rw [is,taken start (by omega) sound imm,List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega),← first,List.getElem?_take_of_lt lt]

#print axioms distance
#print axioms general_right
/-! ## Accesses with one instruction -/

/-- Other bytes than these are there. -/
theorem not_has {a k v w : Nat} {l : List Nat} (now : c.number (a+k) 1 = some v) (is : l[k]? = some w) (other : v ≠ w) : c.has a l = false := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp is
  rw [Bool.eq_false_iff]
  intro has
  unfold Case.has at has
  rw [Option.any_eq_true] at has
  obtain ⟨p,near,same⟩ := has
  simp only [beq_iff_eq] at same
  have at_ := congrArg (·[k]?) same
  simp only [List.getElem?_map,List.getElem?_range inside,Option.map_some,List.getElem?_eq_getElem inside,is,Option.some.injEq] at at_
  have near' : c.near (a+k) 1 = some (p+k) := by
    unfold Case.near View.offset at near ⊢
    exact Relr.Mapping.mapRange_subrange c.file.read.layout near k 1 inside (by omega)
  unfold Case.number at now
  rw [near',Option.map_some] at now
  have := Option.some.inj now
  simp only [Relr.Elf.number,Relr.Store.read,List.range_one,List.map_cons,List.map_nil,Relr.value,Nat.add_zero,Nat.mul_zero] at this
  rw [this] at at_
  exact other at_

/-- What the forms for one instruction have in common: they end with the field, and their opcode is another one. -/
structure Single (n : Nat) (old : List Nat) (f : Form) (j v w : Nat) : Prop where
  back : f.back = n
  imm : f.imm = some n
  long : f.code.length = n+4
  small : ∀ x ∈ f.code, x < 256
  inside : j < n
  now : f.code[j]? = some v
  was : old[j]? = some w
  other : v ≠ w

theorem Single.sound {n j v w : Nat} {old : List Nat} {f : Form} (h : Single n old f j v w) : Sound f :=
  ⟨h.small,fun k e => by have := h.imm.symm.trans e; cases this; exact ⟨by have := h.inside; omega,by rw [h.long]⟩,by rw [h.long]; omega⟩

theorem initial_single {l : List Std.U8} {p : Nat} {f : Form} (h : ieForm (Apply.ahead l p 3) = some f) : ∃ v w, Single 3 (Apply.ahead l p 3) f 1 v w := by
  obtain ⟨rex,op,r,is,rexes,lt,cases_⟩ := Apply.ie_shape h (Apply.ahead_small l p 3)
  rw [is]
  rcases cases_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,_,rfl⟩
  · exact ⟨0xc7,0x8b,rfl,rfl,rfl,by intro x mem; rcases rexes with rfl | rfl <;> (simp at mem; omega),by decide,rfl,rfl,by decide⟩
  · exact ⟨0x81,0x03,rfl,rfl,rfl,by intro x mem; rcases rexes with rfl | rfl <;> (simp at mem; omega),by decide,rfl,rfl,by decide⟩
  · exact ⟨0x8d,0x03,rfl,rfl,rfl,by intro x mem; rcases rexes with rfl | rfl <;> (simp at mem; omega),by decide,rfl,rfl,by decide⟩

theorem address_single {l : List Std.U8} {p : Nat} {f : Form} (h : descForm (Apply.ahead l p 3) = some f) : ∃ w, Single 3 (Apply.ahead l p 3) f 1 0xc7 w ∧ w ≠ 0xc7 := by
  obtain ⟨rex,r,is,rexes,lt,rfl⟩ := Apply.desc_shape h (Apply.ahead_small l p 3)
  rw [is]
  exact ⟨0x8d,⟨rfl,rfl,rfl,by intro x mem; rcases rexes with rfl | rfl <;> (simp at mem; omega),by decide,rfl,rfl,by decide⟩,by decide⟩

theorem apx_single {l : List Std.U8} {p op : Nat} {f : Form} (ops : op ≠ 0xc7) (h : apxForm op (Apply.ahead l p 4) = some f) : Single 4 (Apply.ahead l p 4) f 2 0xc7 op := by
  obtain ⟨q,r,is,_,small,lt,rfl⟩ := Apply.apx_shape h (Apply.ahead_small l p 4)
  rw [is]
  have swap : ∀ q < 256, swapRex2 q < 256 := by decide +kernel
  have := swap q small
  exact ⟨rfl,rfl,rfl,by intro x mem; simp at mem; omega,by decide,rfl,rfl,ops.symm⟩

theorem evex_single {l : List Std.U8} {p : Nat} {f : Form} (h : evexForm (Apply.ahead l p 6) = some f) : ∃ w, Single 6 (Apply.ahead l p 6) f 4 0x81 w := by
  have all := Apply.ahead_small l p 6
  obtain ⟨p0,p1,p2,op,r,is,ops,_,_,_,lt,small,rfl⟩ := Apply.evex_shape h all
  rw [is] at all ⊢
  have mix : ∀ q < 256, 0xd4 ||| (q &&& 0x80) >>> 2 ||| ((q &&& 0x10) ^^^ 0x10) >>> 1 < 256 := by decide +kernel
  have m := mix p0 small
  have a := all p1 (by simp)
  have b := all p2 (by simp)
  exact ⟨op,rfl,rfl,rfl,by intro x mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega,by decide,rfl,rfl,by omega⟩

/-- The bytes that Bald left are those of the form, one of which is new. -/
theorem single_now {l : List Std.U8} {n j v w : Nat} {old : List Nat} {f : Form} {x : Int} (one : Single n old f j v w) (start : f.back ≤ i.off.val) (room : i.off.val+4 ≤ l.length)
    (is : t.val = Apply.replaced l f i.off.val x) (offset : r.offset = i.off.val) (filed : Filed c base t i.off.val f.back f.code.length) : c.number (base+r.offset-n+j) 1 = some v := by
  have code := filed.code
  have back := one.back
  have long := one.long
  rw [is,taken start (by omega) one.sound one.imm,← offset,back] at code
  refine GotChanged.byte_at code ?_
  have := one.inside
  rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega)]
  exact one.now

/-- **Initial exec becomes local exec.** -/
theorem initial_right {I : Bool} {x : Int} (site : Site s i base d r) (h : Apply.Local s i x) {f : Form} (back : i.addend = (-4)#i64) (type_ : i.rtype.val = 22 ∨ i.rtype.val = 44 ∨ i.rtype.val = 50)
    (form : Apply.formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Apply.Fresh s i f.back) (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .GotTpOffset = ok (.Ok false,t) ∧ t.val = Apply.replaced s.val f i.off.val x ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat),
      Filed c base t i.off.val f.back f.code.length → c.shared = false → c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+SystemLink.reduce .signed x) 0 = true →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = false ∧ a.descriptor = none := by
  obtain ⟨t,run,is⟩ := Apply.initial_exec I s i h back type_ form fresh after site.room start
  refine ⟨t,run,is,fun c file y from_ filed program owns => ?_⟩
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  have zero : r.addend+4 = 0 := by rw [site.addend,back]; rfl
  have room := site.room
  have key : ∀ {n j v w : Nat}, (ThreadRelax.loadForm d r).1 = n → (ThreadRelax.loadForm d r).2 = some f → Single n (Apply.ahead i.src.val i.rela.r_offset.val n) f j v w →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = false ∧ a.descriptor = none := by
    intro n j v w first second one
    have now := replaced (c := c) (base := base) (r := r) start (by have := one.long; have := one.back; omega) one.sound one.imm is site.offset filed h.fits
    refine ThreadRelax.initial_local (by rw [site.code]; exact type_) ?_ second now program (by rw [zero]; exact owns)
    rw [first]
    unfold ThreadRelax.kept
    rw [before_is site srcs,not_has (single_now one start room is site.offset filed) one.was one.other]
    simp
  rcases type_ with e | e | e
  · rw [e] at form
    obtain ⟨v,w,one⟩ := initial_single form
    exact key (by simp [ThreadRelax.loadForm,site.code,e]) (by simp only [ThreadRelax.loadForm,site.code,e,before_is site srcs]; exact form) one
  · rw [e] at form
    exact key (by simp [ThreadRelax.loadForm,site.code,e]) (by simp only [ThreadRelax.loadForm,site.code,e,before_is site srcs]; exact form) (apx_single (by decide) form)
  · rw [e] at form
    obtain ⟨w,one⟩ := evex_single form
    exact key (by simp [ThreadRelax.loadForm,site.code,e]) (by simp only [ThreadRelax.loadForm,site.code,e,before_is site srcs]; exact form) one

/-- What the claim reads where the address of a descriptor was, once it is a number. -/
theorem descriptor_form {x : Int} (site : Site s i base d r) (small : Apply.Small 32 (SystemLink.reduce .signed x)) {f : Form}
    (type_ : i.rtype.val = 34 ∨ i.rtype.val = 45) (form : Apply.formOf i.rtype.val i.src.val i.rela.r_offset.val = some f)
    (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (start : f.back ≤ i.off.val) (is : t.val = Apply.replaced s.val f i.off.val x) (filed : Filed c base t i.off.val f.back f.code.length) :
    ThreadRelax.kept c base d r (ThreadRelax.addressForm d r).1 = false ∧ ThreadRelax.loads c base d r (ThreadRelax.addressForm d r).1 = false ∧ (ThreadRelax.addressForm d r).2 = some f ∧
      ThreadRelax.Replaced c base r f (SystemLink.reduce .signed x) := by
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  have room := site.room
  have key : ∀ {n j w : Nat}, (ThreadRelax.addressForm d r).1 = n → (ThreadRelax.addressForm d r).2 = some f → n-2 = j → Single n (Apply.ahead i.src.val i.rela.r_offset.val n) f j 0xc7 w →
      ThreadRelax.kept c base d r (ThreadRelax.addressForm d r).1 = false ∧ ThreadRelax.loads c base d r (ThreadRelax.addressForm d r).1 = false ∧ (ThreadRelax.addressForm d r).2 = some f ∧
        ThreadRelax.Replaced c base r f (SystemLink.reduce .signed x) := by
    intro n j w first second at_ one
    have now := replaced (c := c) (base := base) (r := r) start (by have := one.long; have := one.back; omega) one.sound one.imm is site.offset filed small
    have there := single_now one start room is site.offset filed
    refine ⟨?_,?_,second,now⟩
    · rw [first]
      unfold ThreadRelax.kept
      rw [before_is site srcs,not_has there one.was one.other]
      simp
    · rw [first]
      unfold ThreadRelax.loads
      have inside := (List.getElem?_eq_some_iff.mp one.was).1
      rw [before_is site srcs,not_has (w := 0x8b) there (by rw [at_,List.getElem?_set_self inside]) (by decide)]
      simp
  rcases type_ with e | e
  · rw [e] at form
    obtain ⟨w,one,_⟩ := address_single form
    exact key (by simp [ThreadRelax.addressForm,site.code,e]) (by simp only [ThreadRelax.addressForm,site.code,e,before_is site srcs]; exact form) rfl one
  · rw [e] at form
    exact key (by simp [ThreadRelax.addressForm,site.code,e]) (by simp only [ThreadRelax.addressForm,site.code,e,before_is site srcs]; exact form) rfl (apx_single (by decide) form)

/-- **The address of a descriptor becomes the distance.** -/
theorem descriptor_right {I : Bool} {x : Int} (site : Site s i base d r) (h : Apply.Local s i x) {f : Form} (back : i.addend = (-4)#i64) (exec : tls.shared_initial_exec i = ok false)
    (type_ : i.rtype.val = 34 ∨ i.rtype.val = 45) (form : Apply.formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Apply.Fresh s i f.back)
    (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .Descriptor = ok (.Ok false,t) ∧ t.val = Apply.replaced s.val f i.off.val x ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat),
      Filed c base t i.off.val f.back f.code.length → c.shared = false → c.label (c.link.key file r.symbol) ≠ Case.moduleBase →
      c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+SystemLink.reduce .signed x) 0 = true →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = false ∧ a.descriptor = some false := by
  obtain ⟨t,run,is⟩ := Apply.descriptor I s i h exec type_ form fresh after site.room start
  refine ⟨t,run,is,fun c file y from_ filed program named owns => ?_⟩
  obtain ⟨changed,load,second,now⟩ := descriptor_form site h.fits type_ form after start is filed
  exact ThreadRelax.descriptor_local (by rw [site.code]; exact type_) changed load second now program named (by rw [show r.addend+4 = 0 by rw [site.addend,back]; rfl]; exact owns)

/-- **The descriptor of the whole block** goes the same way, and later offsets count from where the number leads. -/
theorem descriptor_base_right {I : Bool} {x : Int} (site : Site s i base d r) (h : Apply.Local s i x) {f : Form} (exec : tls.shared_initial_exec i = ok false)
    (type_ : i.rtype.val = 34 ∨ i.rtype.val = 45) (form : Apply.formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Apply.Fresh s i f.back)
    (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .Descriptor = ok (.Ok false,t) ∧ t.val = Apply.replaced s.val f i.off.val x ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat),
      Filed c base t i.off.val f.back f.code.length → c.shared = false → c.label (c.link.key file r.symbol) = Case.moduleBase →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = false ∧ a.descriptor = some false ∧
        a.start = some (((c.block.2 : Int)+SystemLink.reduce .signed x) % 2^64).toNat := by
  obtain ⟨t,run,is⟩ := Apply.descriptor I s i h exec type_ form fresh after site.room start
  refine ⟨t,run,is,fun c file y from_ filed program whole => ?_⟩
  obtain ⟨changed,load,second,now⟩ := descriptor_form site h.fits type_ form after start is filed
  exact ThreadRelax.descriptor_base (by rw [site.code]; exact type_) changed load second now program whole

/-- **The call of a descriptor that is gone becomes a `nop`.** -/
theorem descriptor_call_right {I : Bool} (site : Site s i base d r) (gone : i.layout.shared = false ∨ i.layout.shared = true ∧ tls.shared_initial_exec i = ok true) (wide : i.obj.elf32 = false) (type_ : i.rtype.val = 35)
    (call : ThreadRelax.input d r.offset 2 = [0xff,0x10]) :
    ∃ t, tls.apply I s i .DescriptorCall = ok (.Ok false,t) ∧ t.val = s.val.setSlice! i.off.val (Apply.codes [0x66,0x90]) ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat),
      Filed c base t i.off.val 0 2 → ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset,2) ∧ a.joined = false ∧ a.descriptor = some false := by
  have room := site.room
  obtain ⟨t,run,is⟩ := Apply.descriptor_call I s i gone wide (by omega)
  refine ⟨t,run,is,fun c file y from_ filed => ?_⟩
  have code := filed.code
  have cut : ((s.val.setSlice! i.off.val (Apply.codes [0x66,0x90])).drop i.off.val).take 2 = Apply.codes [0x66,0x90] :=
    GotWritten.put_there (x := Apply.codes [0x66,0x90]) (by simp [Apply.codes]; omega)
  rw [is,Nat.sub_zero,Nat.sub_zero,cut,codes_val (by decide),← site.offset] at code
  have now := code.has 0 [0x66,0x90] (by decide) (by decide)
  rw [Nat.add_zero] at now
  exact ThreadRelax.descriptor_nop (by rw [site.code]; exact type_) (by rw [not_has (k := 0) (v := 0x66) (w := 0xff) (GotChanged.byte_at code (k := 0) rfl) rfl (by decide)]) call now

/-! ## Local dynamic -/

/-- A form without a field, whose bytes the file has. -/
theorem whole_there {l : List Std.U8} {f : Form} (far : f.back ≤ i.off.val) (room : i.off.val-f.back+f.code.length ≤ l.length) (small : ∀ x ∈ f.code, x < 256) (some_ : 0 < f.code.length)
    (imm : f.imm = none) (is : t.val = l.setSlice! (i.off.val-f.back) (Apply.codes f.code)) (offset : r.offset = i.off.val) (filed : Filed c base t i.off.val f.back f.code.length) :
    Code c (base+r.offset-f.back) f.code ∧ ThreadRelax.Replaced c base r f 0 := by
  have code := filed.code
  have size : (Apply.codes f.code).length = f.code.length := by simp [Apply.codes]
  have cut := GotWritten.put_there (l := l) (k := i.off.val-f.back) (x := Apply.codes f.code) (by rw [size]; exact room)
  rw [size] at cut
  rw [is,cut,codes_val small,← offset] at code
  refine ⟨code,by rw [offset]; exact far,?_,?_⟩
  · have := GotChanged.still_at code 0 f.code.length some_ (by omega)
    simpa using this
  · rw [imm]
    refine ⟨?_,rfl⟩
    have := code.has 0 f.code some_ (by omega)
    rw [Nat.add_zero] at this
    rw [this]; simp

/-- **Local dynamic becomes local exec**, in GNU mode: later offsets count from the thread pointer. -/
theorem module_right {I : Bool} (site : Site s i base d r) (static : i.layout.shared = false) (wide : i.obj.elf32 = false) (gnu : i.layout.lld = false) (type_ : i.rtype.val = 20) {f : Form} {k : Callee}
    (form : subForm 0 (Apply.ahead i.src.val i.rela.r_offset.val 3) (Apply.next i.src.val (i.rela.r_offset.val+4) 15) = some (f,k))
    (inside : i.rela.r_offset.val+k.delta+4 ≤ i.src.val.length) (big : Apply.Roomy s) (room : i.off.val+f.code.length ≤ s.val.length+3) :
    ∃ t, tls.apply I s i .LocalDynamic = ok (.Ok true,t) ∧ t.val = s.val.setSlice! (i.off.val-3) (Apply.codes f.code) ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat),
      Filed c base t i.off.val 3 f.code.length → ThreadRelax.Calls c file r y k → c.shared = false →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = true ∧ a.descriptor = none ∧ a.start = some c.block.2 := by
  obtain ⟨⟨three,has1,has2,has3⟩,_,shapes⟩ := Apply.ld_shape form
  have same := site.same
  have offs := site.offset
  have after : i.rela.r_offset.val+4 ≤ i.src.val.length := by omega
  have start : 3 ≤ i.off.val := by omega
  obtain ⟨t,run,is⟩ := Apply.local_dynamic I s i static wide (.inr ⟨gnu,rfl⟩) form inside start big room
  refine ⟨t,run,is,fun c file y from_ filed calls program => ?_⟩
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  have facts : f.back = 3 ∧ f.imm = none ∧ (∀ x ∈ f.code, x < 256) ∧ 0 < f.code.length ∧ ∃ v, f.code[1]? = some v ∧ v ≠ 0x8d := by
    rcases shapes with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨rfl,rfl,by decide,by decide,_,rfl,by decide⟩
  obtain ⟨back,imm,small,some_,v,second,other⟩ := facts
  obtain ⟨code,now⟩ := whole_there (c := c) (base := base) (r := r) (l := s.val) (by omega) (by omega) small some_ imm (by rw [back]; exact is) offs (by rw [back]; exact filed)
  have changed : ThreadRelax.kept c base d r 3 = false := by
    unfold ThreadRelax.kept
    rw [before_is site srcs]
    have there := GotChanged.byte_at code second
    rw [back] at there
    rw [not_has (w := 0x8d) there (by rw [Apply.ahead_at _ _ 3 1 three (by decide),show i.rela.r_offset.val-3+1 = i.rela.r_offset.val-2 by omega,has2]; rfl) other]
    simp
  by_cases large : largeCall (Apply.next i.src.val (i.rela.r_offset.val+4) 15) = true
  case neg =>
    refine ThreadRelax.module_local (n := 0) (by rw [site.code]; exact type_) changed program ?_ calls now
    rw [before_is site srcs,after_is site after]
    unfold subForm at form
    dsimp only at form
    split at form
    · cases form
    · simpa [large] using form
  -- In the large code model Bald subtracts zero, which GNU ld and the first form don't.
  rw [ThreadRelax.access_module (by rw [site.code]; exact type_),changed,before_is site srcs,after_is site after]
  have lea : Apply.ahead i.src.val i.rela.r_offset.val 3 = [0x48,0x8d,0x3d] := by
    apply List.ext_getElem?
    intro j
    by_cases lt : j < 3
    · rw [Apply.ahead_at _ _ 3 j three lt]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [Nat.add_zero,has1]; rfl
      · rw [show i.rela.r_offset.val-3+1 = i.rela.r_offset.val-2 by omega,has2]; rfl
      · rw [show i.rela.r_offset.val-3+2 = i.rela.r_offset.val-1 by omega,has3]; rfl
    · have long : (Apply.ahead i.src.val i.rela.r_offset.val 3).length ≤ 3 := by unfold Apply.ahead; split <;> simp
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]
  have first : ∀ g, ThreadRelax.value c base r ⟨3,[0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]++loadTP,none⟩ = some g → False := by
    intro g h
    have zero : f.code[0]? = some 0x64 := by
      unfold subForm at form
      dsimp only at form
      split at form
      · cases form
      · cases form
        rfl
    have there := GotChanged.byte_at code zero
    rw [back] at there
    unfold ThreadRelax.value at h
    dsimp only at h
    rw [not_has (w := 0x66) there rfl (by decide)] at h
    simp only [guard,Bool.false_eq_true,ite_false] at h
    split at h <;> cases h
  have one : ldForm [0x48,0x8d,0x3d] (Apply.next i.src.val (i.rela.r_offset.val+4) 15) = some (⟨3,[0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]++loadTP,none⟩,largeCallee) := by
    generalize Apply.next i.src.val (i.rela.r_offset.val+4) 15 = l at large
    unfold largeCall at large
    split at large
    · next rex m _ => unfold ldForm; simp [largeCall,large]
    · cases large
  have none_ : ThreadRelax.value c base r ⟨3,[0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]++loadTP,none⟩ = none := by
    cases e : ThreadRelax.value c base r ⟨3,[0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]++loadTP,none⟩ with
    | none => rfl
    | some g => exact (first g e).elim
  rw [lea] at form ⊢
  simp only [Bool.false_eq_true,ite_false,program,guard,Bool.not_false,ite_true,Option.bind_some,List.findSome?_cons,one,none_,Option.bind_none,form,now.value,calls.called]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Through a word of the GOT -/

/-- A field with the distance to an address leads there. -/
theorem leads_to {a : Nat} {n g : Int} (is : c.displacement a 4 = some n) (same : n % 2^64 = (g-4-a) % 2^64) (low : 0 ≤ g) (high : g < 2^64) : c.leads a = some g.toNat := by
  unfold Case.leads
  rw [is,Option.map_some]
  congr 1
  omega

theorem slot_distance {g p : Int} {a b : Nat} (near : p % 2^64 = (a : Int) % 2^64) (le : b ≤ a) : (g-p-(16-b : Int)) % 2^64 = (g-4-((a-b+12 : Nat) : Int)) % 2^64 := by omega

theorem general_load {before4 before3 behind : List Nat} {f : Form} {k : Callee} (h : (gdForm before4 behind).or (gdForm before3 behind) = some (f,k)) :
    Sound (ThreadRelax.loading f) ∧ (ThreadRelax.loading f).code.length = f.code.length ∧ (ThreadRelax.loading f).code[10]? = some 0x03 ∧ (f.code.take 12)[10]? = some 0x8d ∧
      (ThreadRelax.loading f).code.take 4 = [0x64,0x48,0x8b,0x04] := by
  have one : ∀ b, ∀ f k, gdForm b behind = some (f,k) → Sound (ThreadRelax.loading f) ∧ (ThreadRelax.loading f).code.length = f.code.length ∧
      (ThreadRelax.loading f).code[10]? = some 0x03 ∧ (f.code.take 12)[10]? = some 0x8d ∧ (ThreadRelax.loading f).code.take 4 = [0x64,0x48,0x8b,0x04] := by
    intro b f k h
    unfold gdForm at h
    dsimp only at h
    have small : Sound (ThreadRelax.loading ⟨4,loadTP++addOffset,some 12⟩) := ⟨by decide,by intro k e; cases e; decide,by decide⟩
    have large : Sound (ThreadRelax.loading ⟨3,loadTP++addOffset++[0x66,0x0f,0x1f,0x44,0,0],some 12⟩) := ⟨by decide,by intro k e; cases e; decide,by decide⟩
    split at h
    · cases h; exact ⟨small,rfl,rfl,rfl,rfl⟩
    split at h
    · cases h; exact ⟨small,rfl,rfl,rfl,rfl⟩
    split at h
    · cases h; exact ⟨large,rfl,rfl,rfl,rfl⟩
    · cases h
  cases e : gdForm before4 behind with
  | none => rw [e,Option.none_or] at h; exact one _ _ _ h
  | some x => rw [e,Option.some_or] at h; cases h; exact one _ _ _ e

/-- **General dynamic becomes initial exec**, for a variable of a library. `g` is the address of the word with its distance. -/
theorem general_slot_right {I : Bool} {g : Int} (site : Site s i base d r) (through : Apply.Slotwise i) (entry : Apply.Holds i .RelaxedTpOff g) (wide : i.obj.elf32 = false) (type_ : i.rtype.val = 19)
    {f : Form} {k : Callee} (form : (gdForm (Apply.ahead i.src.val i.rela.r_offset.val 4) (Apply.next i.src.val (i.rela.r_offset.val+4) 15)).or
      (gdForm (Apply.ahead i.src.val i.rela.r_offset.val 3) (Apply.next i.src.val (i.rela.r_offset.val+4) 15)) = some (f,k))
    (inside : i.rela.r_offset.val+12 ≤ i.src.val.length) (room : i.off.val+f.code.length ≤ s.val.length+f.back) (start : f.back ≤ i.off.val)
    (fits : Apply.Small 32 (SystemLink.reduce .signed (g-i.place.val-(16-f.back : Int)))) (low : 0 ≤ g) (high : g < 2^64) :
    ∃ t, tls.apply I s i .GeneralDynamic = ok (.Ok true,t) ∧ t.val = Apply.replaced s.val (ThreadRelax.loading f) i.off.val (g-i.place.val-(16-f.back : Int)) ∧
      ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat), Filed c base t i.off.val f.back f.code.length → ThreadRelax.Calls c file r y k →
      c.initial g.toNat (c.link.key file r.symbol) 0 = true →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.code.length) ∧ a.joined = true ∧ a.descriptor = none := by
  obtain ⟨t,run,is⟩ := Apply.general_dynamic_slot I s i through entry wide form inside room start fits
  change t.val = Apply.replaced s.val (ThreadRelax.loading f) i.off.val (g-i.place.val-(16-f.back : Int)) at is
  refine ⟨t,run,is,fun c file y from_ filed calls ok_ => ?_⟩
  obtain ⟨_,imm,backs,_⟩ := general_shape form
  obtain ⟨sound,long,new,old_,first⟩ := general_load form
  have imm' : (ThreadRelax.loading f).imm = some 12 := imm
  have filed' : Filed c base t i.off.val (ThreadRelax.loading f).back (ThreadRelax.loading f).code.length := by rw [long]; exact filed
  have start' : (ThreadRelax.loading f).back ≤ i.off.val := start
  have back_ : (ThreadRelax.loading f).back = f.back := rfl
  have now := replaced (c := c) (base := base) (r := r) start' (by rw [long,back_]; omega) sound imm' is site.offset filed' fits
  have offs : r.offset = i.off.val := site.offset
  have same := site.same
  have size := site.size
  have twelve := sound.field 12 imm'
  have code := filed'.code
  rw [is,taken start' (by rw [long,back_]; omega) sound imm',← offs,back_] at code
  have at_ : ∀ j < 12, ((ThreadRelax.loading f).code.take 12++four (CoreLink.Patch.word 4 (g-i.place.val-(16-f.back : Int)))++(ThreadRelax.loading f).code.drop (12+4))[j]? = (ThreadRelax.loading f).code[j]? := by
    intro j lt
    rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega)]
  obtain ⟨two,lea⟩ := general_lea form (by omega)
  have other : ThreadRelax.value c base r f = none := by
    unfold ThreadRelax.value
    rw [imm]
    dsimp only
    rw [not_has (GotChanged.byte_at code (by rw [at_ 10 (by decide)]; exact new)) old_ (by decide)]
    simp [guard]
  have there : c.leads (base+r.offset-f.back+12) = some g.toNat := by
    have number := now.code
    rw [imm'] at number
    refine leads_to number.2.2 ?_ low high
    rw [GotWritten.near,site.place.val]
    exact slot_distance GotWritten.near (by omega)
  refine ThreadRelax.general_initial (by rw [site.code]; exact type_) ?_ (by rw [before_is site (by omega),before_is site (by omega),after_is site (by omega)]; exact form) calls other now there ok_
  refine general_changed site start (by omega) backs (by rw [← offs]; exact code) (fun j lt => ?_) two lea
  rw [at_ j (by omega),← first,List.getElem?_take_of_lt lt]

theorem address_distance {g p : Int} {a : Nat} (near : p % 2^64 = (a : Int) % 2^64) : (g-4-p) % 2^64 = (g-4-(a : Int)) % 2^64 := by omega

/-- What the changed section has where the address of a descriptor was: the same instruction, but a load. -/
theorem laid_load {l : List Std.U8} {old v : List Std.U8} {off n : Nat} (two : 2 ≤ n) (far : n ≤ off) (room : off+4 ≤ l.length) (four : v.length = 4) (was : (l.drop (off-n)).take n = old)
    (is : t.val = (l.setSlice! (off-2) (Apply.codes [0x8b])).setSlice! off v) : (t.val.drop (off-n)).take (n+4) = old.set (n-2) (Apply.byte 0x8b)++v := by
  have size : old.length = n := by rw [← was]; simp; omega
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  case isFalse => rw [List.getElem?_eq_none (by simp [size,four]; omega)]
  next lt =>
  rw [List.getElem?_drop,is,Apply.edited,Apply.edited,Apply.edited_length,four]
  by_cases late : n ≤ j
  · rw [ite_eq_left ⟨by omega,by omega,by omega⟩,List.getElem?_append_right (by simp [size]; omega)]
    simp only [List.length_set,size]
    congr 1; omega
  · rw [ite_eq_right (by omega),List.getElem?_append_left (by simp [size]; omega)]
    by_cases op : j = n-2
    · subst op
      rw [ite_eq_left ⟨by omega,by simp [Apply.codes]; omega,by omega⟩,List.getElem?_set_self (by omega),show off-n+(n-2)-(off-2) = 0 by omega]; rfl
    · rw [ite_eq_right (by simp [Apply.codes]; omega),List.getElem?_set_ne (by omega),← was,List.getElem?_take_of_lt (by omega),List.getElem?_drop]

/-- **The address of a descriptor becomes a load from the GOT**, for a variable of a library. -/
theorem descriptor_slot_right {I : Bool} {g : Int} (site : Site s i base d r) (through : Apply.Slotwise i) (entry : Apply.Holds i .RelaxedTpOff g) (back : i.addend = (-4)#i64)
    (type_ : i.rtype.val = 34 ∨ i.rtype.val = 45) {f : Form} (form : Apply.formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Apply.Fresh s i f.back)
    (wide : i.obj.elf32 = false)
    (after : i.rela.r_offset.val+4 ≤ i.src.val.length) (fits : Apply.Small 32 (SystemLink.reduce .signed (g-4-i.place.val))) (low : 0 ≤ g) (high : g < 2^64) :
    ∃ t, tls.apply I s i .Descriptor = ok (.Ok false,t) ∧ ∀ (c : Case) (file : Nat) (y : Option Reloc) (from_ : Option Nat), Filed c base t i.off.val f.back (f.back+4) →
      c.label (c.link.key file r.symbol) ≠ Case.moduleBase → c.initial g.toNat (c.link.key file r.symbol) 0 = true →
      ∃ a, c.access base file d r y from_ = some a ∧ a.ok = true ∧ a.change = (r.offset-f.back,f.back+4) ∧ a.joined = false ∧ a.descriptor = some false := by
  have room := site.room
  have offs : r.offset = i.off.val := site.offset
  have same := site.same
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  have zero : r.addend+4 = 0 := by rw [site.addend,back]; rfl
  -- Both forms start with bytes of the input, and have the opcode of `lea` two bytes before the field.
  have shape : (f.back = 3 ∨ f.back = 4) ∧ (ThreadRelax.addressForm d r).1 = f.back ∧ (Apply.ahead i.src.val i.rela.r_offset.val f.back)[f.back-2]? = some 0x8d ∧ f.back ≤ i.rela.r_offset.val := by
    have far : ∀ {n j v : Nat}, (Apply.ahead i.src.val i.rela.r_offset.val n)[j]? = some v → n ≤ i.rela.r_offset.val := by
      intro n j v h
      by_contra no
      unfold Apply.ahead at h; rw [ite_eq_right no] at h; cases h
    rcases type_ with e | e
    · rw [e] at form
      obtain ⟨p,q,is,_,_,rfl⟩ := Apply.desc_shape form (Apply.ahead_small _ _ 3)
      have at_ : (Apply.ahead i.src.val i.rela.r_offset.val 3)[1]? = some 0x8d := by rw [is]; rfl
      exact ⟨.inl rfl,by simp [ThreadRelax.addressForm,site.code,e],at_,far at_⟩
    · rw [e] at form
      obtain ⟨p,q,is,_,_,_,rfl⟩ := Apply.apx_shape form (Apply.ahead_small _ _ 4)
      have at_ : (Apply.ahead i.src.val i.rela.r_offset.val 4)[2]? = some 0x8d := by rw [is]; rfl
      exact ⟨.inr rfl,by simp [ThreadRelax.addressForm,site.code,e],at_,far at_⟩
  obtain ⟨backs,bytes_,op,far⟩ := shape
  have scan : bald_reloc_scan.tlsdesc_relaxable i.src i.rela.r_offset (i.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) i.obj.elf32 = ok true := by
    have same : (i.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) ↔ i.rtype.val = 45 := by
      rw [UScalar.eq_equiv]; simp [bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC]
    have := Apply.descriptor_scan type_ form after
    rw [wide]
    simpa only [same] using this
  obtain ⟨t,run,is⟩ := Apply.descriptor_slot I s i through entry scan (by omega) room fits
  refine ⟨t,run,fun c file y from_ filed named ok_ => ?_⟩
  have code := filed.code
  have was : ((s.val.drop (i.off.val-f.back)).take f.back).map (·.val) = Apply.ahead i.src.val i.rela.r_offset.val f.back := by
    unfold Apply.ahead
    rw [ite_eq_left far]
    congr 1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take,List.getElem?_take]
    split
    · next lt =>
      rw [List.getElem?_drop,List.getElem?_drop,show i.off.val-f.back+j = i.off.val-(f.back-j) by omega,show i.rela.r_offset.val-f.back+j = i.rela.r_offset.val-(f.back-j) by omega]
      exact fresh _ (by omega) (by omega)
    · rfl
  rw [laid_load (by omega) (by omega) room (Apply.little_length ..) rfl is,List.map_append,GotWritten.four_codes,List.map_set,was,show (Apply.byte 0x8b).val = 0x8b from rfl,← offs] at code
  have size : (Apply.ahead i.src.val i.rela.r_offset.val f.back).length = f.back := by rw [← was]; simp; omega
  have op_ : c.number (base+r.offset-f.back+(f.back-2)) 1 = some 0x8b := by
    refine GotChanged.byte_at code ?_
    rw [List.getElem?_append_left (by simp [size]; omega),List.getElem?_set_self (by omega)]
  have holds := GotChanged.holds_at (y := SystemLink.reduce .signed (g-4-i.place.val)) code (k := f.back) (by simp [size,GotChanged.length_four]) (by
    rw [List.drop_left' (by simp [size]),List.take_of_length_le (by simp [GotChanged.length_four]),GotWritten.word_near])
  rw [show base+r.offset-f.back+f.back = base+r.offset by omega] at holds
  have there : c.leads (base+r.offset) = some g.toNat := by
    refine leads_to (n := SystemLink.reduce .signed (g-4-i.place.val)) ?_ ?_ low high
    · unfold Case.displacement
      rw [holds.number,Option.map_some,FieldMeans.signed_back (w := 4) (by omega) fits.1 fits.2]
    · rw [GotWritten.near,site.place.val]
      exact address_distance GotWritten.near
  have out := ThreadRelax.descriptor_initial (c := c) (base := base) (file := file) (d := d) (r := r) (next := y) (from_ := from_) (by rw [site.code]; exact type_) ?_ ?_ named there
    (by rw [zero]; exact ok_)
  · rwa [bytes_] at out
  · rw [bytes_]
    unfold ThreadRelax.kept
    rw [before_is site srcs,not_has op_ op (by decide)]
    simp
  · rw [bytes_]
    unfold ThreadRelax.loads
    rw [before_is site srcs,holds.still]
    have has := code.has 0 ((Apply.ahead i.src.val i.rela.r_offset.val f.back).set (f.back-2) 0x8b) (by simp [size]; omega) (by simp)
    rw [Nat.add_zero] at has
    rw [has]
    simp
    omega

#print axioms descriptor_slot_right
#print axioms general_slot_right
#print axioms descriptor_call_right
#print axioms module_right
#print axioms initial_right
#print axioms descriptor_right
#print axioms descriptor_base_right
end ThreadWritten
