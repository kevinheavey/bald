import LinkReferenceRiscVOutput

/-! Recover the effective address of an instruction rebased to x0 or
gp. The gp case assumes that the ABI register holds the address of
the live __global_pointer$ definition. -/
namespace LinkReference.RiscV
open LinkObjects LinkPlan LinkLayout Arch Relr.Elf

/-- No incoming address operand resolves into the four bytes of
a rebased low. This includes later users in a multi-instruction group. -/
theorem no_incoming {j rs hi lows off t d} (ok : consumers j rs hi = some lows)
    (low : off ∈ lows) (mem : t ∈ incoming j rs) (resolved : t.winner j = some d)
    (same : d.sectionId = hi.owner) :
    let x : Int := ↑d.value + if t.code == 41 then 0 else t.addend
    x < ↑off ∨ ↑off + 4 ≤ x := by
  have all := (Option.filter_eq_some_iff.mp ok).2
  have excluded := List.all_eq_true.mp all off low
  simp only [alternateEntry,Bool.not_eq_true',Bool.or_eq_false_iff] at excluded
  have operand := List.any_eq_false.mp excluded.2 t mem
  by_cases got : t.code = 41 <;> simp [resolved,same,got] at operand ⊢
  all_goals omega

/-- Every relocation operand denoting a byte of a rebased low is
accounted for by a CFA advance in the retained frame contribution. -/
theorem incoming_advance {j rs hi lows off r t d} (ok : consumers j rs hi = some lows)
    (low : off ∈ lows) (row : r ∈ rs) (term : t ∈ r.terms) (resolved : t.winner j = some d)
    (same : d.sectionId = hi.owner)
    (inside : let x : Int := ↑d.value + if t.code == 41 then 0 else t.addend
              ↑off ≤ x ∧ x < ↑off + 4) : frameAdvance j r := by
  apply Classical.byContradiction
  intro h
  have mem : t ∈ incoming j rs :=
    List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨row, by simp [h]⟩, term⟩
  have sep := no_incoming ok low mem resolved same
  dsimp only at inside sep
  omega

/-- Changing only the upper instruction's destination cannot change
either register read by an accepted store. The decoded base is sp
in both the ordinary and compressed encodings. -/
theorem stack_operands {j rs hi off inst} (ok : independent j rs hi off inst)
    (before after : Nat → Nat)
    (same : ∀ r, r ≠ hi.original / 128 % 32 → before r = after r) :
    alternateEntry j rs hi.owner off = false ∧ before 2 = after 2 ∧
      ((inst % 128 = 0x23 ∧ inst / 32768 % 32 = 2 ∧
         (inst / 4096 % 8 = 2 ∨ inst / 4096 % 8 = 3) ∧
         before (inst / 1048576 % 32) = after (inst / 1048576 % 32)) ∨
       (hi.flags % 2 = 1 ∧ inst % 4 = 2 ∧ (inst / 8192 % 8 = 6 ∨ inst / 8192 % 8 = 7) ∧
         before (inst / 4 % 32) = after (inst / 4 % 32))) := by
  simp only [independent,stackSave,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨sp,fields⟩,entry⟩ := ok
  refine ⟨entry,same 2 (Ne.symm sp),?_⟩
  rcases fields with ⟨⟨⟨op,base⟩,size⟩,src⟩|⟨⟨⟨flag,op⟩,size⟩,src⟩
  · exact .inl ⟨op,base,size,same _ src⟩
  exact .inr ⟨flag,op,size,same _ src⟩

/-- The same integer operation can run before and after dropping
the upper. Both decoded inputs agree, the destination is distinct
from the high register, and neither operation overwrites gp. -/
theorem arithmetic_operands {compressed rd inst}
    (ok : Arithmetic.independent compressed rd inst) (before after : Nat → Nat)
    (same : ∀ r, r ≠ rd → before r = after r) :
    ∃ r, Arithmetic.decode compressed inst = some r ∧ r.dest ≠ rd ∧ r.dest ≠ 3 ∧
      before r.left = after r.left ∧ before r.right = after r.right := by
  cases dec : Arithmetic.decode compressed inst with
  | none => simp [Arithmetic.independent,dec] at ok
  | some r =>
    simp [Arithmetic.independent,dec] at ok
    obtain ⟨⟨⟨⟨_,gp⟩,dest⟩,left⟩,right⟩ := ok
    exact ⟨r,rfl,dest,gp,same _ left,same _ right⟩

def signed12 (x : Nat) : Int := if x < 2048 then ↑x else ↑x - 4096

def offset12 (store : Bool) (w : Nat) : Int :=
  signed12 (if store then storeImmediate w else w / 1048576)

def preserved (store : Bool) (inst w : Nat) :=
  if store then w % 128 = inst % 128 ∧ w / 4096 % 8 = inst / 4096 % 8 ∧
    w / 1048576 % 32 = inst / 1048576 % 32
  else w % 32768 = inst % 32768

private theorem offset_exact {delta : Int} (range : -2048 ≤ delta ∧ delta < 2048) :
    signed12 (delta % 4096).toNat = delta := by
  unfold signed12
  split <;> omega

private theorem new_base (inst reg : Nat) (bound : reg < 32) :
    let x := inst / 1048576 * 1048576 + reg * 32768 + inst % 32768
    x / 32768 % 32 = reg ∧ x % 32768 = inst % 32768 ∧
    x / 1048576 = inst / 1048576 := by
  dsimp only
  omega

private theorem extract {x y : Nat} (a b n m : Nat)
    (h : x / a % (b*n*m) = y / a % (b*n*m)) :
    x / (a*b) % n = y / (a*b) % n := by
  have e := congrArg (fun z => z % (b*n) / b) h
  simpa only [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul] using e

private theorem field_read {x w : Nat} {store : Bool} {delta : Int}
    (range : -2048 ≤ delta ∧ delta < 2048) (ok : lower x store delta = .ok w) :
    w < 2^32 ∧ preserved store x w ∧ w / 32768 % 32 = x / 32768 % 32 ∧
      offset12 store w = delta := by
  cases store
  · simp only [lower,Bool.false_eq_true,ite_false] at ok
    obtain ⟨_,_,done⟩ := bind_read ok
    cases done
    have bits : (x % 1048576 + (delta % 4096).toNat * 1048576) / 1048576 =
        (delta % 4096).toNat := by omega
    refine ⟨by omega,?_,by omega,?_⟩
    · simp only [preserved,Bool.false_eq_true,ite_false]
      omega
    · simp only [offset12,Bool.false_eq_true,ite_false,bits]
      exact offset_exact range
  · simp only [lower,ite_true] at ok
    obtain ⟨_,_,done⟩ := bind_read ok
    cases done
    obtain ⟨fits,code,body,bits⟩ := store_read x delta
    refine ⟨fits,?_,extract 4096 8 32 32 body,?_⟩
    · exact ⟨code,extract 4096 1 8 1024 body,extract 4096 256 32 1 body⟩
    · simp only [offset12,ite_true,bits]
      exact offset_exact range

theorem rebased_read {inst store reg delta w}
    (ok : rebased inst store reg delta = .ok w) :
    w < 2^32 ∧ preserved store inst w ∧ w / 32768 % 32 = reg ∧ offset12 store w = delta := by
  obtain ⟨_,limits,low⟩ := bind_read ok
  have range := checked limits
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at range
  obtain ⟨fits,bits,base,value⟩ := field_read range.2 low
  obtain ⟨x,y,z⟩ := new_base inst reg (by omega)
  refine ⟨fits,?_,base.trans x,value⟩
  cases store
  · exact Eq.trans bits y
  · simp only [preserved,ite_true] at bits ⊢
    refine ⟨bits.1.trans ?_,bits.2.1.trans ?_,bits.2.2.trans (congrArg (· % 32) z)⟩
    · have eq := congrArg (fun t => t % 128) y
      rw [Nat.mod_mod_of_dvd _ (show 128 ∣ 32768 by decide),
        Nat.mod_mod_of_dvd _ (show 128 ∣ 32768 by decide)] at eq
      exact eq
    · have eq := congrArg (fun t => t / 4096) (show _ % (4096*8) = inst % (4096*8) from y)
      rw [Nat.mod_mul_right_div_self _ 4096 8,Nat.mod_mul_right_div_self _ 4096 8] at eq
      exact eq

def Based (j : Job) (l : Layout) (allow : Bool) (reg : Nat) (delta dest : Int) :=
  (reg = 0 ∧ delta % modulus = dest % modulus) ∨
  (reg = 3 ∧ allow = true ∧ ∃ a, gpAddress j l = some a ∧
    (↑a + delta) % modulus = dest % modulus)

private theorem signed_mod (x : Int) : signed64 x % modulus = x % modulus := by
  unfold signed64 modulus
  split <;> omega

theorem choice_exact {allow j l dest reg delta}
    (ok : baseChoice allow j l dest = some (reg,delta)) : Based j l allow reg delta dest := by
  unfold baseChoice at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact .inl ⟨rfl,signed_mod _⟩
  cases allow
  · simp [guard,failure] at ok
  cases defn : gpAddress j l with
  | none => simp [defn,guard] at ok
  | some a =>
    simp [defn,guard] at ok
    split at ok <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ok
    refine .inr ⟨rfl,rfl,a,defn,?_⟩
    rw [Int.add_emod,signed_mod,← Int.add_emod,show (a : Int) + (dest - a) = dest by omega]

def Access (j : Job) (l : Layout) (r : Fixup) (t : Term) (gp : Bool) (w : Nat) :=
  preserved (isStore r.code) r.original w ∧
  Based j l gp (w / 32768 % 32) (offset12 (isStore r.code) w) (t.destination j l)

theorem relative_read {j l r t gp w} (ok : relative j l r t gp = .ok w) :
    w < 2^32 ∧ Access j l r t gp w := by
  unfold relative at ok
  cases choice : baseChoice gp j l (t.destination j l) with
  | none =>
    rw [choice] at ok
    cases ok
  | some pair =>
    obtain ⟨reg,delta⟩ := pair
    rw [choice] at ok
    obtain ⟨fits,bits,base,offset⟩ := rebased_read ok
    refine ⟨fits,bits,?_⟩
    rw [base,offset]
    exact choice_exact choice

def LiResult (r : Fixup) (x : Int) (w : Nat) : Prop :=
  w % 4 = 1 ∧ w / 8192 = 2 ∧ w / 128 % 32 = r.original / 128 % 32 ∧ liValue w = x

theorem immediate16_read {r x w} (ok : immediate16 r x = .ok w) :
    w < 2^16 ∧ LiResult r x w := by
  obtain ⟨_,limits,done⟩ := bind_read ok
  cases done
  have range := checked limits
  simp only [Bool.and_eq_true,fitsLi,decide_eq_true_eq] at range
  unfold LiResult liValue
  dsimp only
  split <;> omega

private theorem immediate_site {align j rs r t gp ws}
    (enc : encode align j rs r = .ok ws)
    (kind : r.code = 24 ∨ r.code = 25 ∨ r.code = 27 ∨ r.code = 28)
    (base : r.relativeTo = some (t,gp)) (small : r.width = 2) :
    ∃ w, immediate16 r (signed64 (t.destination j)) = .ok w ∧ half r.owner r.offset w = ws := by
  rcases kind with h | h | h | h <;> simp [encode,h,arithmetic,base,small] at enc
  all_goals
    obtain ⟨_,_,more⟩ := bind_read enc
    obtain ⟨w,rel,done⟩ := bind_read more
    cases done
    exact ⟨w,rel,rfl⟩

private theorem relative_site {align j rs r t gp ws}
    (enc : encode align j rs r = .ok ws)
    (kind : r.code = 24 ∨ r.code = 25 ∨ r.code = 27 ∨ r.code = 28)
    (base : r.relativeTo = some (t,gp)) (wide : r.width ≠ 2) :
    ∃ w, relative j (layout j) r t gp = .ok w ∧ word r.owner r.offset w ∈ ws := by
  rcases kind with h | h | h | h <;> simp [encode,h,arithmetic,base,wide] at enc
  all_goals
    obtain ⟨_,_,more⟩ := bind_read enc
    obtain ⟨w,rel,done⟩ := bind_read more
    cases done
    exact ⟨w,rel,by simp⟩

/-- Read each rebased load, store or immediate from the final file.
A store's rs2 and an I-type instruction's rd survive the rewrite. -/
theorem relative_image {flags relax gp initial rs out b}
    (linked : (backend flags relax gp).relocate initial rs = .ok out)
    (file : (image (backend flags relax gp) out).encode = some b) :
    ∃ last edits placed,
      padding initial rs last = .ok edits ∧ resize edits initial = .ok placed ∧
      last.filterMap (widen initial placed edits) = last ∧
      layout out = layout placed ∧
      ∀ r ∈ rs.map (moveFixup initial edits),
        (r.code = 24 ∨ r.code = 25 ∨ r.code = 27 ∨ r.code = 28) →
        ∀ t use, r.relativeTo = some (t,use) →
          if r.width = 2 then
            LiResult r (signed64 (t.destination placed)) (number b (r.file out) 2)
          else Access placed (layout placed) r t use (number b (r.file out) 4) := by
  obtain ⟨last,edits,placed,pads,resized,stable,done⟩ := settled linked
  obtain ⟨_,placement,encoded⟩ := materialized done
  refine ⟨_,_,_,pads,resized,stable,placement,?_⟩
  intro r mem kind t use base
  obtain ⟨ws,enc,live⟩ := encoded r mem
  split
  · rename_i small
    obtain ⟨w,step,rfl⟩ := immediate_site enc kind base small
    obtain ⟨fits,li⟩ := immediate16_read step
    rw [Fixup.file,half_read file live fits]
    exact li
  rename_i wide
  obtain ⟨w,step,hit⟩ := relative_site enc kind base wide
  obtain ⟨fits,access⟩ := relative_read step
  rw [Fixup.file,word_read file (live _ hit) fits]
  exact access

end LinkReference.RiscV
