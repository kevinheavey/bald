import LinkReferenceRiscVOutput

/-! An unrebased PC-relative I or S operand uses the displacement of
the AUIPC named by its anchor, even across intervening edits. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf

theorem anchor_exact {j rs lo hi} (ok : anchor j rs lo = .ok hi) :
    lo.addend = 0 ∧ hi ∈ rs ∧ (hi.code = 20 ∨ hi.code = 23) ∧
    hi.width = 4 ∧ hi.relativeTo = none ∧
    ∃ d, lo.winner j = some d ∧ hi.owner = d.sectionId ∧ hi.offset = d.value := by
  obtain ⟨_,addend,next⟩ := bind_read ok
  split at next
  case h_2 => cases next
  rename_i d defn
  split at next
  case h_2 => cases next
  rename_i high found
  obtain ⟨_,width,done⟩ := bind_read next
  cases done
  have exactSite := List.find?_some found
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at exactSite
  have wide := checked width
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at wide
  exact ⟨beq_iff_eq.mp (checked addend),List.mem_of_find?_eq_some found,exactSite.2,
    wide.1,wide.2,d,defn,exactSite.1⟩

def LowBits (store : Bool) (inst w : Nat) :=
  if store then w % 128 = inst % 128 ∧ w / 4096 % 8192 = inst / 4096 % 8192
  else w % 1048576 = inst % 1048576

private theorem low_bits {inst store delta w} (ok : lower inst store delta = .ok w) :
    w < 2^32 ∧ LowBits store inst w ∧
    (if store then storeImmediate w * 1048576 else w) / 1048576 = (delta % 4096).toNat := by
  cases store
  · simp only [lower,Bool.false_eq_true,ite_false] at ok
    obtain ⟨_,_,done⟩ := bind_read ok
    cases done
    simp only [LowBits,Bool.false_eq_true,ite_false]
    omega
  · simp only [lower,ite_true] at ok
    obtain ⟨_,_,done⟩ := bind_read ok
    cases done
    obtain ⟨fits,op,bits,value⟩ := store_read inst delta
    refine ⟨fits,⟨op,bits⟩,?_⟩
    simp only [ite_true,value]
    omega

theorem address_read {upper inst store delta a b w} (high : pair upper 0 delta = .ok (a,b))
    (low : lower inst store delta = .ok w) :
    a < 2^32 ∧ w < 2^32 ∧ a % 4096 = upper % 4096 ∧ LowBits store inst w ∧
      addressDelta a w store = delta := by
  obtain ⟨reg,_,read⟩ := pair_read high
  obtain ⟨fits,bits,imm⟩ := low_bits low
  obtain ⟨_,_,done⟩ := bind_read high
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at done
  have field : b / 1048576 = (delta % 4096).toNat := by omega
  refine ⟨by omega,fits,reg,bits,?_⟩
  unfold addressDelta pairDelta
  rw [imm,← field]
  exact read

private theorem encoded {align j rs r ws} (ok : encode align j rs r = .ok ws)
    (tag : r.code = 20 ∨ r.code = 23 ∨ r.code = 24 ∨ r.code = 25)
    (plain : r.relativeTo = none) (size : r.width = 4) :
    ∃ w, address j rs r = .ok w ∧ word r.owner r.offset w ∈ ws := by
  rcases tag with h|h|h|h <;> simp [encode,h,plain,size,arithmetic] at ok
  all_goals
    obtain ⟨_,_,next⟩ := bind_read ok
    obtain ⟨w,addr,done⟩ := bind_read next
    cases done
    exact ⟨w,addr,by simp⟩

private theorem low_site {j rs lo w} (ok : address j rs lo = .ok w)
    (tag : lo.code = 24 ∨ lo.code = 25) :
    ∃ hi delta, anchor j rs lo = .ok hi ∧ highDelta j hi = .ok delta ∧
      lower lo.original (lo.code == 25) delta = .ok w := by
  have step : (do
      let hi ← anchor j rs lo
      lower lo.original (lo.code == 25) (← highDelta j hi)) = .ok w := by
    rcases tag with h|h <;> simpa only [address,h] using ok
  obtain ⟨hi,found,next⟩ := bind_read step
  obtain ⟨delta,hit,done⟩ := bind_read next
  exact ⟨hi,delta,found,hit,done⟩

private theorem high_site {j rs hi delta w} (ok : address j rs hi = .ok w)
    (tag : hi.code = 20 ∨ hi.code = 23) (value : highDelta j hi = .ok delta) :
    ∃ b, pair hi.original 0 delta = .ok (w,b) := by
  rcases tag with h|h <;> simp only [address,h] at ok
  all_goals
    obtain ⟨_,_,next⟩ := bind_read ok
    obtain ⟨x,field,rest⟩ := bind_read next
    rw [value] at field
    cases field
    obtain ⟨⟨_,b⟩,both,done⟩ := bind_read rest
    cases done
    exact ⟨b,both⟩

def RefersTo (j : Job) (hi : Fixup) (addr : Int) :=
  (hi.code = 23 ∧ addr = hi.destination j) ∨
  (hi.code = 20 ∧ ∃ slot, hi.slot j = .ok slot ∧ addr = ↑slot)

private theorem refers {j hi delta} (kind : hi.code = 20 ∨ hi.code = 23)
    (ok : highDelta j hi = .ok delta) :
    RefersTo j hi (↑(hi.place j) + delta) := by
  rcases kind with h|h
  · simp [highDelta,h] at ok
    obtain ⟨slot,got,done⟩ := bind_read ok
    cases done
    exact .inr ⟨h,slot,got,by dsimp only; omega⟩
  simp [highDelta,h] at ok
  cases ok
  exact .inl ⟨h,by omega⟩

/-- A low operand in the reflowed plan reads the AUIPC at its own
selected anchor. Decode both words from the final file. The sum uses
the address of the high instruction, not that of a load or store. -/
theorem address_image {flags relax gp initial rs out b}
    (linked : (backend flags relax gp).relocate initial rs = .ok out)
    (file : (image (backend flags relax gp) out).encode = some b) :
    ∃ last edits placed,
      padding initial rs last = .ok edits ∧ resize edits initial = .ok placed ∧
      last.filterMap (widen initial placed edits) = last ∧ layout out = layout placed ∧
      let moved := rs.map (moveFixup initial edits)
      ∀ lo ∈ moved, (lo.code = 24 ∨ lo.code = 25) → lo.relativeTo = none → lo.width = 4 →
        ∃ hi, anchor placed moved lo = .ok hi ∧
          let upper := number b (hi.file out) 4
          let lower := number b (lo.file out) 4
          upper % 4096 = hi.original % 4096 ∧ LowBits (lo.code == 25) lo.original lower ∧
          RefersTo placed hi (↑(hi.place out) + addressDelta upper lower (lo.code == 25)) := by
  obtain ⟨last,edits,placed,pads,resized,stable,done⟩ := settled linked
  obtain ⟨_,placement,emit⟩ := materialized done
  refine ⟨_,_,_,pads,resized,stable,placement,?_⟩
  intro moved lo row kind plain size
  obtain ⟨ws,low,liveLo⟩ := emit lo row
  obtain ⟨w,store,fieldLo⟩ := encoded low (.inr (.inr kind)) plain size
  obtain ⟨hi,delta,found,value,encLo⟩ := low_site store kind
  obtain ⟨_,mem,tag,wide,free,_⟩ := anchor_exact found
  obtain ⟨writes,high,liveHi⟩ := emit hi mem
  obtain ⟨a,page,fieldHi⟩ := encoded high (by rcases tag with h|h <;> simp [h]) free wide
  obtain ⟨_,encHi⟩ := high_site page tag value
  obtain ⟨fitA,fitW,reg,bits,read⟩ := address_read encHi encLo
  refine ⟨hi,found,?_⟩
  dsimp only [Fixup.file]
  rw [word_read file (liveHi _ fieldHi) fitA,word_read file (liveLo _ fieldLo) fitW,read]
  refine ⟨reg,bits,?_⟩
  simpa only [Fixup.place,placement] using! refers tag value

end LinkReference.RiscV
