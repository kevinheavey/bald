import LinkReferenceAArch64RelaxProofs

/-! Recover complete byte addresses from unshortened ADRP pairs in
the published file. The page base comes from the high instruction's
address. The byte offset depends on the size of the transfer. -/
namespace LinkReference.AArch64
open Arch LinkObjects LinkPlan Relr.Elf

def PageLow (code : Nat) :=
  code = 277 ∨ code = 278 ∨ code = 284 ∨ code = 285 ∨ code = 286 ∨ code = 299

private theorem high_bits {hi pc addr a} (kind : hi.code = 275)
    (ok : instruction hi pc addr = .ok a) :
    a < 2^32 ∧ a % 32 = hi.original % 32 ∧
      pageDelta a = (↑(addr/4096) : Int) - ↑(pc/4096) := by
  simp [instruction,kind] at ok
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,_,enc⟩ := bind_read next
  have bits := adrp_read (by omega) enc
  refine ⟨?_,bits⟩
  obtain ⟨_,_,done⟩ := bind_read enc
  cases done
  simp only [Nat.reducePow,Int.reducePow]
  omega

private theorem low_bits {lo pc addr w} (kind : PageLow lo.code)
    (ok : instruction lo pc addr = .ok w) :
    w / 4194304 = lo.original / 4194304 ∧ w % 1024 = lo.original % 1024 ∧
    (w / 1024 % 4096) * pageScale lo.code = addr % 4096 := by
  rcases kind with h|h|h|h|h|h <;> simp [instruction,h,pageScale] at ok ⊢
  all_goals
    obtain ⟨_,_,next⟩ := bind_read ok
    obtain ⟨_,_,enc⟩ := bind_read next
    simpa using low_read (by decide) enc

theorem address_read {hi lo p q addr a w} (upper : hi.code = 275)
    (lower : PageLow lo.code) (fits : lo.original < 2^32)
    (high : instruction hi p addr = .ok a) (small : instruction lo q addr = .ok w) :
    a < 2^32 ∧ w < 2^32 ∧ a % 32 = hi.original % 32 ∧
    w / 4194304 = lo.original / 4194304 ∧ w % 1024 = lo.original % 1024 ∧
    pageAddress p a w lo.code = ↑addr := by
  obtain ⟨fitA,reg,delta⟩ := high_bits upper high
  obtain ⟨op,regs,offset⟩ := low_bits lower small
  refine ⟨fitA,by omega,reg,op,regs,?_⟩
  rw [pageAddress,delta,offset]
  omega

private theorem encoded {j vs r ws}
    (ok : encode j vs r = .ok ws) (kind : r.code = 275 ∨ PageLow r.code) :
    0 ≤ r.destination j ∧ ∃ w, instruction r (r.place j) (r.destination j).toNat = .ok w ∧
      word r.owner r.offset w ∈ ws := by
  rcases kind with h|h|h|h|h|h|h <;> simp [encode,h,usesGot] at ok
  all_goals
    obtain ⟨_,bounds,next⟩ := bind_read ok
    obtain ⟨w,ins,done⟩ := bind_read next
    cases done
    exact ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp (checked bounds)).1,w,ins,by simp⟩

def PagePair (out : Job) (b : ByteArray) (hi lo : Fixup) :=
  let a := number b (hi.file out) 4
  let w := number b (lo.file out) 4
  a % 32 = hi.original % 32 ∧
  w / 4194304 = lo.original / 4194304 ∧ w % 1024 = lo.original % 1024 ∧
  pageAddress (hi.place out) a w lo.code = hi.destination out

private theorem from_fields {arch out b placed vs hi lo upper lower}
    (file : (image arch out).encode = some b)
    (input : out.source.input = placed.source.input) (layoutEq : layout out = layout placed)
    (a : hi.code = 275) (k : PageLow lo.code) (fits : lo.original < 2^32)
    (key : hi.key = lo.key) (add : hi.addend = lo.addend)
    (one : encode placed vs hi = .ok upper) (two : encode placed vs lo = .ok lower)
    (hiLive : ∀ s ∈ upper, s ∈ sites out.source (oracle out.source.input))
    (loLive : ∀ s ∈ lower, s ∈ sites out.source (oracle out.source.input)) :
    PagePair out b hi lo := by
  obtain ⟨pos,x,high,h⟩ := encoded one (.inl a)
  obtain ⟨_,y,low,l⟩ := encoded two (.inr k)
  have same : lo.destination placed = hi.destination placed := by
    simp only [Fixup.destination,Fixup.winner,key,add]
  rw [same] at low
  obtain ⟨fitX,fitY,reg,op,regs,target⟩ := address_read a k fits high low
  unfold PagePair
  dsimp only [Fixup.file]
  rw [word_read file (hiLive _ h) fitX,word_read file (loLive _ l) fitY]
  rw [Int.toNat_of_nonneg pos] at target
  exact ⟨reg,op,regs,by
    simpa only [Fixup.destination,Fixup.winner,Fixup.place,layoutEq,input] using! target⟩

theorem address_image {initial rs out b} (linked : backend.relocate initial rs = .ok out)
    (file : (image backend out).encode = some b) {hi lo : Fixup}
    (h : hi ∈ rs) (l : lo ∈ rs) (a : hi.code = 275) (k : PageLow lo.code)
    (fits : lo.original < 2^32) (key : hi.key = lo.key) (add : hi.addend = lo.addend) :
    PagePair out b hi lo := by
  obtain ⟨_,_,more⟩ := bind_read linked
  obtain ⟨⟨placed,vs⟩,_,done⟩ := bind_read more
  obtain ⟨input,placement,emit⟩ := materialized done
  obtain ⟨_,one,liveHi⟩ := emit hi h
  obtain ⟨_,two,liveLo⟩ := emit lo l
  exact from_fields file input placement a k fits key add one two liveHi liveLo

namespace Relax

private theorem full {j rs vs r ws}
    (ok : encodeAt j rs (layout j) vs allPairs r = .ok ws)
    (uncut : compact j rs (layout j) allPairs r = none) :
    encode j vs r = .ok ws := by
  unfold encodeAt at ok
  split at ok
  · exact ok
  rw [uncut] at ok
  exact ok

/-- In the pair-relaxing backend the property applies to the full
pairs that remain after any GOT conversions. Shortened pairs have a
separate NOP/ADR readback theorem. -/
theorem address_image {initial rs out b} (linked : attempt initial rs = .ok out)
    (file : (image backend out).encode = some b) :
    ∃ k rows placed vs, direct initial rs allPairs = .ok (k,rows) ∧
      extend rows k rows = .ok (placed,vs) ∧ layout out = layout placed ∧
      ∀ hi ∈ rows, ∀ lo ∈ rows, hi.code = 275 → PageLow lo.code → lo.original < 2^32 →
        hi.key = lo.key → hi.addend = lo.addend →
        compact placed rows (layout placed) allPairs hi = none →
        compact placed rows (layout placed) allPairs lo = none → PagePair out b hi lo := by
  obtain ⟨⟨k,rows⟩,chosen,next⟩ := bind_read linked
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨⟨placed,vs⟩,positioned,done⟩ := bind_read next
  obtain ⟨_,enc,more⟩ := bind_read done
  obtain ⟨_,_,last⟩ := bind_read more
  cases last
  obtain ⟨input,placement,emit⟩ := materialized enc
  refine ⟨_,_,_,_,chosen,positioned,placement,?_⟩
  intro hi h lo l a kind fits key add high low
  obtain ⟨_,one,liveHi⟩ := emit hi h
  obtain ⟨_,two,liveLo⟩ := emit lo l
  exact from_fields file input placement a kind fits key add (full one high) (full two low) liveHi liveLo

end Relax
end LinkReference.AArch64
