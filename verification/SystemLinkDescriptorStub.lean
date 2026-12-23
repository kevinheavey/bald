import SystemLinkPltFrames

/-! Older versions of glibc fill in a TLS descriptor on its first use. DT_TLSDESC_PLT names code that passes them the
second word of the GOT and jumps to their routine through a word of its own, DT_TLSDESC_GOT. GNU ld makes such code. -/
namespace SystemLink.Unwinding
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Runtime (Call)

variable {x : Image} {m : Atoms x} {b : ByteArray}

/-- The code at `code`, whose instructions start after `skip` bytes. -/
structure DescriptorStub (s : Sight m b) (code skip table word p : Nat) : Prop where
  tags : s.view.tags.lookup 0x6ffffef6 = some code ∧ s.view.tags.lookup 0x6ffffef7 = some word ∧ s.view.tags.lookup 3 = some table
  /-- With ENDBR64 in front or not. -/
  marked : skip = 0 ∨ skip = 4 ∧ read (bytes b) p 4 = [0xf3,0x0f,0x1e,0xfa]
  still : s.Still code (skip+12) p
  push : read (bytes b) (p+skip) 2 = [0xff,0x35] ∧ s.Leads (code+skip+2) (table+4)
  jump : read (bytes b) (p+(skip+6)) 2 = [0xff,0x25] ∧ s.Leads (code+(skip+8)) (word-4) ∧ 4 ≤ word
  /-- The loader has a word of its own to fill in. -/
  room : word % 8 = 0 ∧ s.view.allows 6 word 8 = true

/-- Read the tags and check the code that they name. A file without them binds all descriptors at the start. -/
def descriptorStub (s : Sight m b) : Result (Option (Σ' code skip table word p, DescriptorStub s code skip table word p)) := do
  let some code := s.view.tags.lookup 0x6ffffef6 | return none
  let wrong := "invalid code for lazy TLS descriptors"
  let (some word,some table) := (s.view.tags.lookup 0x6ffffef7,s.view.tags.lookup 3) | throw wrong
  let some p := s.view.offset b code 12 | throw wrong
  let skip := if read (bytes b) p 4 == [0xf3,0x0f,0x1e,0xfa] then 4 else 0
  let tags ← CoreLink.need _ wrong
  let marked ← CoreLink.need _ wrong
  let still ← CoreLink.need _ wrong
  let push ← CoreLink.need _ wrong
  let jump ← CoreLink.need _ wrong
  let room ← CoreLink.need _ wrong
  return some ⟨code,skip,table,word,p,tags.down,marked.down,still.down,push.down,jump.down,room.down⟩

variable {s : Sight m b} {l : View.Loader} {history : List Call} {code skip table word p : Nat}

/-- An instruction whose last field leads to a word reads that word. The displacement counts from the end. -/
private theorem reads {history : List Call} {f target : Nat} (h : s.Leads f target) (small : l.bias+target+4 < 2^64) (low : 1 ≤ f) :
    Compare.jumpTarget (l.bias+f-1) (Relr.value (read (s.view.memory b l history) (l.bias+f) 4)) = l.bias+(target+4) := by
  have at_ := h.loaded (l := l) (history := history)
  obtain ⟨p,off,quiet,fit,eq⟩ := h
  have word : peek 4 (s.mem l history) f = number b p 4 := Sight.Still.word (i := 0) ⟨off,quiet⟩ (Nat.le_refl _)
  have same : Relr.value (read (s.view.memory b l history) (l.bias+f) 4) = peek 4 (s.mem l history) f := by
    simp only [peek,Relr.Store.read,Sight.mem,Nat.add_assoc]
  rw [same,word,eq]
  unfold Compare.jumpTarget
  unfold Relr.Dynamic.PltX86.fits at fit
  unfold Relr.Dynamic.PltX86.disp
  split <;> omega

private theorem byte_at {a n p i : Nat} (h : s.Still a n p) (lt : i < n) :
    s.view.memory b l history (l.bias+a+i) = bytes b (p+i) := by
  have := h.byte (l := l) (history := history) lt
  unfold Sight.mem at this
  rwa [← Nat.add_assoc] at this

/-- Wherever the file is loaded and whatever has run, the code goes to the loader's routine with the second word of the GOT
on the stack. It changes no register, so the routine still finds the descriptor. -/
theorem DescriptorStub.enters (h : DescriptorStub s code skip table word p) (stack : List Nat)
    (small : l.bias+table+8 < 2^64) (near : l.bias+word < 2^64) :
    let memory := s.view.memory b l history
    Enters memory (l.bias+code) stack (peek 8 memory (l.bias+word)) (peek 8 memory (l.bias+(table+8))::stack) := by
  simp only
  have at_ := fun {i : Nat} (lt : i < skip+12) => byte_at (l := l) (history := history) h.still lt
  have pair := fun {q x y : Nat} (r : read (bytes b) q 2 = [x,y]) =>
    (by simpa [Relr.Store.read,List.range_succ] using r : bytes b q = x ∧ bytes b (q+1) = y)
  obtain ⟨p1,p2⟩ := pair h.push.1
  obtain ⟨j1,j2⟩ := pair h.jump.1
  have start : Enters (s.view.memory b l history) (l.bias+code) stack (l.bias+code+skip) stack := by
    rcases h.marked with rfl | ⟨rfl,mark⟩
    · exact .goes (.stay _)
    · refine .goes (.land (fun i hi => ?_) (.stay _))
      have lt := List.mem_range.mp hi
      rw [at_ (i := i) (by omega)]
      have := congrArg (·.getD i 0) mark
      simpa [Relr.Store.read,List.getD,List.getElem?_map,List.getElem?_range lt] using this
  refine .trans start (.word ((at_ (i := skip) (by omega)).trans p1) ?_ ?_)
  · exact (at_ (i := skip+1) (by omega)).trans p2
  have link := reads (l := l) (history := history) h.push.2 (by omega) (by omega)
  rw [show l.bias+(code+skip+2)-1 = l.bias+code+skip+1 by omega,show l.bias+(code+skip+2) = l.bias+code+skip+2 by omega,
    show l.bias+(table+4+4) = l.bias+(table+8) by omega] at link
  rw [link]
  have low := h.jump.2.2
  have link := reads (l := l) (history := history) h.jump.2.1 (by omega) (by omega)
  rw [show l.bias+(code+(skip+8))-1 = l.bias+code+skip+6+1 by omega,show l.bias+(code+(skip+8)) = l.bias+code+skip+6+2 by omega,
    show l.bias+(word-4+4) = l.bias+word by omega] at link
  refine .goes (.through ((at_ (i := skip+6) (by omega)).trans j1) ((at_ (i := skip+6+1) (by omega)).trans j2) ?_)
  rw [link]
  exact .stay _

end SystemLink.Unwinding
