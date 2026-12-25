import LinkStaticRelocations
import LinkReferenceOrigin
import RelrParsedDual

/-! On success the header describes exactly the recovered records,
including the terminal cursor. Every selected encoded section has
the same target and rows in the ordinary ELF reader's output. -/
namespace LinkCrel
open LinkObjects

inductive Trace (b : ByteArray) (h : Nat) : Cursor → List Record → Nat → Prop where
  | nil (c) : Trace b h c [] c.pos
  | cons {c r next rs stop} (step : read b h c = .ok (r,next)) (tail : Trace b h next rs stop) :
    Trace b h c (r::rs) stop

theorem many_trace {b h n c acc xs stop} (ok : many b h n c acc = .ok (xs,stop)) :
    ∃ rs, xs = acc.reverse ++ rs ∧ rs.length = n ∧ Trace b h c rs stop := by
  induction n generalizing c acc with
  | zero =>
    rw [many] at ok
    cases ok
    exact ⟨[],by simp,rfl,.nil _⟩
  | succ n ih =>
    rw [many] at ok
    obtain ⟨⟨r,next⟩,step,tail⟩ := bind_read ok
    obtain ⟨rs,eq,len,tr⟩ := ih tail
    exact ⟨r::rs,by simpa using eq,by simp [len],.cons step tr⟩

theorem decode_checked {b table} (ok : decode b = .ok table) :
    ∃ h start, leb b 0 false = .ok (h,start) ∧ table.hasAddends = explicit h ∧
      table.rows.length = h/8 ∧ Trace b h {pos := start} table.rows b.size := by
  unfold decode at ok
  obtain ⟨⟨h,start⟩,header,next⟩ := bind_read ok
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨⟨xs,stop⟩,steps,next⟩ := bind_read next
  obtain ⟨_,endPos,last⟩ := bind_read next
  cases last
  obtain ⟨rs,eq,len,tr⟩ := many_trace steps
  simp only [List.reverse_nil,List.nil_append] at eq
  subst xs
  exact ⟨h,start,header,rfl,len,eq_of_beq (checked endPos) ▸ tr⟩

end LinkCrel

namespace LinkReference.StaticRelocations
open LinkObjects Relr.Elf Relr.Elf.Objects

/-- The ordinary signed RELA reader sees exactly the two's-complement
integer in the original target bytes, including at the sign boundary. -/
theorem implicit_signed {b s r n word} (read : implicitWord b s r = .ok word)
    (kind : width r.code = .ok n) (field : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    let x := number b (s.start+r.offset) n
    LinkLayout.signed64 word = if x < 2^(8*n-1) then (x : Int) else (x : Int)-2^(8*n) := by
  unfold implicitWord at read
  obtain ⟨m,got,next⟩ := bind_read read
  rw [kind] at got
  cases got
  obtain ⟨_,_,last⟩ := bind_read next
  have bound := Relr.Elf.Metadata.number_octets b (s.start+r.offset) n |>.1
  rcases field with rfl | rfl | rfl | rfl <;>
    simp [pure,Except.pure] at last <;> subst word <;>
    simp only [LinkLayout.signed64,LinkLayout.modulus] <;>
    split <;> split <;> omega

theorem expand_checked {b f out g} (ok : expand b f = .ok (out,g)) (t : Section)
    (mem : t ∈ f.sections.toList) (active : encoded t) :
    ∃ rs u, records b f t = .ok rs ∧ g.sections[t.index]? = some u ∧ u.kind = 4 ∧
      u.link = t.link ∧ u.info = t.info ∧ u.flags = t.flags ∧ u.stride = 24 ∧
      u.size = rs.length*24 ∧ u.start + u.size ≤ out.size ∧
      ∀ r i, (r,i) ∈ rs.zipIdx → row out (u.start+24*i) = r := by
  have used := List.mem_filter.mpr ⟨mem,active⟩
  unfold expand at ok
  dsimp only at ok
  split at ok
  · rename_i empty
    rw [List.isEmpty_iff.mp empty] at used
    contradiction
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨decoded,read,next⟩ := bind_read next
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,valid,last⟩ := bind_read next
  obtain ⟨_,_,last⟩ := bind_read last
  obtain ⟨_,_,last⟩ := bind_read last
  obtain ⟨_,_,last⟩ := bind_read last
  cases last
  obtain ⟨x,member,parsed⟩ := read_all read t used
  obtain ⟨rs,rows,h⟩ := bind_read parsed
  cases h
  have seen := checked valid
  simp only [Bool.and_eq_true] at seen
  have cert := List.all_eq_true.mp seen.2 _ member
  simp only [matchesTable,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at cert
  obtain ⟨u,found,⟨⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,k⟩,n⟩,size⟩,all⟩⟩ := cert
  exact ⟨rs,u,rows,found,a,c,d,e,k,n,size,fun r i m => all (r,i) m⟩

end LinkReference.StaticRelocations
