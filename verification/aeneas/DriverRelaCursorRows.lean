import DriverRelaCursor

namespace DriverRelaCursor
open DriverIpltRela Relr Relr.Dynamic

/-- Execute the computed ranges against the existing file model. The
pre-existing JUMP_SLOT and TLSDESC bytes belong to the untouched prefix. -/
theorem rows (m : Mode) (l : Layout) (rs : List Nat) (b : ByteArray)
    (room : extent l rs.length ≤ b.size) (host : b.size < 2^64)
    (slots : l.igot + 8*rs.length ≤ 2^64) (addresses : ∀ r ∈ rs, r < 2^64) :
    ∃ ops out, run m l b.size rs = some (ops,extent l rs.length) ∧
      ByteStore.batch b (Writer.stores ops) = some out ∧ out.size = b.size ∧
      (∀ j, j < l.start ∨ extent l rs.length ≤ j → Elf.bytes out j = Elf.bytes b j) ∧
      ∀ i r, rs[i]? = some r →
        Tls.row out (l.start+24*i) (l.igot+i*8) 0 37 r := by
  have last : extent l rs.length = l.start + 24*rs.length := by
    unfold extent Layout.start
    omega
  obtain ⟨ops,ran,stores,_⟩ := offsets m l b.size rs room host
  rw [last] at room
  obtain ⟨out,wrote,size,frame,read⟩ := emitted l rs b room slots addresses
  exact ⟨ops,out,ran,by rw [stores,wrote],size,by rw [last]; exact frame,read⟩

-- With a nonzero file base, the two prefix counts add before scaling.
#guard initial .checked ⟨13,3,some 2,0⟩ == some 133
#guard initial .wrapping ⟨13,3,none,0⟩ == some 85
#guard initial .checked ⟨0,1,some (2^64-1),0⟩ == none
#guard initial .wrapping ⟨0,1,some (2^64-1),0⟩ == some 0
#guard initial .checked ⟨0,2^61,none,0⟩ == none
#guard initial .checked ⟨2^64-24,1,none,0⟩ == none
#guard (run .checked ⟨13,3,some 2,0⟩ 180 [0,0]).isNone
#guard (run .wrapping ⟨13,3,some 2,0⟩ 181 [0,0]).map
  (fun (ops,p) => (ops.map (·.start),p)) == some ([133,157],181)

#print axioms rows
end DriverRelaCursor
