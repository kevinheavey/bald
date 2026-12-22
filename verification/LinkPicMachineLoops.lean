import LinkPicMachine
import LinkPicBootstrap

/-! Follow the actual short branches. A bitmap iterates 63 times even
when its last set bit is far from the end. A RELA row consumes 24 bytes
but reads only the first and last words. -/
namespace LinkReference.Pic.X86
open Relr Relr.Elf Bootstrap

set_option maxRecDepth 4096

variable {read : Nat → Nat}

/-- State after SHR, the possible memory ADD, cursor advance and DEC. -/
private def bitNext (s : Reg) : Reg :=
  {s with
    cx := s.cx >>> 1, r8 := s.r8 + 8, r9 := s.r9 - 1,
    cf := s.cx.testBit 0, zf := s.r9 - 1 == 0,
    log := if s.cx.testBit 0 then s.log ++ [incWord s.r8] else s.log}

private theorem bit_step (s : Reg) (positive : 0 < s.r9) :
    Steps relrLoop read 36 s (if s.r9 - 1 == 0 then 53 else 36) (bitNext s) := by
  have nz : (s.r9 == 0) = false := by simp [Nat.ne_of_gt positive]
  refine .step .shift 3 rfl (.step (.jnc 44) 2 rfl ?_)
  cases bit : s.cx.testBit 0
  · simp only [next,exec,bit,Bool.false_eq_true,ite_false]
    refine .step .bump 4 rfl (.step .dec 3 rfl (.step (.jne 36) 2 rfl ?_))
    simp only [next,exec,bitNext,nz,bit,Bool.false_eq_true,ite_false]
    exact .done _ _
  · simp only [next,exec,bit,ite_true]
    refine .step .addWord 3 rfl (.step .bump 4 rfl (.step .dec 3 rfl (.step (.jne 36) 2 rfl ?_)))
    simp only [next,exec,bitNext,nz,bit,Bool.false_eq_true,ite_false,ite_true]
    exact .done _ _

private theorem bits_step (n cursor word : Nat) :
    bits (n+1) cursor word =
      (if word.testBit 0 then cursor :: (bits n (cursor+8) (word >>> 1)).1
       else (bits n (cursor+8) (word >>> 1)).1, (bits n (cursor+8) (word >>> 1)).2) := by
  cases tail : bits n (cursor+8) (word >>> 1)
  simp only [bits,tail]

theorem bitmap (n : Nat) (s : Reg) (count : s.r9 = n+1) :
    ∃ t, Steps relrLoop read 36 s 0 t ∧ t.si = s.si ∧ t.di = s.di ∧
      t.r8 = (bits (n+1) s.r8 s.cx).2 ∧
      t.log = s.log ++ (bits (n+1) s.r8 s.cx).1.map incWord := by
  induction n generalizing s with
  | zero =>
    have one := bit_step (read := read) s (by omega)
    rw [count] at one
    refine ⟨bitNext s,one.trans (.step (.jump 0) 2 rfl (.done _ _)),rfl,rfl,?_⟩
    cases b : s.cx.testBit 0 <;> simp [bits,bitNext,b]
  | succ n ih =>
    have first := bit_step (read := read) s (by omega)
    have branch : (s.r9 - 1 == 0) = false := by simp [count]
    rw [branch,ite_eq_right Bool.false_ne_true] at first
    obtain ⟨t,rest,si,di,cursor,log⟩ := ih (bitNext s) (by simp [bitNext,count])
    refine ⟨t,first.trans rest,si,di,?_⟩
    rw [bits_step]
    simp only [bitNext] at cursor log
    cases b : s.cx.testBit 0 <;>
      simp [b,List.append_assoc,cursor,log]

/-- CMP and JE use equality of the machine words. With at most one
address-space wrap, only an empty suffix can be at the sentinel. -/
private theorem different (s : Reg) (lo : s.si < s.di) (span : s.di - s.si < 2^64) :
    (s.si % 2^64 == s.di % 2^64) = false := by
  simp
  omega

private def head (s : Reg) (w : Nat) : Reg :=
  {s with si := s.si+8, cx := w >>> 1, cf := w.testBit 0, zf := false}

private theorem relr_head (s : Reg) (lo : s.si < s.di) (span : s.di - s.si < 2^64) :
    Steps relrLoop read 0 s (if (read s.si).testBit 0 then 30 else 17) (head s (read s.si)) := by
  refine .step .compare 3 rfl (.step (.je 55) 2 rfl ?_)
  simp only [next,exec,different s lo span,Bool.false_eq_true,ite_false]
  exact .step .offset 3 rfl (.step (.advance 8) 4 rfl (.step .shift 3 rfl
    (.step (.jc 30) 2 rfl (.done _ _))))

private def directNext (s : Reg) : Reg :=
  let site := s.ax + 2*s.cx
  {s with r8 := site+8,log := s.log ++ [incWord site]}

private theorem direct_step (s : Reg) : Steps relrLoop read 17 s 0 (directNext s) :=
  .step .direct 4 rfl (.step .addWord 3 rfl (.step .bump 4 rfl
    (.step (.jump 0) 2 rfl (.done _ _))))

private theorem finish_relr (s : Reg) (empty : s.di = s.si) :
    Steps relrLoop read 0 s 55 {s with zf := true} := by
  refine .step .compare 3 rfl (.step (.je 55) 2 rfl ?_)
  simp only [next,exec,empty,beq_self_eq_true,ite_true]
  exact .done _ _

private theorem walk_bitmap (bias cursor w : Nat) (ws : List Nat) (tag : w.testBit 0) :
    walk bias cursor (w::ws) = (bits 63 cursor (w >>> 1)).1 ++
      walk bias (bits 63 cursor (w >>> 1)).2 ws := by
  cases window : bits 63 cursor (w >>> 1)
  simp only [walk,tag,ite_true,window]

/-- The instruction trace, including all taken and skipped branches,
has exactly the implicit stores of the RELR walk. -/
theorem relr_steps (ws : List Nat) (s : Reg) (stop : s.di = s.si + 8*ws.length)
    (room : 8*ws.length < 2^64)
    (table : ∀ i w, ws[i]? = some w → read (s.si + 8*i) = w) :
    ∃ t, Steps relrLoop read 0 s 55 t ∧
      t.log = s.log ++ (walk s.ax s.r8 ws).map incWord := by
  induction ws generalizing s with
  | nil =>
    exact ⟨_,finish_relr s (by simpa using stop),by simp [walk]⟩
  | cons w ws ih =>
    simp only [List.length_cons] at stop room
    have word : read s.si = w := by simpa using table 0 w rfl
    have first := relr_head (read := read) s (by omega) (by omega)
    rw [word] at first
    have tail (u : Reg) (si : u.si = s.si + 8) (di : u.di = s.di) :
        ∃ t, Steps relrLoop read 0 u 55 t ∧
          t.log = u.log ++ (walk u.ax u.r8 ws).map incWord := by
      apply ih u (by omega) (by omega)
      intro i v get
      rw [si,show s.si + 8 + 8*i = s.si + 8*(i+1) by omega]
      exact table (i+1) v (by simpa using get)
    cases tag : w.testBit 0
    · rw [tag,ite_eq_right Bool.false_ne_true] at first
      let u := directNext (head s w)
      obtain ⟨t,rest,log⟩ := tail u rfl rfl
      refine ⟨t,first.trans ((direct_step _).trans rest),?_⟩
      simp only [log,u,directNext,head,walk,tag,Bool.false_eq_true,ite_false,List.map_cons,
        List.append_assoc,List.singleton_append]
    · rw [ite_eq_left tag] at first
      let start := {(head s w) with r9 := 63}
      have launch : Steps relrLoop read 30 (head s w) 36 start :=
        .step (.count 63) 6 rfl (.done _ _)
      obtain ⟨u,loop,si,di,cursor,writes⟩ := bitmap (read := read) 62 start rfl
      obtain ⟨t,rest,log⟩ := tail u si di
      have ax : u.ax = s.ax := loop.preserved.1
      refine ⟨t,first.trans (launch.trans (loop.trans rest)),?_⟩
      rw [log,writes,cursor,ax,walk_bitmap _ _ _ _ tag]
      simp only [start,head,List.map_append,List.append_assoc]

private def relaNext (s : Reg) (off value : Nat) : Reg :=
  {s with
    si := s.si+24, cx := off, r8 := value+s.ax, zf := false,
    log := s.log ++ [⟨Bootstrap.address s.ax off,some (Bootstrap.address s.ax value)⟩]}

private theorem rela_step (s : Reg) (lo : s.si < s.di) (span : s.di - s.si < 2^64) :
    Steps relaLoop read 0 s 0 (relaNext s (read s.si) (read (s.si+16))) := by
  refine .step .compare 3 rfl (.step (.je 25) 2 rfl ?_)
  simp only [next,exec,different s lo span,Bool.false_eq_true,ite_false]
  refine .step .offset 3 rfl (.step .addend 4 rfl (.step .addBias 3 rfl
    (.step .storeWord 4 rfl (.step (.advance 24) 4 rfl (.step (.jump 0) 2 rfl ?_)))))
  simp only [next,exec,relaNext,Bootstrap.address,Nat.add_comm (read (s.si+16)) s.ax]
  exact .done _ _

private theorem finish_rela (s : Reg) (empty : s.di = s.si) :
    Steps relaLoop read 0 s 25 {s with zf := true} := by
  refine .step .compare 3 rfl (.step (.je 25) 2 rfl ?_)
  simp only [next,exec,empty,beq_self_eq_true,ite_true]
  exact .done _ _

def row (b : ByteArray) (t : Table) (bias i : Nat) : Mixed.Action :=
  let p := t.offset + i*24
  ⟨Bootstrap.address bias (number b p 8),some (Bootstrap.address bias (number b (p+16) 8))⟩

theorem rela_steps (b : ByteArray) (a : Table) (i n : Nat) (s : Reg)
    (stop : s.di = s.si + 24*n) (room : 24*n < 2^64)
    (table : ∀ k d, k < n → d = 0 ∨ d = 16 →
      read (s.si + k*24 + d) = number b (a.offset + (i+k)*24 + d) 8) :
    ∃ t, Steps relaLoop read 0 s 25 t ∧
      t.log = s.log ++ (List.range' i n).map (row b a s.ax) := by
  induction n generalizing i s with
  | zero =>
    exact ⟨_,finish_rela s (by simpa using stop),by simp⟩
  | succ n ih =>
    have first := rela_step (read := read) s (by omega) (by omega)
    let u := relaNext s (read s.si) (read (s.si+16))
    have si : u.si = s.si+24 := rfl
    have di : u.di = s.di := rfl
    have more : ∀ k d, k < n → d = 0 ∨ d = 16 →
        read (u.si + k*24 + d) = number b (a.offset + (i+1+k)*24 + d) 8 := by
      intro k d h choice
      rw [si,show s.si + 24 + k*24 = s.si + (k+1)*24 by omega,
        show i+1+k = i+(k+1) by omega]
      exact table (k+1) d (by omega) choice
    obtain ⟨t,rest,log⟩ := ih (i+1) u (by omega) (by omega) more
    have off : read s.si = number b (a.offset+i*24) 8 := by
      simpa using table 0 0 (by omega) (.inl rfl)
    have add : read (s.si+16) = number b (a.offset+i*24+16) 8 := by
      simpa using table 0 16 (by omega) (.inr rfl)
    refine ⟨t,first.trans rest,?_⟩
    simp only [log,u,relaNext,off,add,List.range'_succ,List.map_cons,List.append_assoc,
      List.singleton_append,row]

end LinkReference.Pic.X86
