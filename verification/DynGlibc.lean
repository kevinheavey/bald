import DynGlibcImage

set_option maxRecDepth 4000
set_option maxHeartbeats 900000
/-! Symbolic execution of the checked loader. Program counters are
relative to the glibc image, stack and object addresses are absolute. -/
namespace Relr.Dynamic.Glibc
open Store Elf
variable {b : ByteArray} {h : Hooks}

theorem Steps.trans {s t u : State} (x : Steps b h s t) (y : Steps b h t u) :
    Steps b h s u := by
  induction x with
  | refl => exact y
  | cons live code bound eq _ ih => exact .cons live code bound eq (ih y)

private theorem step (ok : check b) {s t : State} {p : Nat} (hp : s.pc = p)
    (live : s.done = false) (lo : start ≤ p) (hi : p < stop) (i : Insn)
    (instr : listing p = some i) (rest : Steps b h (i.next h s) t) :
    Steps b h s t := by
  subst p
  have actual := checked ok _ lo hi _ instr
  exact .cons live instr actual.1 actual.2 rest

private theorem next (ok : check b) {s : State} {P : State → Prop} (p : Nat) (i : Insn)
    (hp : s.pc = p) (live : s.done = false) (lo : start ≤ p) (hi : p < stop)
    (instr : listing p = some i) (rest : ∃ t, Steps b h (i.next h s) t ∧ P t) :
    ∃ t, Steps b h s t ∧ P t := by
  obtain ⟨t,st,pr⟩ := rest
  exact ⟨t,step ok hp live lo hi i instr st,pr⟩

private theorem cond (ok : check b) {s : State} {P : State → Prop} (p : Nat)
    (eq short : Bool) (d : Int) (z : Bool)
    (hp : s.pc = p) (live : s.done = false) (lo : start ≤ p) (hi : p < stop)
    (instr : listing p = some (branch eq short d)) (hz : s.zf = z)
    (rest : ∃ t, Steps b h {s with pc :=
      let pc := p+(branch eq short d).code.length
      if z == eq then ((pc:Int)+d).toNat else pc} t ∧ P t) :
    ∃ t, Steps b h s t ∧ P t := by
  refine next ok p _ hp live lo hi instr ?_
  simp only [Insn.next,branch,simple,hp,hz] at rest ⊢
  split <;> simp_all

def bindingGate (s : State) := peek 4 s.mem 0x35af0 % 2^32

def writeBack (s : State) :=
  if bindingGate s == 0 then s.save (s.reg 13 % modulus) 8 (s.reg ax) else s

theorem publish (ok : check b) {s : State} (pc : s.pc = 0x1124d) (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.pc = 0x1125b ∧ u.done = false ∧ u.mem = (writeBack s).mem ∧
      u.events = (writeBack s).events ∧ u.reg ax = s.reg ax ∧ u.reg sp = s.reg sp := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live
  subst p d
  let v := peek 4 m 0x35af0 % 2^32
  refine next ok 0x1124d (load dx (.rip 0x2489d) 4) rfl rfl (by decide) (by decide) rfl ?_
  refine next ok 0x11253 (test dx false) rfl rfl (by decide) (by decide) rfl ?_
  cases hz : v == 0
  · refine cond ok 0x11255 false true 4 false rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp only [Insn.next, simple, test, load, State.put, Address.ptr, beq_self_eq_true, ite_true]; exact hz
    simp only [writeBack,bindingGate]
    erw [ite_eq_right (show ¬(v == 0) = true by simp [hz])]
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0x11255 false true 4 true rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp only [Insn.next, simple, test, load, State.put, Address.ptr, beq_self_eq_true, ite_true]; exact hz
    refine next ok 0x11257 (store (.base 13 0) ax) rfl rfl (by decide) (by decide) rfl ?_
    simp only [writeBack,bindingGate]
    erw [ite_eq_left hz]
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The observed store is exactly the one used by concurrent
publication, including when LD_BIND_NOT suppresses the store. -/
theorem publication (ok : check b) {s : State} (pc : s.pc = 0x1124d)
    (live : s.done = false) (pending : Nat → Bool) {W : Type}
    (c : Concurrent.Config W) (world : W) (phase : Nat → Concurrent.Phase)
    (caller : Nat) (site : c.site = s.reg 13 % modulus)
    (cache : c.cache = (bindingGate s == 0)) :
    ∃ u, Steps b h s u ∧ u.pc = 0x1125b ∧ u.reg ax = s.reg ax ∧
      u.mem = (Concurrent.advance c ⟨⟨s.mem,pending⟩,world,phase⟩
        ⟨caller,.publish (s.reg ax)⟩).slot.mem ∧
      (∀ q, q < c.site ∨ c.site + 8 ≤ q → u.mem q = s.mem q) := by
  obtain ⟨u,hu,pc',_,hm,_,ret',_⟩ := publish (h := h) ok pc live
  refine ⟨u,hu,pc',ret',?_,?_⟩
  · rw [hm,writeBack,Concurrent.advance,cache,site]
    split <;> rfl
  · intro q outside
    rw [hm,writeBack]
    split
    · rw [site] at outside
      exact unchanged _ _ _ (by simpa only [word_size] using outside)
    · rfl

macro "issue " ok:ident p:num i:term : tactic =>
  `(tactic| refine next $ok $p $i rfl rfl (by decide) (by decide) rfl ?_)

/-- Start of the lookup critical section. Bit 2 of the flags informs
the lookup routine that the scope lock is held (bit value 4). -/
theorem acquire (ok : check b) {s : State} (pc : s.pc = 0x1118f)
    (live : s.done = false) (single : s.multi < 2^32) :
    ∃ u, Steps b h s u ∧ u.pc = 0x111b1 ∧ u.reg dx = (if s.multi == 0 then 1 else 5) ∧
      u.flag = (if s.multi == 0 then s.flag else 1) ∧
      u.events = (if s.multi == 0 then s.events else .enter::s.events) ∧
      u.mem = s.mem := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live single ⊢
  subst p d
  issue ok 0x1118f (multi cx)
  issue ok 0x11197 (constant dx 1)
  issue ok 0x1119c (test cx false)
  have same : mt % 2^32 = mt := Nat.mod_eq_of_lt single
  cases hz : mt == 0
  · refine cond ok 0x1119e true true 0x11 false rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp [Insn.next,test,simple,constant,multi,State.put,cx,dx,same,hz]
    issue ok 0x111a0 enter
    issue ok 0x111ac (constant dx 5)
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0x1119e true true 0x11 true rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp [Insn.next,test,simple,constant,multi,State.put,cx,dx,same,hz]
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl⟩

/-- The release path executes a locked exchange, then exactly one
FUTEX_WAKE_PRIVATE for one waiter if and only if the old flag is 2.
The syscall result is dead at the join with symbol processing. -/
theorem release (ok : check b) {s : State} (pc : s.pc = 0x11270)
    (live : s.done = false) (fits : s.flag < 2^32) :
    ∃ u, Steps b h s u ∧ u.flag = 0 ∧ u.mem = s.mem ∧
      u.reg 13 = s.reg 13 ∧ u.reg 14 = s.reg 14 ∧
      (if s.flag == 2 then
        u.pc = 0x112a4 ∧ u.events = .system 202 ((s.tp+28)%modulus) 129 1 0 ::
          .exchange s.flag :: s.events
      else u.pc = 0x111eb ∧ u.events = .exchange s.flag :: s.events) := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live fits ⊢
  subst p d
  issue ok 0x11270 (clear ax)
  issue ok 0x11272 exchange
  issue ok 0x1127a (compareReg ax 2)
  cases hz : f == 2
  · refine cond ok 0x1127d false false (-0x98) false rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp [Insn.next,clear,simple,compareReg,exchange,State.put,State.log,Nat.mod_eq_of_lt fits,hz]
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0x1127d false false (-0x98) true rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp [Insn.next,clear,simple,compareReg,exchange,State.put,State.log,Nat.mod_eq_of_lt fits,hz]
    issue ok 0x11283 (clear 10)
    issue ok 0x11286 (constant dx 1)
    issue ok 0x1128b (constant si 0x81)
    issue ok 0x11290 selfPtr
    issue ok 0x11299 (lea di (.base ax 0x1c))
    issue ok 0x1129d (constant ax 0xca)
    issue ok 0x112a2 syscall
    simp only [ite_true]
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem dispatch (ok : check b) {s : State} (pc : s.pc = 0x11218)
    (live : s.done = false) :
    let info := peek 1 s.mem ((s.reg ax+4)%modulus)
    ∃ u, Steps b h s u ∧ u.done = false ∧ u.reg dx = s.reg dx ∧ u.reg 13 = s.reg 13 ∧
      u.mem = s.mem ∧ u.events = s.events ∧
      u.pc = if info &&& 15 == 10 then 0x11358 else 0x11227 := by
  obtain ⟨r,m,pc',z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst pc' d
  let info := peek 1 m ((r ax+4)%modulus)
  have nibble (v : Nat) : (((v &&& 15) % modulus) % 256) = v &&& 15 := by
    have small : v &&& 15 ≤ 15 := Nat.and_le_right
    unfold modulus
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  issue ok 0x11218 (load ax (.base ax 4) 1)
  issue ok 0x1121c (mask ax 15)
  issue ok 0x1121f (cmpAL 10)
  cases hz : info &&& 15 == 10
  · refine cond ok 0x11221 true false 0x131 false rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp only [Insn.next,load,cmpAL,simple,alu,mask,State.put,Address.ptr,
        beq_self_eq_true,ite_true,nibble]
      exact hz
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0x11221 true false 0x131 true rfl rfl (by decide) (by decide) rfl ?_ ?_
    · simp only [Insn.next,load,cmpAL,simple,alu,mask,State.put,Address.ptr,
        beq_self_eq_true,ite_true,nibble]
      exact hz
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resolved (ok : check b) {s : State} (pc : s.pc = 0x11358)
    (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.pc = 0x1135f ∧ u.done = false ∧
      u.reg 13 = s.reg 13 ∧ u.events = .invoke (s.reg dx)::s.events ∧
      u.mem = wordWrite s.mem ((s.reg sp+8)%modulus) 8 (h.resolve (s.reg dx)) := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live
  subst p d
  issue ok 0x11358 invoke
  issue ok 0x1135a (store (.base sp 0x8) ax)
  exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl⟩

/-- RIP-relative rebasing, selection of the RELA entry by PLT ordinal
and multiplication of the high 32-bit r_info index by sizeof(Elf64_Sym).
This proof includes the actual zero-extension of the incoming argument. -/
theorem indices (ok : check b) {s : State} (pc : s.pc = 0x110fc)
    (live : s.done = false) :
    let rela := peek 8 s.mem ((peek 8 s.mem ((s.reg bx+248)%modulus)+8)%modulus)
    let i := s.reg si % 2^32
    let j := ((rela+((i+i*2)%modulus)*8)%modulus + s.reg 9) % modulus
    let sym := (peek 8 s.mem ((j+8)%modulus) / 2^32) % modulus
    ∃ u, Steps b h s u ∧ u.pc = 0x1113e ∧ u.done = false ∧ u.reg 12 = j ∧
      u.reg 13 = (peek 8 s.mem ((j+0)%modulus) + s.reg dx)%modulus ∧
      u.reg ax = (s.reg 8 + ((sym+(sym+sym*1)%modulus)%modulus)*8)%modulus ∧
      u.mem = s.mem := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live
  subst p d
  issue ok 0x110fc (load ax (.base bx 0x68) 8)
  issue ok 0x11100 (move bp si false)
  issue ok 0x11102 (lea cx (.indexed bp bp 1))
  issue ok 0x11107 (load di (.base ax 0x8) 8)
  issue ok 0x1110b (load ax (.base bx 0xf8) 8)
  issue ok 0x11112 (load ax (.base ax 0x8) 8)
  issue ok 0x11116 (add di 9)
  issue ok 0x11119 (lea 12 (.indexed ax cx 3))
  issue ok 0x1111d (add 12 9)
  issue ok 0x11120 (load si (.base 12 0x8) 8)
  issue ok 0x11125 (load 13 (.base 12 0) 8)
  issue ok 0x11129 (move ax si true)
  issue ok 0x1112c (add 13 dx)
  issue ok 0x1112f (shift false ax 32)
  issue ok 0x11133 (lea cx (.indexed ax ax 0))
  issue ok 0x11137 (add ax cx)
  issue ok 0x1113a (lea ax (.indexed 8 ax 3))
  exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩


open Relr.Dynamic.Runtime Relr.Dynamic.Mixed

private theorem other_byte {cfg : Config} {root : Image} {files : List Image}
    (g : Group cfg root files) (hist : List Call) (e : Call)
    (p : Nat) (outside : p < e.site ∨ e.site+8 ≤ p) :
    g.mem (hist ++ [e]) p = g.mem hist p := by
  unfold Group.mem
  split
  · rfl
  by_cases inside : ∃ c ∈ g.batches.flatten, c.site ≤ p ∧ p < c.site + c.size
  · obtain ⟨c,hc,lo,hi⟩ := inside
    have point (xs : List Call) :
        loaded (mapped g.os) g.batches.flatten xs p =
          (content (relocated (mapped g.os) g.batches.flatten) xs c)[p-c.site]'(by simp; omega) := by
      have k := read_at (loaded (mapped g.os) g.batches.flatten xs) c.site c.size (p-c.site)
        (by simp; omega)
      rw [Nat.add_sub_of_le lo] at k
      rw [← k]
      simp only [effect g.safe _ xs c hc]
    have keep : content (relocated (mapped g.os) g.batches.flatten) (hist ++ [e]) c =
        content (relocated (mapped g.os) g.batches.flatten) hist c := by
      cases k : c.action with
      | jump val plan =>
        have size : c.size = 8 := by simp [Cell.size,k]
        have ne : e.site ≠ c.site := by omega
        simp [content,k,Runtime.first,List.find?_append,ne]
      | _ => simp [content,k]
    rw [point,point]
    simp only [keep]
  · simp only [not_exists,not_and] at inside
    have sep (c : Cell) (hc : c ∈ g.batches.flatten) : p < c.site ∨ c.site + c.size ≤ p := by
      have := inside c hc
      omega
    rw [preserved _ _ _ _ sep,preserved _ _ _ _ sep]

/-- For every checked lazy JUMP_SLOT, publication refines a whole runtime
history extension at every byte in the original agreement domain. This
domain can omit the loader globals, private frames and rebased metadata. -/
theorem group_slot (ok : check b) {s : State} (pc : s.pc = 0x1124d)
    (live : s.done = false) {cfg : Config} {root : Image} {files : List Image}
    (g : Group cfg root files) {o : Image} (ho : o ∈ g.os)
    {rs : List Record} (raw : records o = .ok rs) {r : Record} (hr : r ∈ rs)
    {ref x : Entry} (kind : r.kind = 7) (index : atIndex o r.index = some ref)
    (global : ref.sym.bindLocal = false) (vis : ref.sym.visibility = 0)
    (found : choose cfg.dynamicWeak (entries g.os) ref.sym = .ok (some x))
    (lazy : delay cfg o r = true)
    (hist : List Call) (ev : Call) (e : ev.site = o.src.bias+r.offset)
    (fresh : cfg.policy ≠ .noCache → Runtime.first ev.site hist = none)
    (site : s.reg 13 % modulus = ev.site)
    (value : s.reg ax = (route r x).value ev.answer ev.site)
    (cache : (bindingGate s == 0) = !(cfg.policy == .noCache)) :
    ∃ u, Steps b h s u ∧ u.pc = 0x1125b ∧ u.reg ax = s.reg ax ∧
      (∀ p, s.mem p = g.mem hist p → u.mem p = g.mem (hist ++ [ev]) p) ∧
      (cfg.policy ≠ .noCache → read u.mem ev.site 8 = read (g.mem (hist ++ [ev])) ev.site 8) := by
  obtain ⟨u,hu,pc',_,hm,_,ret',_⟩ := publish (h := h) ok pc live
  have slot := (symbol_record g ho raw hr (Or.inr (Or.inr kind)) index global vis found).2.2
    (hist ++ [ev])
  refine ⟨u,hu,pc',ret',?_⟩
  by_cases no : cfg.policy = .noCache
  · simp [hm,writeBack,cache,no,Group.mem]
  have fst : Runtime.first ev.site (hist ++ [ev]) = some ev := by
    have fr := fresh no
    unfold Runtime.first at fr ⊢
    simp [List.find?_append,fr]
  simp [result,lazy,no,← e,fst] at slot
  have written : u.mem = applyWrite s.mem ⟨ev.site,word (s.reg ax)⟩ := by
    rw [hm,writeBack,cache,site]
    simp only [beq_eq_false_iff_ne.mpr no,Bool.not_false,ite_true]
    rfl
  have readback : read u.mem ev.site 8 = read (g.mem (hist ++ [ev])) ev.site 8 := by
    rw [written,slot,value]
    simpa only [width] using read_write s.mem ⟨ev.site,word ((route r x).value ev.answer ev.site)⟩
  refine ⟨?_,fun _ => readback⟩
  intro p agreement
  by_cases outside : p < ev.site ∨ ev.site + 8 ≤ p
  · rw [written,other_byte g hist ev p outside]
    exact (unchanged _ _ _ (by simpa only [width] using outside)).trans agreement
  · have lo : ev.site ≤ p := by omega
    have i := read_at u.mem ev.site 8 (p-ev.site) (by simp; omega)
    rw [Nat.add_sub_of_le lo] at i
    rw [← i]
    simp only [readback,read_at,Nat.add_sub_of_le lo]

/-- The lookup version is null for an absent VERSYM or zero hash. The
hidden bit is cleared before selecting the 24-byte l_versions entry. -/
def lookupVersion (s : State) :=
  let tag := peek 8 s.mem ((s.reg bx+0x208)%modulus)
  let base := peek 8 s.mem ((tag+8)%modulus)
  let address := (((s.reg cx+s.reg 9)%modulus+base)%modulus+0)%modulus
  let idx := (peek 2 s.mem address &&& 0x7fff)%modulus
  let table := peek 8 s.mem ((s.reg bx+0x320)%modulus)
  let version := (table+((idx+idx*2)%modulus)*8)%modulus
  let hash := peek 4 s.mem ((version+8)%modulus)%2^32
  if tag == 0 then 0 else if hash == 0 then 0 else version

theorem version (ok : check b) {s : State} (pc : s.pc = 0x11155)
    (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.pc = 0x1118f ∧ u.done = false ∧ u.reg 8 = lookupVersion s ∧
      u.reg ax = s.reg ax ∧ u.reg bx = s.reg bx ∧ u.reg di = s.reg di ∧ u.reg sp = s.reg sp ∧
      u.reg 13 = s.reg 13 ∧ u.mem = s.mem ∧ u.events = s.events := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live
  subst p d
  let tag := peek 8 m ((r bx+0x208)%modulus)
  let base := peek 8 m ((tag+8)%modulus)
  let address := (((r cx+r 9)%modulus+base)%modulus+0)%modulus
  let idx := (peek 2 m address &&& 0x7fff)%modulus
  let table := peek 8 m ((r bx+0x320)%modulus)
  let ver := (table+((idx+idx*2)%modulus)*8)%modulus
  let hash := peek 4 m ((ver+8)%modulus)%2^32
  issue ok 0x11155 (load dx (.base bx 0x208) 8)
  issue ok 0x1115c (clear 8)
  issue ok 0x1115f (test dx true)
  dsimp only [lookupVersion]
  cases tg : tag == 0
  · refine cond ok 0x11162 true true 0x2b false rfl rfl (by decide) (by decide) rfl tg ?_
    issue ok 0x11164 (add cx 9)
    issue ok 0x11167 (addMem cx (.base dx 8))
    issue ok 0x1116b (load dx (.base cx 0) 2)
    issue ok 0x1116e (mask dx 0x7fff)
    issue ok 0x11174 (lea cx (.indexed dx dx 1))
    issue ok 0x11178 (load dx (.base bx 0x320) 8)
    issue ok 0x1117f (lea 8 (.indexed dx cx 3))
    issue ok 0x11183 (load 10 (.base 8 8) 4)
    issue ok 0x11187 (test 10 false)
    cases hz : hash == 0
    · refine cond ok 0x1118a false true 3 false rfl rfl (by decide) (by decide) rfl hz ?_
      exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · refine cond ok 0x1118a false true 3 true rfl rfl (by decide) (by decide) rfl hz ?_
      issue ok 0x1118c (clear 8)
      exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0x11162 true true 0x2b true rfl rfl (by decide) (by decide) rfl tg ?_
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The audit target is passed by reference through R8. RCX is the
resolved symbol pointer and must not be substituted for the target. -/
theorem audited (ok : check b) {s : State} (pc : s.pc = 0x1130c)
    (live : s.done = false) :
    let target := peek 8 s.mem (s.reg 8)
    ∃ u, Steps b h s u ∧ u.pc = 0x11311 ∧ u.done = false ∧
      u.reg 13 = s.reg 13 ∧ u.events = .audit (s.reg si) target::s.events ∧
      u.mem = wordWrite s.mem (s.reg 8) 8 (h.audit (s.reg si) target) := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live
  subst p d
  issue ok 0x1130c audit
  exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl⟩

end Relr.Dynamic.Glibc
