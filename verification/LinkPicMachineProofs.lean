import LinkPicMachineLoops

/-! Link the instruction trace to the program-header view of the
emitted file. Addresses wrap to 64 bits. A table read translates the
effective address back through its mapped base. RELR and RELA share
one store log, subsequently interpreted by the word-memory model. -/
namespace LinkReference.Pic.X86
open Relr Relr.Elf Bootstrap

private theorem read_append (f : Store.File) (o n m : Nat) :
    Store.read f o (n+m) = Store.read f o n ++ Store.read f (o+n) m := by
  simp [Store.read,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem read_at (b : ByteArray) (o n : Nat) :
    let ws := readWords 8 false n (Store.read (bytes b) o (8*n))
    ws.length = n ∧ ∀ i w, ws[i]? = some w → number b (o + 8*i) 8 = w := by
  induction n generalizing o with
  | zero => simp [readWords]
  | succ n ih =>
    dsimp only
    rw [show 8*(n+1) = 8 + 8*n by omega, read_append, readWords,
      List.take_left' (Store.read_length ..),List.drop_left' (Store.read_length ..)]
    obtain ⟨len,get⟩ := ih (o+8)
    refine ⟨congrArg Nat.succ len,?_⟩
    intro i w pos
    cases i with
    | zero => exact Option.some.inj pos
    | succ i =>
      rw [show o+8*(i+1) = o+8+8*i by omega]
      exact get i w pos

/-- Read the word at the effective address. As in the ELF reader, the
mapped table has a file offset independent of its virtual address. -/
def tableWord (b : ByteArray) (bias : Nat) (a : Table) (p : Nat) :=
  let i := (p % 2^64 + 2^64 - Bootstrap.address bias a.address) % 2^64
  number b (a.offset+i) 8

theorem tableWord_at (b : ByteArray) (bias : Nat) (a : Table) (i : Nat) (small : i < 2^64) :
    tableWord b bias a (bias + a.address + i) = number b (a.offset+i) 8 := by
  unfold tableWord Bootstrap.address
  have h : ((bias + a.address + i) % 2^64 + 2^64 - (bias + a.address) % 2^64) % 2^64 = i := by
    omega
  rw [h]

def bounds (b : ByteArray) (file pc : Nat) (s : Reg) : Reg :=
  {s with si := s.ax + target b (file+3) (pc+3), di := s.ax + target b (file+10) (pc+10)}

/-- The optional block begins with two RIP-relative LEAs. Every
instruction after them is fetched from the bytes of the mapped file. -/
def RunLoop (b : ByteArray) (file pc : Nat) (loop : List Nat) (table : Option Table)
    (s t : Reg) : Prop :=
  match table with
  | none => t = s
  | some a =>
    Store.read (bytes b) file 3 = [0x48,0x8d,0x35] ∧
    Store.read (bytes b) (file+7) 3 = [0x48,0x8d,0x3d] ∧
    Steps (Store.read (bytes b) (file+14) loop.length) (tableWord b s.ax a)
      0 (bounds b file pc s) loop.length t

private theorem relr {b file pc table} (ok : LoopBytes b file pc 8 relrLoop table) (s : Reg) :
    let wire := Relr.Elf.payload b table
    let ws := readWords 8 false (wire.length / 8) wire
    ∃ t, RunLoop b file pc relrLoop table s t ∧ t.ax = s.ax ∧ t.dx = s.dx ∧ t.sp = s.sp ∧
      t.log = s.log ++ (walk s.ax s.r8 ws).map incWord := by
  cases table with
  | none => exact ⟨s,rfl,rfl,rfl,rfl,by simp [Relr.Elf.payload,readWords,walk]⟩
  | some a =>
    obtain ⟨room,divisible,prefixSI,lo,prefixDI,hi,body⟩ := ok a (by simp)
    let start := bounds b file pc s
    have si : start.si = s.ax + a.address := by simp only [start,bounds,lo]
    have di : start.di = s.ax + (a.address + a.size) := by simp only [start,bounds,hi]
    have size : 8*(a.size/8) = a.size := by omega
    let ws := readWords 8 false (a.size/8) (Store.read (bytes b) a.offset a.size)
    have data := read_at b a.offset (a.size/8)
    rw [size] at data
    obtain ⟨len,atWord⟩ := data
    have len' : 8*ws.length = a.size := by rw [show ws.length = a.size/8 from len,size]
    have read : ∀ i w, ws[i]? = some w →
        tableWord b s.ax a (start.si + 8*i) = w := by
      intro i w pos
      obtain ⟨inRange,_⟩ := List.getElem?_eq_some_iff.mp pos
      rw [si,tableWord_at _ _ _ _ (by omega)]
      exact atWord i w pos
    obtain ⟨t,path,log⟩ := relr_steps ws start (by omega) (by omega) read
    obtain ⟨ax,dx,sp⟩ := path.preserved
    refine ⟨t,⟨prefixSI,prefixDI,?_⟩,ax,dx,sp,?_⟩
    · rw [body]
      exact path
    · simp only [Relr.Elf.payload,Store.read_length]
      exact log

private theorem rela {b file pc table} (ok : LoopBytes b file pc 24 relaLoop table) (s : Reg) :
    ∃ t, RunLoop b file pc relaLoop table s t ∧ t.ax = s.ax ∧ t.dx = s.dx ∧ t.sp = s.sp ∧
      t.log = s.log ++ (table.map (records b s.ax)).getD [] := by
  cases table with
  | none => exact ⟨s,rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩
  | some a =>
    obtain ⟨room,divisible,prefixSI,lo,prefixDI,hi,body⟩ := ok a (by simp)
    let start := bounds b file pc s
    have si : start.si = s.ax + a.address := by simp only [start,bounds,lo]
    have di : start.di = s.ax + (a.address + a.size) := by simp only [start,bounds,hi]
    have read : ∀ k d, k < a.size/24 → d = 0 ∨ d = 16 →
        tableWord b s.ax a (start.si+k*24+d) = number b (a.offset+(0+k)*24+d) 8 := by
      intro k d lt either
      rw [si,Nat.add_assoc (s.ax+a.address),tableWord_at _ _ _ _ (by omega),
        Nat.zero_add,Nat.add_assoc]
    obtain ⟨t,path,log⟩ := rela_steps b a 0 (a.size/24) start (by omega) (by omega) read
    obtain ⟨ax,dx,sp⟩ := path.preserved
    refine ⟨t,⟨prefixSI,prefixDI,?_⟩,ax,dx,sp,?_⟩
    · rw [body]
      exact path
    · simp only [Option.map_some,Option.getD_some,records,List.range_eq_range']
      exact log

/-- Signed PC-relative transfer, evaluated at the runtime RIP. -/
def rebasedTarget (b : ByteArray) (file pc bias : Nat) :=
  (((bias : Int) + pc + 4 + LinkLayout.Form.signed.extend (number b file 4)) %
    LinkLayout.modulus).toNat

theorem rebased (b : ByteArray) (file pc bias : Nat) :
    rebasedTarget b file pc bias = Bootstrap.address bias (target b file pc) := by
  unfold rebasedTarget Bootstrap.address target LinkLayout.modulus
  omega

def enter (b : ByteArray) (f start bias : Nat) (s : Reg) : Reg :=
  let imm := number b (f+9) 8
  {s with ax := bias + start + 7 - imm, cx := imm}

/-- Control flows directly to the ELF entry if neither block is
present. Otherwise decode the LEA/MOVABS/SUB prologue, run both
optional loops in sequence and take the final near jump. -/
def Run (b : ByteArray) (e : Parsed) (bias rip : Nat) (s t : Reg) : Prop :=
  let start := number b 24 8
  let second := 20 + span relrLoop e.relr
  let stop := finish e
  if e.relr.isNone && e.other.isNone then rip = Bootstrap.address bias start ∧ t = s else
    ∃ f ∈ (Mapping.mapRange e.segments b.size start (stop+5)).toList,
      Store.read (bytes b) f 9 = prologue ∧
      Store.read (bytes b) (f+17) 3 = subtract ∧
      ∃ u, RunLoop b (f+20) (start+20) relrLoop e.relr (enter b f start bias s) u ∧
        RunLoop b (f+second) (start+second) relaLoop e.other u t ∧
        bytes b (f+stop) = 0xe9 ∧ rip = rebasedTarget b (f+stop+1) (start+stop+1) bias

private theorem no_writes (b : ByteArray) (e : Parsed) (bias initial : Nat)
    (direct : (e.relr.isNone && e.other.isNone) = true) : writes b e bias initial = [] := by
  obtain ⟨r,a⟩ := Bool.and_eq_true_iff.mp direct
  simp [writes,Option.isNone_iff_eq_none.mp r,Option.isNone_iff_eq_none.mp a,Relr.Elf.payload,readWords,walk]

/-- No byte of any machine store aliases an instruction or a table
byte. This includes unaligned RELA sites and wrap in either address. -/
def ReadOnly (b : ByteArray) (e : Parsed) (bias : Nat) (log : List Mixed.Action) : Prop :=
  ∀ r ∈ sources b e, ∀ a ∈ log, ∀ i < 8, ∀ j < r.2,
    Bootstrap.address a.site i ≠ Bootstrap.address bias (r.1+j)

theorem read_only {b e entry} (code : Code b e entry) (bias initial : Nat)
    (actions : writes b e bias initial = e.ops.map (translate bias)) :
    ReadOnly b e bias (writes b e bias initial) := by
  by_cases direct : (e.relr.isNone && e.other.isNone) = true
  · rw [no_writes b e bias initial direct]
    simp [ReadOnly]
  simp only [Code,direct] at code
  obtain ⟨_,_,_,_,_,_,_,_,_,separate⟩ := code
  intro r input op wrote i small j within
  rw [actions] at wrote
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp wrote
  obtain ⟨fits,away⟩ := separate r input
  obtain ⟨bounded,apart⟩ := away a member
  have same : Bootstrap.address (translate bias a).site i = Bootstrap.address bias (a.site+i) := by
    simp only [translate,Bootstrap.address,Nat.mod_add_mod,Nat.add_assoc]
  rw [same]
  intro eq
  have clash := (same_address (p := a.site+i) (q := r.1+j) (by omega) (by omega) bias).mp eq
  omega

theorem execute {b e entry} (ok : Code b e entry) (bias : Nat) (s : Reg) (empty : s.log = []) :
    ∃ t, Run b e bias (Bootstrap.address bias entry) s t ∧ t.sp = s.sp ∧ t.dx = s.dx ∧
      t.log = writes b e bias s.r8 := by
  unfold Code at ok
  by_cases direct : (e.relr.isNone && e.other.isNone) = true
  · simp only [direct,ite_true] at ok
    refine Exists.intro s (And.intro ?_ ⟨rfl,rfl,?_⟩)
    · simp only [Run,direct,ite_true]
      exact ⟨congrArg (Bootstrap.address bias) ok.symm,trivial⟩
    · exact empty.trans (no_writes b e bias s.r8 direct).symm
  simp only [direct] at ok
  obtain ⟨f,mapped,lea,imm,sub,first,second,jump,endAt,_⟩ := ok
  let initial := enter b f (number b 24 8) bias s
  have start : initial.ax = bias := by
    simp only [initial,enter,imm]
    omega
  obtain ⟨u,one,ax,dx,sp,log⟩ := relr first initial
  obtain ⟨t,two,_,dx',sp',log'⟩ := rela second u
  with_reducible refine ⟨t,?_,?_,?_,?_⟩
  · unfold Run
    dsimp only
    rw [ite_eq_right direct]
    refine ⟨f,?_,?_,?_,u,?_,?_,?_,?_⟩
    · exact mapped
    · exact lea
    · exact sub
    · exact one
    · exact two
    · exact jump
    rw [rebased,endAt]
  · simp only [sp',sp,initial,enter]
  · simp only [dx',dx,initial,enter]
  · rw [log',log,ax,start]
    simp only [initial,enter,empty,List.nil_append,writes]
    rfl

/-- The actual trace yields the ELF action schedule and its final
word memory. Keep the original stack and the ABI's finalizer register. -/
def Correct (b : ByteArray) (e : Parsed) (fs : Manifest) (entry : Nat) : Prop :=
  ∀ (bias : Nat) (s : Reg), s.log = [] → ∃ t, Run b e bias (Bootstrap.address bias entry) s t ∧
    t.sp = s.sp ∧ t.dx = s.dx ∧ t.log = e.ops.map (translate bias) ∧
    t.log.foldl (Bootstrap.store bias) (initialMemory b e bias) = Bootstrap.run b e bias s.r8 ∧
    ReadOnly b e bias t.log ∧ Outcome b e fs bias s.r8

theorem correct {b e fs entry} (verified : verifyRelative fs b)
    (parsed : Relr.Elf.parse b = .ok e) (code : check b entry) : Correct b e fs entry := by
  have cert : Code b e entry := by simpa only [check,parsed,decide_eq_true_eq] using code
  intro bias s empty
  obtain ⟨t,path,sp,dx,log⟩ := execute cert bias s empty
  have actions := schedule verified parsed bias s.r8
  refine ⟨t,path,sp,dx,log.trans actions,?_,?_,Bootstrap.result verified parsed bias s.r8⟩
  · exact congrArg (fun xs : List Mixed.Action => xs.foldl (Bootstrap.store bias) (initialMemory b e bias)) log
  · rw [log]
    exact read_only cert bias s.r8 actions

/-- In particular the destination is the selected user symbol, even
if range checking retried this job with GOT relaxation disabled. -/
theorem linked {opts : Options} {r : Request} {b : ByteArray} (pie : opts.pie)
    (made : Pic.link opts r = .ok b) :
    ∃ j l relax fs e, Pic.input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      manifest j l (LinkPlan.atId l (freshId j)) relax opts.pack = .ok fs ∧
      Relr.Elf.parse b = .ok e ∧ Correct b e fs (LinkPlan.target l j.start) := by
  obtain ⟨x,ready,_⟩ := LinkObjects.bind_read made
  obtain ⟨j,relax,inputs,mode,produced⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at produced
  obtain ⟨⟨plan,fs⟩,placed,same⟩ := LinkObjects.bind_read produced
  simp only [pure,Except.pure,Except.ok.injEq] at same
  subst x
  obtain ⟨l,_,spec,dest⟩ := pie_details placed
  obtain ⟨_,e,parsed,_⟩ := link_loaded ready made
  have valid := Pic.link_correct made
  simp only [Pic.check,ready,Bool.and_eq_true,Output.verified,Option.all_some] at valid
  refine ⟨j,l,relax,fs,e,inputs,mode,spec,parsed,?_⟩
  rw [← dest]
  exact correct valid.2.1 parsed valid.2.2

end LinkReference.Pic.X86
