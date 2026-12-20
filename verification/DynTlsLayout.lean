import DynTlsLayoutMir
import DynRuntimeTls

/-! ELF64 TLS layout from the section walk through the static address
calculation and the initialized and zero-filled ranges of the template. -/
namespace Relr.Dynamic.TlsLayout
open Mir

def eligible (lld : Bool) (s : Section) :=
  s.flags &&& 1024 ≠ 0 ∧ (s.size ≠ 0 ∨ lld ∧ s.inputs)

theorem selection (lld : Bool) (s : Section) :
    (chosen lld s ↔ eligible lld s) ∧
    (reserves lld s ↔ eligible lld s ∧ (s.inputs ∨ s.nobits ∨ lld)) := by
  cases lld <;> cases a : s.inputs <;> cases b : s.nobits <;>
    by_cases size : s.size = 0 <;>
    simp [eligible,chosen,reserves,present,a,b,size]

variable {lld : Bool} {xs : List Section} {h : Header} {s : Section} {a : Acc}

theorem absent : layout lld xs = none ↔ ∀ s ∈ xs, ¬eligible lld s := by
  unfold layout
  have mem (s : Section) : s ∈ xs.filter (chosen lld) ↔ s ∈ xs ∧ eligible lld s := by
    simp [(selection lld s).1]
  cases e : xs.filter (chosen lld) with
  | nil =>
    exact ⟨fun _ s hm he => by have k := (mem s).mpr ⟨hm,he⟩; rw [e] at k; contradiction,fun _ => rfl⟩
  | cons x rest =>
    have hx := (mem x).mp (by rw [e]; simp)
    exact ⟨by simp,fun bad => False.elim (bad _ hx.1 hx.2)⟩

/-- The first minimum address supplies both the load address and file
offset. Each of the three upper bounds is the least possible bound. -/
structure Bounds (ys : List Section) (a : Acc) : Prop where
  first : ∃ pre s post, ys = pre ++ s::post ∧
    s.addr = a.vaddr ∧ s.lma = a.paddr ∧ s.offset = a.offset ∧
    ∀ q ∈ pre, a.vaddr < q.addr
  ranges : ∀ s ∈ ys, a.vaddr ≤ s.addr ∧ s.addr+s.size ≤ a.memEnd ∧
    s.align ≤ a.align ∧ (s.nobits = false → s.addr+s.size ≤ a.fileEnd)
  align : 1 ≤ a.align
  file : a.fileEnd ≤ a.memEnd
  tight : ∀ m f n, 1 ≤ n →
    (∀ s ∈ ys, s.addr+s.size ≤ m ∧ s.align ≤ n ∧ (s.nobits = false → s.addr+s.size ≤ f)) →
    a.memEnd ≤ m ∧ a.fileEnd ≤ f ∧ a.align ≤ n

private theorem singleton (s : Section) : Bounds [s] (advance (initial s) s) := by
  refine ⟨⟨[],s,[],by simp [advance,initial]⟩,?_,?_,?_,?_⟩
  all_goals cases h : s.nobits <;> simp [advance,initial,h] <;> intros <;> omega

private theorem grow {ys : List Section} (ok : Bounds ys a) (s : Section) :
    Bounds (ys ++ [s]) (advance a s) := by
  refine ⟨?_,?_,Nat.le_trans ok.align (Nat.le_max_left ..),?_,?_⟩
  · by_cases smaller : s.addr < a.vaddr
    · refine ⟨ys,s,[],rfl,by simp [advance,smaller],by simp [advance,smaller],
        by simp [advance,smaller],?_⟩
      intro q hq
      simpa [advance,smaller] using Nat.lt_of_lt_of_le smaller (ok.ranges q hq).1
    · obtain ⟨pre,x,post,e,addr,load,off,before⟩ := ok.first
      exact ⟨pre,x,post++[s],by simp [e],by simp [advance,smaller,addr],
        by simp [advance,smaller,load],by simp [advance,smaller,off],by simpa [advance,smaller]⟩
  · intro q hq
    rcases List.mem_append.mp hq with old|last
    · have r := ok.ranges q old
      cases h : q.nobits <;> cases b : s.nobits <;> simp [h,b,advance] at r ⊢ <;> split <;> omega
    · obtain rfl := List.mem_singleton.mp last
      cases h : q.nobits <;> simp [advance,h] <;> split <;> omega
  · have hf := ok.file
    simp only [advance]; split <;> omega
  · intro m f n pos upper
    have old := ok.tight m f n pos (fun q hq => upper q (List.mem_append_left _ hq))
    have last := upper s (by simp)
    cases h : s.nobits <;> simp [h,advance] at last ⊢ <;> omega

private theorem walked {ys : List Section} (ok : Bounds ys a) (rest : List Section) :
    Bounds (ys ++ rest) (rest.foldl advance a) := by
  induction rest generalizing a ys with
  | nil => simpa
  | cons s ss ih => simpa using ih (grow ok s)

theorem envelope (out : layout lld xs = some h) :
    ∃ a, Bounds (xs.filter (chosen lld)) a ∧ h = finish a ∧
      a.vaddr ≤ a.memEnd ∧ h.filesz ≤ h.memsz ∧ h.vaddr+h.memsz = a.memEnd := by
  unfold layout at out
  cases e : xs.filter (chosen lld) with
  | nil => simp [e] at out
  | cons s ss =>
    rw [e] at out
    cases out
    have ok := walked (singleton s) ss
    have first := ok.ranges s (by simp)
    have file := ok.file
    refine ⟨_,ok,rfl,?_⟩
    simp only [finish,List.foldl_cons] at *
    omega

theorem ranges (out : layout lld xs = some h) (mem : s ∈ xs) (yes : eligible lld s) :
    h.vaddr ≤ s.addr ∧ s.addr+s.size ≤ h.vaddr+h.memsz ∧ s.align ≤ h.align ∧
    (s.nobits = false → s.addr+s.size ≤ h.vaddr+h.filesz) := by
  obtain ⟨a,ok,rfl,_,_,top⟩ := envelope out
  have sub := ok.ranges s (List.mem_filter.mpr ⟨mem,(selection lld s).1.mpr yes⟩)
  simp only [finish] at *
  cases h : s.nobits <;> simp [h] at sub ⊢ <;> omega

/-- Same low-mask identity as LinkAllocation.mask_down. The TLS path
adds with wrapping semantics before clearing the alignment bits. -/
private theorem mask {x n : Nat} (small : x < limit) :
    x &&& ((limit-1) ^^^ (2^n-1)) = x - x % 2^n := by
  rw [limit,Nat.and_xor_distrib_left,Nat.and_two_pow_sub_one_of_lt_two_pow small,Nat.and_two_pow_sub_one_eq_mod]
  have e := Nat.div_add_mod x (2^n)
  have high : x - x % 2^n = 2^n * (x / 2^n) := by omega
  rw [high]
  apply Nat.eq_of_testBit_eq
  intro i
  have h := Nat.testBit_two_pow_mul_add (x / 2 ^ n) (Nat.mod_lt x (Nat.two_pow_pos n)) i
  rw [e] at h
  rw [Nat.testBit_xor,Nat.testBit_two_pow_mul,h]
  by_cases low : i < n
  · simp [low,Nat.not_le_of_lt low]
  · simp [low,Nat.le_of_not_lt low]

theorem rounded (x n : Nat) :
    roundUp x (2^n) = (let y := (x+(2^n-1)) % limit; y - y % 2^n) := by
  exact mask (Nat.mod_lt _ (by decide))

/-- Variant II chooses the least aligned address at or above the
exclusive memory end. Neither p_vaddr nor p_memsz must be aligned. -/
theorem placement (h : Header) {n : Nat} (pow : h.align = 2^n)
    (width : h.vaddr+h.memsz+(h.align-1) < limit) :
    h.vaddr+h.memsz ≤ threadPointer h ∧ threadPointer h < h.vaddr+h.memsz+h.align ∧
    threadPointer h % h.align = 0 ∧ threadPointer h < limit ∧
    ∀ y, h.vaddr+h.memsz ≤ y → y % h.align = 0 → threadPointer h ≤ y := by
  let top := h.vaddr+h.memsz+(h.align-1)
  have exactTP : threadPointer h = top-top%h.align := by
    unfold threadPointer; simp only [top]
    rw [pow,rounded]
    rw [pow] at width
    simp only [Nat.mod_eq_of_lt width]
  have pos : h.align > 0 := by rw [pow]; exact Nat.two_pow_pos _
  have r := Nat.mod_lt top pos
  have lo : h.vaddr+h.memsz ≤ threadPointer h := by simp only [top] at *; omega
  have hi : threadPointer h < h.vaddr+h.memsz+h.align := by simp only [top] at *; omega
  have aligned : threadPointer h % h.align = 0 := by
    have e : threadPointer h = h.align * (top / h.align) := by
      have := Nat.div_add_mod top h.align
      omega
    rw [e,Nat.mul_mod_right]
  refine ⟨lo,hi,aligned,by omega,?_⟩
  intro y ge hy
  by_cases short : y < threadPointer h
  · have hmod : threadPointer h % h.align = threadPointer h-y := by
      calc
        _ = (y + (threadPointer h-y)) % h.align := by rw [Nat.add_sub_of_le (by omega : y ≤ threadPointer h)]
        _ = _ := by rw [← Nat.mod_add_mod,hy,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

def segment (h : Header) : Mapping.Segment := ⟨7,h.offset,h.vaddr,h.filesz,h.memsz⟩

theorem serialized (h : Header) (fit : ∀ x ∈ [h.offset,h.vaddr,h.paddr,h.filesz,h.memsz,h.align],
    x < limit) :
    (programHeader h).length = 56 ∧
    readWords 4 false 2 ((programHeader h).take 8) = [7,4] ∧
    readWords 8 false 6 ((programHeader h).drop 8) =
      [h.offset,h.vaddr,h.paddr,h.filesz,h.memsz,h.align] := by
  exact ⟨rfl,rfl,readSerialized 8 false [h.offset,h.vaddr,h.paddr,h.filesz,h.memsz,h.align] fit⟩

/-- A byte of an initialized section is supplied by the file offset
computed from the section placement, and after relocation by its VMA. -/
theorem initialized (out : layout lld xs = some h) (mem : s ∈ xs) (yes : eligible lld s)
    (data : s.nobits = false) (line : s.offset = h.offset+(s.addr-h.vaddr))
    (file : ByteArray) (m : Store.File) (bias i : Nat) (hi : i < s.size) :
    let j := s.addr-h.vaddr+i
    j < h.filesz ∧
    (Tls.template file (segment h))[j]? = some (Elf.bytes file (s.offset+i)) ∧
    (Runtime.postTemplate m bias (segment h))[j]? = some (m (bias+s.addr+i)) := by
  obtain ⟨lo,top,_,disk⟩ := ranges out mem yes
  have edge := disk data
  let j := s.addr-h.vaddr+i
  have jm : j < (segment h).memsz := by simp only [segment,j]; omega
  have jf : j < (segment h).filesz := by simp only [segment,j]; omega
  refine ⟨jf,?_,?_⟩
  · rw [Tls.template_exact file _ _ jm,ite_eq_left jf]
    simp only [segment,j,line,Nat.add_assoc]
  · rw [Runtime.post_byte m bias _ _ jm,ite_eq_left jf]
    simp only [segment,j]
    rw [show bias+h.vaddr+(s.addr-h.vaddr+i) = bias+s.addr+i by omega]

theorem zero_fill (out : layout lld xs = some h) (mem : s ∈ xs) (yes : eligible lld s)
    (tail : h.vaddr+h.filesz ≤ s.addr)
    (file : ByteArray) (m : Store.File) (bias i : Nat) (hi : i < s.size) :
    let j := s.addr-h.vaddr+i
    s.nobits = true ∧ j < h.memsz ∧
    (Tls.template file (segment h))[j]? = some 0 ∧
    (Runtime.postTemplate m bias (segment h))[j]? = some 0 := by
  obtain ⟨lo,top,_,disk⟩ := ranges out mem yes
  let j := s.addr-h.vaddr+i
  have jm : j < (segment h).memsz := by simp only [segment,j]; omega
  have jf : ¬ j < (segment h).filesz := by simp only [segment,j]; omega
  refine ⟨?_,jm,?_,?_⟩
  · cases e : s.nobits
    · have := disk e; omega
    · rfl
  · rw [Tls.template_exact file _ _ jm,ite_eq_right jf]
  · rw [Runtime.post_byte m bias _ _ jm,ite_eq_right jf]

private theorem maximum (ns : List Nat) (start n : Nat) :
    ns.foldl max start ≤ n ↔ start ≤ n ∧ ∀ i ∈ ns, i ≤ n := by
  induction ns generalizing start with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.max_le,and_assoc]

/-- For an LLD script, use file offsets of nonempty allocated initialized sections
through the last TLS section. Clip any contribution at the memory end. -/
theorem scripted (lo hi start n : Nat) (throughLast : List Section) :
    scriptSize lo hi start throughLast ≤ n ↔
      ∀ s ∈ throughLast, s.nobits = false → s.size ≠ 0 → s.flags &&& 2 ≠ 0 → lo ≤ s.addr →
        s.addr < hi → s.offset+min s.size (hi-s.addr) ≤ start+n := by
  unfold scriptSize
  rw [Nat.sub_le_iff_le_add,Nat.add_comm n,maximum]
  simp only [Nat.le_add_right,true_and,List.forall_mem_map,List.mem_filter]
  constructor
  · intro h s mem store nonempty alloc left right
    exact h s ⟨mem,by simp [includeFile,store,nonempty,alloc,left,right]⟩
  · rintro h s ⟨mem,cond⟩
    cases e : s.nobits <;> simp [includeFile,e] at cond
    exact h _ mem e cond.1 cond.2.1 cond.2.2.1 cond.2.2.2

theorem dispatch (lld shared executable : Bool) (tp base : Nat) :
    widths = [4,8,4,8] ∧ dtpBase lld shared executable tp base =
      if !lld && !shared && executable then tp else base := by
  cases lld <;> cases shared <;> cases executable <;> exact ⟨rfl,rfl⟩

def block (h : Header) (m : Store.File) (bias tp id : Nat) : Tls.Block :=
  ⟨tp,id,threadPointer h-h.vaddr,Runtime.postTemplate m bias (segment h)⟩

/-- The static block uses the exact TP displacement from the section
walk. The ordinary TLS loader accepts the block and installs its bytes. -/
theorem staticBlock (out : layout lld xs = some h) {n : Nat} (pow : h.align = 2^n)
    (width : h.vaddr+h.memsz+(h.align-1) < limit)
    (m : Store.File) (bias tp id : Nat) (idok : 0 < id ∧ id < limit)
    (enough : threadPointer h-h.vaddr ≤ tp) (word : tp < limit) :
    let x := block h m bias tp id
    Tls.layout [x] ∧ x.init.length = h.memsz ∧
      Store.read (Tls.initialMemory m [x]) x.base h.memsz = x.init := by
  have low := (placement h pow width).1
  obtain ⟨_,_,_,_,fit,_⟩ := envelope out
  let x := block h m bias tp id
  have len : x.init.length = h.memsz := Runtime.post_size m bias (segment h) fit
  have ok : Tls.layout [x] := by
    simp [Tls.layout,len]
    change (0 < id ∧ id < limit ∧ tp < limit ∧ threadPointer h-h.vaddr ≤ tp ∧
      h.memsz ≤ threadPointer h-h.vaddr)
    omega
  exact ⟨ok,len,by simpa only [len] using Tls.initialized ok (by simp : x ∈ [x]) m⟩

/-- TP and DTP fields produced for a defined ordinary TLS symbol yield
the same address as GD, IE and TLSDESC in the loader model. Addends are
arbitrary 64-bit bit patterns, including negative displacements. -/
theorem offsetAgreement (h : Header) (m : Store.File) (bias tp id v a resolver : Nat)
    (start : h.vaddr ≤ threadPointer h) (width : threadPointer h < limit)
    (ok : Tls.layout [block h m bias tp id])
    (live : Tls.dtpoff v a < (block h m bias tp id).init.length) :
    let x := block h m bias tp id
    let symbol := h.vaddr+v
    let offset := tpOff symbol a (threadPointer h)
    let dyn := dtpOff symbol a h.vaddr
    dyn = Tls.dtpoff v a ∧ offset = Tls.tpoff x v a ∧
    relaxedLld symbol (limit-4) (threadPointer h) = tpOff symbol 0 (threadPointer h) ∧
    Tls.ie tp offset = x.base+dyn ∧
    Tls.gd [x] tp (Tls.dtpmod x) dyn = some (x.base+dyn) ∧
    Tls.runDesc resolver tp (resolver,offset) = some (x.base+dyn) := by
  let x := block h m bias tp id
  obtain ⟨gd,ie,desc⟩ := Tls.addresses ok (by simp : x ∈ [x]) resolver v a live
  have dtp : dtpOff (h.vaddr+v) a h.vaddr = Tls.dtpoff v a := by
    unfold dtpOff Tls.dtpoff limit at *
    omega
  have tpo : tpOff (h.vaddr+v) a (threadPointer h) = Tls.tpoff x v a := by
    simp only [tpOff,Tls.tpoff,x,block,limit] at *
    omega
  refine ⟨dtp,tpo,?_,?_,?_,?_⟩
  · simp only [relaxedLld,tpOff,limit] at *
    omega
  · rw [dtp,tpo]; exact ie
  · rw [dtp]; exact gd
  · rw [dtp,tpo]; exact desc

/-- Section-end additions, the final subtraction and all serialized
words stay in range under section-local checks. The maximum alignment
is itself a power of two. -/
theorem width (out : layout lld xs = some h)
    (checked : ∀ s ∈ xs, eligible lld s → s.addr+s.size < limit ∧
      s.lma < limit ∧ s.offset < limit ∧ s.align < limit ∧ ∃ n, s.align = 2^n) :
    h.vaddr+h.memsz < limit ∧ (∃ n, h.align = 2^n) ∧
    ∀ x ∈ [h.offset,h.vaddr,h.paddr,h.filesz,h.memsz,h.align], x < limit := by
  obtain ⟨a,ok,rfl,lo,_,_⟩ := envelope out
  have localBound := fun s (hs : s ∈ xs.filter (chosen lld)) =>
    checked s (List.mem_filter.mp hs).1 ((selection lld s).1.mp (List.mem_filter.mp hs).2)
  have big : 1 < limit := by decide
  have maxima := ok.tight (limit-1) (limit-1) (limit-1) (by omega) (by
    intro s hs
    have b := localBound s hs
    exact ⟨by omega,by omega,fun _ => by omega⟩)
  obtain ⟨pre,first,post,e,addr,lma,off,_⟩ := ok.first
  have firstBound := localBound first (by rw [e]; simp)
  have power : ∃ n, a.align = 2^n := by
    by_cases one : a.align = 1
    · exact ⟨0,one⟩
    apply Classical.byContradiction
    intro no
    have pos := ok.align
    have reduced := ok.tight a.memEnd a.fileEnd (a.align-1) (by omega) (by
      intro s hs
      obtain ⟨_,range,bound,file⟩ := ok.ranges s hs
      refine ⟨range,?_,file⟩
      obtain ⟨n,eq⟩ := (localBound s hs).2.2.2.2
      have ne : s.align ≠ a.align := fun h => no ⟨n,h ▸ eq⟩
      omega)
    omega
  refine ⟨by simp only [finish]; omega,power,?_⟩
  intro x hx
  simp [finish] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Linear file placement of initialized sections suffices to bound
the complete file template, including alignment holes. -/
theorem fileBound (out : layout lld xs = some h) (size : Nat) (start : h.offset ≤ size)
    (fits : ∀ s ∈ xs, eligible lld s → s.nobits = false →
      s.offset = h.offset+(s.addr-h.vaddr) ∧ s.offset+s.size ≤ size) :
    h.offset+h.filesz ≤ size := by
  obtain ⟨a,ok,rfl,_,_,_⟩ := envelope out
  have tight := ok.tight a.memEnd (a.vaddr+(size-a.offset)) a.align ok.align (by
    intro s hs
    obtain ⟨left,r,align,_⟩ := ok.ranges s hs
    refine ⟨r,align,fun init => ?_⟩
    obtain ⟨mem,sel⟩ := List.mem_filter.mp hs
    have room := fits s mem ((selection lld s).1.mp sel) init
    simp only [finish] at room
    omega)
  simp only [finish] at start ⊢
  omega

def extend32 (x : Nat) := if x < 2^31 then x else x + (2^64-2^32)

/-- Exact successful signed 32-bit truncation condition on an i64
bit pattern, covering both positive and negative displacements. -/
theorem signed32 (x : Nat) (fit : x < limit) :
    extend32 (x % 2^32) = x ↔ x < 2^31 ∨ 2^64-2^31 ≤ x := by
  unfold limit at fit
  unfold extend32
  split <;> omega

end Relr.Dynamic.TlsLayout
