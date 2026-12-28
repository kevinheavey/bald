import IndexedList
import DynScratchSplit
import DynPltExtra

/-! Omitted x86-64 retpoline and combined IBT sections. In normal x86
layout IBT requests use split tables. A direct PltLayout caller can
also use this non-split form. -/
namespace Relr.Dynamic.Variant.Plt
open PltX86 Store Scratch

inductive Style where
  | lazy | eager | combined
  deriving DecidableEq, Repr

def headerSize : Style → Nat
  | .lazy => 48
  | _ => 32

def stride : Style → Nat
  | .lazy => 32
  | _ => 16

def needs (s : Style) (n : Nat) :=
  Scratch.Mir.capacities (headerSize s) (stride s) n 24 false

def entryAt (v : Bases) (s : Style) (i : Nat) :=
  v.plt + (headerSize s + stride s*i)

def header (v : Bases) : Style → List Nat
  | .combined =>
    [243,15,30,250,65,83,255,53] ++ PltExtra.rel (v.got+8) (v.plt+12) ++
    [255,37] ++ PltExtra.rel (v.got+16) (v.plt+18) ++ List.replicate 14 204
  | s => PltExtra.headCode v.plt v.got (s == .eager)

def code (v : Bases) (s : Style) (i : Nat) :=
  let pc := entryAt v s i
  if s == .combined then
    [243,15,30,250,65,187] ++ octets 4 i ++ [255,37] ++ PltExtra.rel (slot v i) (pc+16)
  else PltExtra.entry v.plt pc (slot v i) i (s == .eager)

def cold (v : Bases) (i : Nat) : Style → Nat
  | .combined => v.plt
  | .lazy => entryAt v .lazy i + 17
  | .eager => 0

def fields (v : Bases) (s : Style) (i sym : Nat) (mark : Bool) :=
  Emit.Mir.fields (if s == .combined && mark then .ibtMarked v.got i sym v.plt
    else .jump v.got i sym)

theorem geometry (v : Bases) (s : Style) (i sym : Nat) (mark : Bool) :
    (header v s).length = headerSize s ∧ (code v s i).length = stride s ∧
    (octets 8 (cold v i s)).length = 8 ∧
    (serialize 8 false (fields v s i sym mark)).length = 24 ∧
    fields v s i sym mark = [slot v i,sym * 2^32 + 7,
      if s == .combined && mark then entryAt v s i+4 else 0] := by
  have pack : (sym <<< 32 ||| 7) = sym * 2^32 + 7 := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm sym,← Nat.two_pow_add_eq_or_of_lt (by decide : 7 < 2^32)]
  have layout : fields v s i sym mark = [slot v i,sym * 2^32 + 7,
      if s == .combined && mark then entryAt v s i+4 else 0] := by
    rw [fields]
    split
    · rename_i h
      simp at h
      rw [h.1]
      simp [Emit.Mir.fields,slot,entryAt,headerSize,stride,pack]
      omega
    · simp [Emit.Mir.fields,slot,pack]
      omega
  refine ⟨by cases s <;> rfl,by cases s <;> rfl,word_size 8 _ false,?_,layout⟩
  rw [byteSize,layout]
  rfl

private theorem little {x : Nat} (h : x < 2^32) : value (octets 4 x) = x := by
  exact octetsValue 4 x h

private theorem indirect {x p a : Nat} {bs : List Nat} (bias : Nat)
    (ok : fits x (p+a+4)) (bytes : (bs.drop a).take 4 = PltExtra.rel x (p+a+4)) :
    PltExtra.target (bias+p) bs a = bias+x := by
  unfold PltExtra.target PltExtra.operand
  rw [bytes,PltExtra.rel,little (x := disp x (p+a+4)) (Nat.mod_lt _ (by decide : 0 < 2^32)),
    Nat.add_assoc bias,Nat.add_assoc bias]
  exact displacement ok bias

def invoke (h e : List Nat) (p pc : Nat) (mem : Nat → Nat) (stack : List Nat) :=
  let dest := mem (PltExtra.target pc e 12)
  if dest == p then
    (mem (PltExtra.target p h 14),mem (PltExtra.target p h 8)::PltExtra.operand e 6::stack)
  else (dest,stack)

theorem combined (v : Bases) (bias i : Nat) (mem : Nat → Nat) (stack : List Nat)
    (a : fits (v.got+8) (v.plt+12)) (b : fits (v.got+16) (v.plt+18))
    (c : fits (slot v i) (entryAt v .combined i+16)) (small : i < 2^32) :
    invoke (header v .combined) (code v .combined i) (bias+v.plt)
        (bias+entryAt v .combined i) mem stack =
      if mem (bias+slot v i) = bias+v.plt then
        (mem (bias+(v.got+16)),mem (bias+(v.got+8))::i::stack)
      else (mem (bias+slot v i),stack) := by
  have h : PltExtra.target (bias+v.plt) (header v .combined) 8 = bias+(v.got+8) :=
    indirect bias a rfl
  have g : PltExtra.target (bias+v.plt) (header v .combined) 14 = bias+(v.got+16) :=
    indirect bias b rfl
  have k : PltExtra.target (bias+entryAt v .combined i) (code v .combined i) 12 = bias+slot v i :=
    indirect bias c rfl
  have j : PltExtra.operand (code v .combined i) 6 = i := little small
  simp [invoke,k,g,h,j]

def writes (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool) (syms : List Nat) :=
  Write.mk (p.pos p.got) (octets 8 dyn) :: Write.mk (p.pos p.code) (header v s) ::
  syms.indexed.flatMap fun (i,sym) =>
    [Write.mk (entryAt p.bases s i) (code v s i),
     Write.mk (p.pos p.got + (24+8*i)) (octets 8 (cold v i s)),
     Write.mk (p.pos p.rel + 24*i) (serialize 8 false (fields v s i sym marked))]

def run (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool) (syms : List Nat)
    (limit size : Nat) (f : File) :=
  p.run limit size f (fun scratch => some (queue scratch (writes p v s dyn marked syms)))

theorem copied (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool)
    (syms : List Nat) (limit size : Nat) (f : File) (valid : p.valid limit size) :
    run p v s dyn marked syms limit size f =
      (p.restore f (queue (p.seed f) (writes p v s dyn marked syms)),true) := by
  unfold run Scratch.Plan.run
  cases h : p.live with
  | nil => simp [Scratch.Mir.skip,Scratch.Plan.restore,p.same,h,Scratch.Plan.copy,queue]
  | cons => simp [Scratch.Mir.skip,Scratch.Mir.resume,valid]

theorem limits (p : Scratch.Plan) (s : Style) (n : Nat) (shape : p.needs = needs s n)
    (sep : p.distinct) :
    p.pos p.code + headerSize s + stride s*n ≤ p.pos p.got ∧
    p.pos p.got + 24 + 8*n ≤ p.pos p.rel ∧ p.pos p.rel+24*n ≤ p.total := by
  have h := p.room
  rw [shape] at h
  simp [needs,Scratch.Mir.capacities] at h
  simp [Scratch.Plan.pos,Scratch.Plan.total,Scratch.Plan.next,sep.1,sep.2.1,sep.2.2,Scratch.Mir.reuse]
  rw [Nat.mul_comm (stride s) n]
  omega

private theorem ranges (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool)
    (syms : List Nat) (w : Write) (mem : w ∈ writes p v s dyn marked syms) :
    (w = ⟨p.pos p.got,octets 8 dyn⟩ ∧ w.bytes.length = 8) ∨
    (w = ⟨p.pos p.code,header v s⟩ ∧ w.bytes.length = headerSize s) ∨
    ∃ i < syms.length,
      (w = ⟨p.pos p.code+(headerSize s+stride s*i),code v s i⟩ ∧ w.bytes.length = stride s) ∨
      (w = ⟨p.pos p.got+(24+8*i),octets 8 (cold v i s)⟩ ∧ w.bytes.length = 8) ∨
      (w = ⟨p.pos p.rel+24*i,serialize 8 false (fields v s i (syms[i]?.getD 0) marked)⟩ ∧
        w.bytes.length = 24) := by
  simp only [writes,List.mem_cons] at mem
  rcases mem with rfl|rfl|h
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,(geometry v s 0 0 marked).1⟩)
  obtain ⟨⟨i,sym⟩,mem,store⟩ := List.mem_flatMap.mp h
  have idx : syms[i]? = some sym := List.mem_indexed_iff_getElem?.mp mem
  obtain ⟨_,hi,hw,hr,_⟩ := geometry v s i sym marked
  refine .inr (.inr ⟨i,(List.mem_indexed mem).1,?_⟩)
  rw [idx]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at store
  rcases store with rfl|rfl|rfl
  · exact .inl ⟨rfl,hi⟩
  · exact .inr (.inl ⟨rfl,hw⟩)
  · exact .inr (.inr ⟨rfl,hr⟩)

set_option maxHeartbeats 2500000 in
theorem independent (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool)
    (syms : List Nat) (shape : p.needs = needs s syms.length) (sep : p.distinct) :
    let ws := writes p v s dyn marked syms
    ∀ w ∈ ws, w.offset+w.bytes.length ≤ p.total ∧
      ∀ z ∈ ws, z ≠ w → z.offset+z.bytes.length ≤ w.offset ∨ w.offset+w.bytes.length ≤ z.offset := by
  have bounds := limits p s _ shape sep
  -- Keep the stride symbolic so each pair of writes needs just one separation proof.
  have step {i j : Nat} (lt : i < j) : stride s*i + stride s ≤ stride s*j := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  intro ws w hw
  have a := ranges p v s dyn marked syms w hw
  constructor
  · rcases a with ⟨rfl,h⟩|⟨rfl,h⟩|⟨i,hi,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩ <;>
      rw [h] <;> dsimp only
    all_goals first | omega | have := step hi; omega
  intro z hz ne
  have b := ranges p v s dyn marked syms z hz
  rcases a with ⟨rfl,h⟩|⟨rfl,h⟩|⟨i,hi,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩ <;>
    rcases b with ⟨rfl,g⟩|⟨rfl,g⟩|⟨j,hj,⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩⟩ <;>
    simp only [h,g] <;> try contradiction
  all_goals try have leftBound := step hi
  all_goals try have rightBound := step hj
  all_goals try omega
  all_goals rcases Nat.lt_trichotomy i j with lt|rfl|gt
  all_goals first | contradiction | have := step lt; omega | have := step gt; omega

private theorem exactRead (f : File) (ws : List Write) (w : Write) (hw : w ∈ ws)
    (sep : ∀ z ∈ ws, z ≠ w → z.offset+z.bytes.length ≤ w.offset ∨ w.offset+w.bytes.length ≤ z.offset) :
    read (queue f ws) w.offset w.bytes.length = w.bytes := by
  induction ws generalizing f with
  | nil => cases hw
  | cons z zs ih =>
    by_cases h : w ∈ zs
    · rw [queue_cons]
      exact ih _ h (fun a ha => sep a (List.mem_cons_of_mem _ ha))
    · have e := (List.mem_cons.mp hw).resolve_right h
      subst z
      apply read_last _ [] zs
      intro u hu
      exact sep u (List.mem_cons_of_mem _ hu) (fun eq => h (eq ▸ hu))

/-- Every in-section code, GOT or RELA write survives copy-back.
No space in the output file is needed for an omitted section. -/
theorem physical (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool)
    (syms : List Nat) (limit size : Nat) (f : File) (valid : p.valid limit size)
    (shape : p.needs = needs s syms.length) (distinct : p.distinct) (sep : p.separate p.disk)
    (i : Nat) (live : i ∈ p.live) (k : Nat) (bs : List Nat)
    (store : Write.mk (p.pos i+k) bs ∈ writes p v s dyn marked syms)
    (bounds : k + bs.length ≤ (p.sec i).size) :
    read (run p v s dyn marked syms limit size f).1 (p.disk i+k) bs.length = bs := by
  rw [copied p v s dyn marked syms limit size f valid]
  rw [p.restored _ _ sep live k bs.length bounds]
  exact exactRead _ _ _ store ((independent p v s dyn marked syms shape distinct _ store).2)

/-- A role may be omitted regardless of its notional file offset or size. -/
def roomFor (p : Scratch.Plan) (s : Style) (n : Nat) :=
  (p.code ∈ p.live → headerSize s + stride s*n ≤ (p.sec p.code).size) ∧
  (p.got ∈ p.live → 24+8*n ≤ (p.sec p.got).size) ∧
  (p.rel ∈ p.live → 24*n ≤ (p.sec p.rel).size)

theorem stored (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool)
    (syms : List Nat) (limit size : Nat) (f : File) (valid : p.valid limit size)
    (shape : p.needs = needs s syms.length) (distinct : p.distinct) (sep : p.separate p.disk)
    (room : roomFor p s syms.length) :
    let out := (run p v s dyn marked syms limit size f).1
    (p.code ∈ p.live → read out (p.disk p.code) (headerSize s) = header v s) ∧
    (p.got ∈ p.live → read out (p.disk p.got) 8 = octets 8 dyn) ∧
    ∀ i sym, syms[i]? = some sym →
      (p.code ∈ p.live → read out (p.disk p.code+(headerSize s+stride s*i)) (stride s) =
        code v s i) ∧
      (p.got ∈ p.live → read out (p.disk p.got+(24+8*i)) 8 = octets 8 (cold v i s)) ∧
      (p.rel ∈ p.live → read out (p.disk p.rel+24*i) 24 =
        serialize 8 false (fields v s i sym marked)) := by
  have phys := physical p v s dyn marked syms limit size f valid shape distinct sep
  refine ⟨?_,?_,?_⟩
  · intro live
    have len := (geometry v s 0 0 marked).1
    rw [← len]
    exact phys _ live 0 _ (by simp [writes]) (by have h := room.1 live; omega)
  · intro live
    exact phys _ live 0 (octets 8 dyn) (by simp [writes])
      (by have h := room.2.1 live; change 0+8 ≤ _; omega)
  intro i sym index
  have mem : (i,sym) ∈ syms.indexed := List.mem_indexed_iff_getElem?.mpr index
  have lt := (List.mem_indexed mem).1
  obtain ⟨_,len,word,row,_⟩ := geometry v s i sym marked
  have scaled := Nat.mul_le_mul_left (stride s) lt
  rw [Nat.mul_succ] at scaled
  refine ⟨?_,?_,?_⟩
  · intro live
    conv => lhs; arg 3; rw [← len]
    apply phys _ live (headerSize s + stride s*i)
    · simp only [writes,List.mem_cons]
      exact .inr (.inr (List.mem_flatMap.mpr ⟨(i,sym),mem,by simp [entryAt,Scratch.Plan.bases]⟩))
    · have h := room.1 live
      omega
  · intro live
    conv => lhs; arg 3; rw [← word]
    apply phys _ live
    · simp only [writes,List.mem_cons]
      exact .inr (.inr (List.mem_flatMap.mpr ⟨(i,sym),mem,by simp⟩))
    · have h := room.2.1 live
      omega
  · intro live
    conv => lhs; arg 3; rw [← row]
    apply phys _ live
    · simp only [writes,List.mem_cons]
      exact .inr (.inr (List.mem_flatMap.mpr ⟨(i,sym),mem,by simp⟩))
    · have h := room.2.2 live
      omega

def reachable (v : Bases) (s : Style) (i : Nat) : Prop :=
  let pc := entryAt v s i
  match s with
  | .lazy => fits (slot v i) (pc+7) ∧ fits (v.plt+32) (pc+12) ∧ fits (v.plt+18) (pc+17) ∧
      fits v.plt (pc+27) ∧ i < 2^31 ∧ fits (v.got+8) (v.plt+6) ∧ fits (v.got+16) (v.plt+13)
  | .eager => fits (slot v i) (pc+7) ∧ fits v.plt (pc+12)
  | .combined => fits (v.got+8) (v.plt+12) ∧ fits (v.got+16) (v.plt+18) ∧
      fits (slot v i) (pc+16) ∧ i < 2^32

theorem dispatch (p : Scratch.Plan) (v : Bases) (s : Style) (dyn : Nat) (marked : Bool)
    (syms : List Nat) (limit size : Nat) (f : File) (valid : p.valid limit size)
    (shape : p.needs = needs s syms.length) (distinct : p.distinct) (sep : p.separate p.disk)
    (room : roomFor p s syms.length) (live : p.code ∈ p.live) (i sym : Nat)
    (index : syms[i]? = some sym) (reach : reachable v s i)
    (bias : Nat) (mem : Nat → Nat) (stk : List Nat) :
    let out := (run p v s dyn marked syms limit size f).1
    let h := read out (p.disk p.code) (headerSize s)
    let e := read out (p.disk p.code+(headerSize s+stride s*i)) (stride s)
    let pc := bias+entryAt v s i
    (if s == .combined then some (invoke h e (bias+v.plt) pc mem stk)
     else PltExtra.dispatch h e (bias+v.plt) pc (s == .eager) mem stk) =
    (if s ≠ .eager ∧ mem (bias+slot v i) = bias+cold v i s then
      some (mem (bias+(v.got+16)),mem (bias+(v.got+8))::i::stk)
     else some (mem (bias+slot v i),stk)) := by
  obtain ⟨head,_,entries⟩ := stored p v s dyn marked syms limit size f valid shape distinct sep room
  dsimp only
  rw [head live,(entries i sym index).1 live]
  cases s with
  | lazy =>
    obtain ⟨a,b,c,d,hi,u,w⟩ := reach
    simpa [code,header,cold,Nat.add_assoc] using! PltExtra.lazyCall bias a b c d hi u w mem stk
  | eager =>
    simpa [code,header] using PltExtra.eager i bias v.got reach.1 reach.2 mem stk
  | combined =>
    obtain ⟨a,b,c,hi⟩ := reach
    by_cases hit : mem (bias+slot v i) = bias+v.plt <;>
      simp [combined v bias i mem stk a b c hi,cold,hit]

end Relr.Dynamic.Variant.Plt
