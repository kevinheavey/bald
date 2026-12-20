import IndexedList
import DynMerge
import DynFlowInput
import DynPlace

/-! The output planner receives ET_REL sections, a linker policy and the script
claim sequence. Its offsets and groups are independent of the output file. -/
namespace Relr.Dynamic.Merge
open Elf Flow.Input

def flagsAt (b : ByteArray) (s : Section) :=
  number b (number b 40 8 + s.idx*64 + 8) 8

def alignAt (b : ByteArray) (s : Section) :=
  number b (number b 40 8 + s.idx*64 + 48) 8

def source (f : Nat) (b : ByteArray) (s : Section) : Input :=
  ⟨f,s.idx,s.name,flagsAt b s,s.kind,max (alignAt b s) 1,s.size,0,s.off⟩

def ordinary (x : Input) : Bool :=
  x.size != 0 && x.flags &&& 2 != 0 && [1,8].contains x.kind && x.flags &&& 0x80000010 == 0

def inputs (bs : List ByteArray) : Except String (List Input) := do
  let chunks ← bs.indexed.mapM fun (f,b) => do
    let ss ← sections b true
    return (ss.map (source f b)).filter ordinary
  return chunks.flatten

def outputs (rs : List Rule) (xs : List Claim) := (bins rs xs).map (bucket xs)

def flags (xs : List Claim) := xs.foldl (fun (f : Nat) (x : Claim) => f ||| x.input.flags) 0

def nobits (xs : List Claim) := xs.all (·.input.kind == 8)

def geometry (inc relro : Bool) (xs : List Claim) : Place.Input :=
  ⟨size inc 0 xs,alignment xs,flags xs,nobits xs,relro,false⟩

def plan (lld : Bool) (rs : List Rule) (bs : List ByteArray) : Except String (List Claim) := do
  let xs ← inputs bs
  return xs.filterMap (route lld rs)

theorem decisions {lld : Bool} {rs : List Rule} {bs : List ByteArray} {xs : List Claim}
    (ok : plan lld rs bs = .ok xs) :
    ∃ raw, inputs bs = .ok raw ∧ xs = raw.filterMap (route lld rs) ∧
    ∀ n x, x ∈ bucket xs n ↔ x.out = n ∧ ∃ s ∈ raw, route lld rs s = some x := by
  unfold plan at ok
  obtain ⟨raw,src,h⟩ := Dir.bound ok
  cases h
  refine ⟨raw,src,rfl,?_⟩
  intro n x
  rw [members,List.mem_filterMap,and_comm]

/-- A successful walk on derived output sections implies in-range, aligned
virtual addresses and linear file positions for every packed input. -/
theorem positioned {inc : Bool} {xs : List Claim} {config : Place.Config}
    {s t : Place.State} {all : List Place.Input} {result : List Place.Row}
    {row : Place.Row} {relro : Bool} {r : Slot}
    (state : Place.Coherent config s)
    (walk : Place.walk config s all = some (result,t))
    (inRun : (geometry inc relro xs,row) ∈ all.zip result)
    (ok : valid inc 0 xs) (member : r ∈ pack inc 0 xs) :
    (row.v + r.start) % r.claim.input.align = 0 ∧
    row.v + r.start + r.claim.len < 2^64 ∧
    (nobits xs = false → row.f+r.start+config.base = row.v+r.start+config.offset ∧
      row.f+r.start+r.claim.len ≤ t.f) := by
  obtain ⟨_,_,_,_,h⟩ := Place.stream state walk
  obtain ⟨al,_,bound,_,file⟩ := h _ inRun
  have last := ((extent ok).2.2 r member).2.2
  dsimp only [geometry,Place.bound] at al bound file
  refine ⟨rebasing ok al member,by omega,?_⟩
  intro backed
  obtain ⟨_,eq,endF⟩ := file backed
  have e := endF rfl
  constructor <;> omega

def sameBytes (bs : List ByteArray) (b : ByteArray) (s : Section) (r : Slot) := Id.run do
  let x := r.claim.input
  if x.kind == 8 then return true
  let some src := bs[x.file]? | return false
  return x.off+x.size ≤ src.size && r.start+x.size ≤ s.size &&
    (List.range x.size).all fun k =>
      number src (x.off+k) 1 == number b (s.off+r.start+k) 1

def padded (gnu : Bool) (n : Name) (addr len : Nat) : Nat :=
  if gnu && n == str ".bss" then
    let top := addr+len+7
    top-top%8-addr
  else len

theorem tail_space (gnu : Bool) (n : Name) (addr len : Nat) :
    len ≤ padded gnu n addr len ∧ padded gnu n addr len < len+8 ∧
      (gnu → n = str ".bss" → (addr+padded gnu n addr len) % 8 = 0) := by
  unfold padded
  split
  · dsimp only; omega
  · rename_i h
    exact ⟨Nat.le_refl _,by omega,by intro g e; simp [g,e] at h⟩

def reportedAlign (lld : Bool) (rs : List Rule) (n : Name) (xs : List Claim) :=
  let tls := fun k => (flags (bucket xs k) &&& 1024) != 0
  if !lld && (bins rs xs).find? tls == some n then
    alignment (xs.filter (fun x => x.input.flags &&& 1024 != 0))
  else alignment (bucket xs n)

def nop (n : Nat) := if n == 0 then [] else Rust.nops.getD (n-1) []

def fill (code trap : Bool) (len : Nat) : Name :=
  if !code then List.replicate len 0
  else if trap then List.replicate len 204
  else (List.replicate (len/10) (nop 10)).flatten ++ nop (len%10)

theorem fill_length (code trap : Bool) (len : Nat) : (fill code trap len).length = len := by
  have table : ∀ k : Fin 10, (nop k.val).length = k.val := by decide
  have copies (n : Nat) : (List.replicate n (nop 10)).flatten.length = 10*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih]
      change 10 + 10*n = 10*(n+1)
      omega
  have rest : (nop (len%10)).length = len%10 := table ⟨_,by omega⟩
  cases code <;> cases trap <;> simp [fill,copies,rest]
  omega

def content (bs : List ByteArray) (x : Claim) : Name :=
  let src := bs.getD x.input.file ByteArray.empty
  if x.input.kind == 8 then List.replicate x.len 0
  else (List.range x.len).map fun k => number src (x.input.off+k) 1

def emit (bs : List ByteArray) (inc code trap : Bool) : Nat → List Claim → Name
  | _,[] => []
  | p,x::xs =>
    fill code trap (start p x - p) ++ content bs x ++ fill code trap (x.room inc - x.len) ++
      emit bs inc code trap (next inc p x) xs

theorem byte_count (bs : List ByteArray) (code trap : Bool) {inc : Bool} {p : Nat}
    {xs : List Claim} (ok : valid inc p xs) :
    p + (emit bs inc code trap p xs).length = size inc p xs := by
  induction xs generalizing p with
  | nil => simp [size,emit]
  | cons x xs ih =>
    obtain ⟨low,_,_,tail⟩ := aligned ok
    have room := space x inc
    have c : (content bs x).length = x.len := by
      unfold content
      split <;> simp
    rw [emit,List.length_append,List.length_append,List.length_append,fill_length,c,fill_length]
    change _ = size inc (next inc p x) xs
    rw [← ih tail]
    unfold next Rust.advance
    omega

def payload (bs : List ByteArray) (lld inc : Bool) (n : Name) (group : List Claim) :=
  emit bs inc (flags group &&& 4 != 0) (Rust.traps lld n) 0 group

def samePayload (bs : List ByteArray) (b : ByteArray) (lld inc : Bool) (n : Name)
    (group : List Claim) (s : Section) :=
  s.kind == 8 || (List.range s.size).map (fun k => number b (s.off+k) 1) == payload bs lld inc n group

theorem exactPayload {bs : List ByteArray} {b : ByteArray} {lld inc : Bool}
    {n : Name} {group : List Claim} {s : Section} (ok : samePayload bs b lld inc n group s)
    (backed : s.kind ≠ 8) :
    (List.range s.size).map (fun k => number b (s.off+k) 1) = payload bs lld inc n group := by
  simpa [samePayload,backed] using ok

def matchesBin (lld : Bool) (rs : List Rule) (bs : List ByteArray) (b : ByteArray) (inc : Bool) (n : Name)
    (xs : List Claim) (s : Section) :=
  let group := bucket xs n
  let g := geometry inc false group
  !group.isEmpty && valid inc 0 group && inOrder before group &&
    s.name == n && s.kind == (if g.nobits then 8 else 1) &&
    s.size == padded (!lld && rs.isEmpty) n s.addr g.size &&
    alignAt b s == reportedAlign lld rs n xs && flagsAt b s == g.flags &&
    s.addr % g.align == 0 && samePayload bs b lld inc n group s &&
    (pack inc 0 group).all (sameBytes bs b s)

theorem publication {lld : Bool} {rs : List Rule} {bs : List ByteArray} {b : ByteArray} {inc : Bool} {n : Name}
    {xs : List Claim} {s : Section} (ok : matchesBin lld rs bs b inc n xs s) :
    let group := bucket xs n
    s.name = n ∧ s.size = padded (!lld && rs.isEmpty) n s.addr (size inc 0 group) ∧
    alignAt b s = reportedAlign lld rs n xs ∧
    flagsAt b s = flags group ∧ group.Pairwise (fun a b => before a b) ∧
    samePayload bs b lld inc n group s ∧
    (pack inc 0 group).Pairwise (fun a b => a.start + a.claim.len ≤ b.start) ∧
    ∀ r ∈ pack inc 0 group,
      (s.addr + r.start) % r.claim.input.align = 0 ∧
      r.start + r.claim.len ≤ s.size ∧
      (r.claim.input.kind ≠ 8 → ∃ src, bs[r.claim.input.file]? = some src ∧
        ∀ k < r.claim.input.size, number src (r.claim.input.off+k) 1 =
          number b (s.off+r.start+k) 1) := by
  simp only [matchesBin,geometry,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,validity⟩,order⟩,nm⟩,_⟩,len⟩,al⟩,fl⟩,base⟩,bytes⟩,data⟩ := ok
  refine ⟨nm,len,al,fl,(checkedOrder _ _).mp order,bytes,disjoint validity,?_⟩
  intro r hr
  refine ⟨rebasing validity base hr,by rw [len]; exact Nat.le_trans ((extent validity).2.2 r hr).2.2 (tail_space ..).1,?_⟩
  intro backed
  have eq := List.all_eq_true.mp data r hr
  cases e : bs[r.claim.input.file]? with
  | none => simp [sameBytes,Id.run,backed,e] at eq
  | some src =>
    refine ⟨src,rfl,?_⟩
    simp [sameBytes,Id.run,pure,backed,e,List.all_eq_true] at eq
    exact eq.2

/-- The output need not have a section for every ELF header such as SYMTAB,
but it must have exactly the computed subsequence of user output bins. -/
def verify (lld inc : Bool) (rs : List Rule) (bs : List ByteArray) (b : ByteArray) :
    Except String Nat := do
  let xs ← plan lld rs bs
  let names := bins rs xs
  let ss ← sections b false
  let user := ss.filter (fun s => ordinary (source 0 b s))
  need (!names.isEmpty && user.map Section.name == names) "wrong output group order"
  need (user.all (fun s => matchesBin lld rs bs b inc s.name xs s)) "section merge mismatch"
  return xs.length

private theorem passed {t : Bool} {e : String} {x : Unit} (h : need t e = .ok x) : t := by
  cases t
  · cases h
  · rfl

theorem verified {lld inc : Bool} {rs : List Rule} {bs : List ByteArray} {b : ByteArray} {n : Nat}
    (ok : verify lld inc rs bs b = .ok n) :
    ∃ raw xs ss, inputs bs = .ok raw ∧ xs = raw.filterMap (route lld rs) ∧
      sections b false = .ok ss ∧ n = xs.length ∧
      (let user := ss.filter (fun s => ordinary (source 0 b s))
       user.map Section.name = bins rs xs ∧
       (∀ s ∈ user, matchesBin lld rs bs b inc s.name xs s) ∧
       ((bins rs xs).flatMap fun k => (pack inc 0 (bucket xs k)).map Slot.claim).Perm xs) := by
  unfold verify at ok
  obtain ⟨xs,planOk,ok⟩ := Dir.bound ok
  obtain ⟨ss,outOk,ok⟩ := Dir.bound ok
  obtain ⟨_,names,ok⟩ := Dir.bound ok
  obtain ⟨_,rows,ok⟩ := Dir.bound ok
  obtain ⟨raw,src,eq,_⟩ := decisions planOk
  cases ok
  exact ⟨raw,xs,ss,src,eq,outOk,rfl,eq_of_beq ((Bool.and_eq_true _ _).mp (passed names)).2,
    List.all_eq_true.mp (passed rows),complete inc rs xs⟩

end Relr.Dynamic.Merge
