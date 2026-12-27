import DynHeadersRust
import DynPlaceLoad
import DynTlsLayout

/-! Derive the ELF program-header table and PT_TLS ordinal before
allocating the first LOAD. All file interval ends are exclusive. -/
namespace Relr.Dynamic.Headers
open Place
set_option maxHeartbeats 700000

def offset (small : Bool) (i : Nat) := ehdr small + i * phdr small
def phoff (small : Bool) (n : Nat) := if n == 0 then 0 else ehdr small
def entsize (small : Bool) (n : Nat) := if n == 0 then 0 else phdr small
def normalCount (n : Nat) := decide (n < 65535)
def policy (f : Features) := f.lld → f.mbind = []

theorem counted (f : Features) (n : Nat) (ok : policy f) :
    (ordered f n).length = count f n := by
  cases h : f.lld
  · simp only [ordered,beforeTls,afterTls,initial,opt,count,h,Bool.false_eq_true,
      ite_false,List.length_append,List.length_replicate]
    ac_rfl
  · simp only [ordered,beforeTls,afterTls,initial,opt,count,h,ite_true,ok h,
      List.length_append,List.length_replicate,List.length_nil,Nat.zero_add]
    ac_rfl

theorem spare (f : Features) (n : Nat) (ok : policy f) :
    (ordered f n).drop (count f n - f.spare) = List.replicate f.spare 0 := by
  have len := counted f n ok
  unfold ordered at *
  rw [List.length_append,List.length_replicate] at len
  rw [List.drop_left' (by omega)]

theorem extent (small : Bool) (n : Nat) (ok : normalCount n) :
    n < 65535 ∧ reserve small n < 2^32 ∧
    (n = 0 → phoff small n = 0 ∧ entsize small n = 0) ∧
    (n ≠ 0 → phoff small n + n * entsize small n = reserve small n) := by
  have h : n < 65535 := of_decide_eq_true ok
  exact ⟨h,by cases small <;> simp [reserve,ehdr,phdr] <;> omega,
    fun e => by simp [e,phoff,entsize],fun e => by simp [e,phoff,entsize,reserve]⟩

/-- Applies equally to an explicit PHDRS list and the built-in order. -/
theorem slot (small : Bool) {n i : Nat} (hi : i < n) :
    offset small i = phoff small n + i * entsize small n ∧
    ehdr small ≤ offset small i ∧ offset small i + phdr small ≤ reserve small n := by
  have pos : n ≠ 0 := by omega
  cases small <;> simp [offset,phoff,entsize,reserve,phdr,ehdr,pos] <;> omega

theorem apart (small : Bool) (i j : Nat) (lt : i < j) :
    offset small i + phdr small ≤ offset small j := by
  cases small <;> simp [offset,phdr,ehdr] <;> omega

theorem tls_index (f : Features) (n : Nat) (ok : policy f) (tls : f.tls) :
    let i := (beforeTls f n).length
    i < count f n ∧ (ordered f n)[i]? = some 7 ∧
    i = bit (advertise f) + bit (interpreter f) + n + bit f.dynamic +
      (if f.lld then 0 else f.riscv + f.notes) := by
  rw [← counted f n ok]
  refine ⟨?_,?_,?_⟩
  · simp [ordered,tls,opt,bit]
  · simp [ordered,opt,tls,bit,List.append_assoc]
  · cases h : f.lld <;> simp [beforeTls,h,initial,opt] <;> omega

def tlsSlot (f : Features) (n : Nat) := offset false (beforeTls f n).length

theorem tls_bytes (f : Features) (n : Nat) (ok : policy f) (tls : f.tls)
    {xs : List TlsLayout.Mir.Section} {h : TlsLayout.Mir.Header}
    (result : TlsLayout.Mir.layout f.lld xs = some h)
    (checked : ∀ s ∈ xs, TlsLayout.eligible f.lld s →
      s.addr+s.size < TlsLayout.Mir.limit ∧ s.lma < TlsLayout.Mir.limit ∧
      s.offset < TlsLayout.Mir.limit ∧ s.align < TlsLayout.Mir.limit ∧ ∃ k, s.align = 2^k)
    (file : Store.File) (before after : List Store.Write)
    (clear : ∀ w ∈ after, w.offset+w.bytes.length ≤ tlsSlot f n ∨
      tlsSlot f n + 56 ≤ w.offset) :
    let write : Store.Write := ⟨tlsSlot f n,TlsLayout.Mir.programHeader h⟩
    let bs := Store.read (Store.queue file (before ++ write :: after)) (tlsSlot f n) 56
    tlsSlot f n + 56 ≤ reserve false (count f n) ∧
    readWords 4 false 2 (bs.take 8) = [7,4] ∧
    readWords 8 false 6 (bs.drop 8) = [h.offset,h.vaddr,h.paddr,h.filesz,h.memsz,h.align] := by
  have bounds := (slot false (tls_index f n ok tls).1).2.2
  obtain ⟨_,tag,body⟩ := TlsLayout.serialized h (TlsLayout.width result checked).2.2
  let w : Store.Write := ⟨tlsSlot f n,TlsLayout.Mir.programHeader h⟩
  have eq : Store.read (Store.queue file (before ++ w::after)) (tlsSlot f n) 56 =
      TlsLayout.Mir.programHeader h := Store.read_last file before after w clear
  dsimp only
  dsimp only [w] at eq
  rw [eq]
  exact ⟨bounds,tag,body⟩

def covers (small : Bool) (n : Nat) (l : Load) :=
  decide (l.f ≤ ehdr small ∧ reserve small n ≤ min (2^64-1) (l.f+l.bytes))

theorem maps (small : Bool) (n : Nat) (l : Load) (valid : normalCount n) :
    covers small n l ↔ l.f ≤ ehdr small ∧ reserve small n ≤ l.f+l.bytes := by
  have := (extent small n valid).2.1
  simp [covers,Nat.le_min]
  omega

def first (small : Bool) (f : Features) (tail : List Group) (flags : Nat)
    (inputs : List Input) : Group :=
  ⟨.headers (reserve small (count f (tail.length+1))),flags,inputs⟩

private theorem zipRow {xs : List Input} {ys : List Row} {fn : Row → Row}
    {x : Input} {r : Row} (mem : (x,r) ∈ xs.zip (ys.map fn)) :
    ∃ y, (x,y) ∈ xs.zip ys ∧ r = fn y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl⟩|later
      · exact ⟨b,by simp,rfl⟩
      · obtain ⟨y,h,rfl⟩ := ih later
        exact ⟨y,by simp [h],rfl⟩

/-- The header-bearing origin starts at file zero. Derive the reserved
space and the lower bound on every backed member of this segment. -/
theorem seeded {page base bytes flags : Nat} {inputs : List Input} {l : Load}
    (ok : one page ⟨base,0⟩ ⟨.headers bytes,flags,inputs⟩ = some l) :
    l.v = base ∧ l.f = 0 ∧ bytes ≤ l.bytes ∧
    ∀ x r, (x,r) ∈ inputs.zip l.rows → x.nobits = false → bytes ≤ r.f := by
  let cfg := Config.mk page base 0 false
  let st := seed ⟨base,0,base⟩ bytes
  have eq : one page ⟨base,0⟩ ⟨.headers bytes,flags,inputs⟩ = (do
      guard (valid page && (base%page == 0%page) && st.v < bound && st.f < bound)
      let (rs,t) ← walk cfg st inputs
      let finish := if t.prev then Mir.up t.v page else t.v
      guard (finish < bound && base + (finish-base) < bound)
      return (⟨base,0,base,flags,finish-base,t.f-0,rs.map (asPhysical base base)⟩ : Load)) := rfl
  rw [eq] at ok
  cases a : (valid page && (base%page == 0%page) && st.v < bound && st.f < bound) with
  | false => simp only [a,guard,Bool.false_eq_true,ite_false] at ok; contradiction
  | true =>
    cases b : walk cfg st inputs with
    | none => simp [b,guard] at ok
    | some pair =>
      obtain ⟨rs,t⟩ := pair
      simp only [a,b,guard,ite_true,pure_bind,Option.bind_eq_bind,Option.bind_some] at ok
      generalize (if t.prev then Mir.up t.v page else t.v) = fin at ok
      split at ok
      · cases ok
        simp only [Bool.and_eq_true,decide_eq_true_eq] at a
        have coh : Coherent cfg st := by
          exact ⟨Nat.le_add_right .., by simp [st,cfg,seed]; omega, a.1.2,a.2⟩
        obtain ⟨_,mon,_,_,h⟩ := stream coh b
        have sf : st.f = bytes := by simp [st,seed]
        refine ⟨rfl,rfl,by simpa [sf] using mon.2,?_⟩
        intro x r mem fb
        obtain ⟨y,my,rfl⟩ := zipRow mem
        rw [← sf]; exact ((h _ my).2.2.2.2 fb).1
      · cases ok

end Relr.Dynamic.Headers
