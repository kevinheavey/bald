import DynLazy
import DynEmitMir
import DynWriter
import DynTlsElf

/-! On successful x86-64 paths, the concrete writer expressions produce
exactly the requested sites, ELF symbol indices, types and addend bits.
The reader uses the same byte access as the image checkers. -/
namespace Relr.Dynamic.Emit

open Store Elf

structure Row where
  site : Nat
  sym : Nat
  kind : Nat
  addend : Nat

def Row.info (r : Row) := r.sym * 2^32 + r.kind

def Row.valid (r : Row) :=
  r.site < 2^64 ∧ r.sym < 2^32 ∧ r.addend < 2^64

/-- ABI specification. Arguments for signed quantities are bit patterns. -/
def expected : Request → Row
  | .copy p s => ⟨p,s,5,0⟩
  | .iplt g i r | .ifunc g i r => ⟨g+i*8,0,37,r⟩
  | .indirect g slot r => ⟨g+slot,0,37,r⟩
  | .relative p r => ⟨p,0,37,r⟩
  | .tpWord p a => ⟨p,0,18,a⟩
  | .jump g i s | .ibt g i s => ⟨g+24+i*8,s,7,0⟩
  | .jumpMarked g i s p => ⟨g+24+i*8,s,7,p+16+i*16⟩
  | .ibtMarked g i s p => ⟨g+24+i*8,s,7,p+36+i*16⟩
  | .tp g slot s a => ⟨(g+slot)%2^64,s,18,a⟩
  | .tpLocal g slot v base a => ⟨(g+slot)%2^64,0,18,(v+2^64-base+a)%2^64⟩
  | .dtp g slot s a => ⟨(g+slot)%2^64,s,17,a⟩
  | .moduleId g slot s => ⟨(g+slot)%2^64,s,16,0⟩
  | .moduleOff g slot s => ⟨(g+slot)%2^64+8,s,17,0⟩
  | .own g slot | .ld g slot => ⟨(g+slot)%2^64,0,16,0⟩
  | .desc g slot s => ⟨(g+slot)%2^64,s,36,0⟩
  | .descLocal g slot v base => ⟨(g+slot)%2^64,0,36,(v+2^64-base)%2^64⟩
  | .fast g slot s => ⟨g+slot,s,18,0⟩

private theorem pack (s k : Nat) (h : k < 2^32) :
    (s <<< 32 ||| k) = s * 2^32 + k := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm s, ← Nat.two_pow_add_eq_or_of_lt h]

theorem constructor (x : Request) :
    Mir.fields x = [(expected x).site,(expected x).info,(expected x).addend] := by
  cases x <;> simp [Mir.fields, expected, Row.info, pack _ 5 (by decide),
    pack _ 7 (by decide), pack _ 16 (by decide), pack _ 17 (by decide),
    pack _ 18 (by decide), pack _ 36 (by decide), Nat.mod_add_mod] <;> omega

private def data : List Request → List Nat
  | [] => []
  | x :: xs => serialize 8 false (Mir.fields x) ++ data xs

private theorem size (xs : List Request) : (data xs).length = 24*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [data, List.length_append, byteSize, constructor,
      List.length_cons, List.length_nil, ih]; omega

theorem exactStores (p : Nat) (xs : List Request) :
    Writer.Exact p (Mir.stores p xs) (data xs) (p + 24*xs.length) := by
  induction xs generalizing p with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [Mir.stores,data]
    apply Writer.Exact.step (by simp [byteSize,constructor])
    rw [show p + 24*(x::xs).length = p+24+24*xs.length by simp; omega]
    exact ih _

private theorem headWord {f : File} {p n v : Nat} {tail : List Nat}
    (h : read f p (8+n) = octets 8 v ++ tail) (fit : v < 256^8) :
    value (read f p 8) = v ∧ read f (p+8) n = tail := by
  have split : read f p (8+n) = read f p 8 ++ read f (p+8) n := by
    simp [Store.read,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]
  rw [split] at h
  have len : (octets 8 v).length = 8 := rfl
  have first := congrArg (List.take 8) h
  have rest := congrArg (List.drop 8) h
  rw [List.take_left' (read_length ..),List.take_left' len] at first
  rw [List.drop_left' (read_length ..),List.drop_left' len] at rest
  rw [first]
  have hv := readSerialized 8 false [v] (by simpa using fit)
  simp only [serialize,order, Bool.false_eq_true, ite_false,List.append_nil,List.length_cons,
    List.length_nil,readWords,List.take_of_length_le (Nat.le_of_eq len),List.cons.injEq] at hv
  exact ⟨hv.1,rest⟩

private theorem rows (b : ByteArray) (p : Nat) (xs : List Request)
    (physical : read (bytes b) p (24*xs.length) = data xs)
    (fit : ∀ x ∈ xs, (expected x).valid) :
    ∀ i x, xs[i]? = some x →
      Tls.row b (p+24*i) (expected x).site (expected x).sym (expected x).kind (expected x).addend := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨pos,idx,a⟩ := fit x (by simp)
    have small : (expected x).kind < 2^32 := by cases x <;> simp only [expected] <;> decide
    have info : (expected x).info < 256^8 := by unfold Row.info; omega
    rw [show 24*(x::xs).length = 8+(8+(8+24*xs.length)) by simp; omega] at physical
    simp only [data,constructor,serialize,order,Bool.false_eq_true,ite_false,
      List.append_assoc,List.nil_append] at physical
    obtain ⟨h1,q⟩ := headWord physical pos
    obtain ⟨h2,q⟩ := headWord q info
    obtain ⟨h3,q⟩ := headWord q a
    intro i y hit
    cases i with
    | zero =>
      simp at hit
      subst y
      simp only [Tls.row,number,Nat.mul_zero,Nat.add_zero,h1,h2,
        show p+16 = p+8+8 by omega,h3,Row.info,beq_self_eq_true,Bool.and_self]
    | succ i =>
      rw [show p+24*(i+1) = p+8+8+8+24*i by omega]
      exact ih _ q (fun z hz => fit z (by simp [hz])) i y (by simpa using hit)

/-- For every stream of constructor invocations, read any entry with the
image loader's ELF64 RELA predicate. 'b' need agree only on this table. -/
theorem relocations (b : ByteArray) (p : Nat) (xs : List Request) (f : File)
    (after : List Write)
    (apart : ∀ w ∈ after, w.offset + w.bytes.length ≤ p ∨ p + 24*xs.length ≤ w.offset)
    (written : read (bytes b) p (24*xs.length) =
      read (queue f (Writer.stores (Mir.stores p xs) ++ after)) p (24*xs.length))
    (fit : ∀ x ∈ xs, (expected x).valid) :
    ∀ i x, xs[i]? = some x →
      Tls.row b (p+24*i) (expected x).site (expected x).sym (expected x).kind (expected x).addend := by
  have h := Writer.reopen (exactStores p xs) f after (by rw [size]; exact apart)
  rw [size] at h
  exact rows b p xs (written.trans h) fit

/-- Read a contiguous run of entries with the ELF directory's word reader.
The start can be in the middle of a larger PT_DYNAMIC. -/
def entries (b : ByteArray) (p : Nat) : Nat → Tags
  | 0 => []
  | n+1 => (number b p 8,number b (p+8) 8) :: entries b (p+16) n

theorem directory (b : ByteArray) (p : Nat) (ds : Tags)
    (written : read (bytes b) p (16*ds.length) = Mir.dynamic ds)
    (fit : ∀ d ∈ ds, d.1 < 2^64 ∧ d.2 < 2^64) :
    entries b p ds.length = ds := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
    rw [show 16*(d::ds).length = 8+(8+16*ds.length) by simp; omega] at written
    rw [show Mir.dynamic (d::ds) = octets 8 d.1 ++ (octets 8 d.2 ++ Mir.dynamic ds) by rfl] at written
    obtain ⟨a,v⟩ := fit d (by simp)
    obtain ⟨k,next⟩ := headWord written a
    obtain ⟨w,next⟩ := headWord next v
    rw [List.length_cons, entries, number, number, k, w, show p+16 = p+8+8 by omega,
      ih _ next (fun x hx => fit x (by simp [hx]))]

def matchesHooks (ts : Tags) (h : Hooks) :=
  ts.lookup 12 = h.init ∧ ts.lookup 13 = h.fini ∧
  ts.lookup 32 = h.pre.map Prod.fst ∧ ts.lookup 33 = h.pre.map Prod.snd ∧
  ts.lookup 25 = h.ctors.map Prod.fst ∧ ts.lookup 27 = h.ctors.map Prod.snd ∧
  ts.lookup 26 = h.dtors.map Prod.fst ∧ ts.lookup 28 = h.dtors.map Prod.snd

theorem hookLookup (h : Hooks) : matchesHooks (Mir.hooks h) h := by
  rcases h with ⟨i,f,p,c,d⟩
  cases i <;> cases f <;> cases p <;> cases c <;> cases d <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Includes every combination of absent and present hook families. -/
theorem lifecycle (b : ByteArray) (p : Nat) (h : Hooks)
    (written : read (bytes b) p (16*(Mir.hooks h).length) = Mir.dynamic (Mir.hooks h))
    (fit : ∀ d ∈ Mir.hooks h, d.1 < 2^64 ∧ d.2 < 2^64) :
    matchesHooks (entries b p (Mir.hooks h).length) h := by
  rw [directory b p _ written fit]
  exact hookLookup h

/-- Translate the physical GOT store to a virtual address using the GOT
mapping. The loader uses the written trampoline as its implicit addend. -/
theorem lazyStartup (m : File) (got plt i : Nat) (ibt : Bool) (s : Symbol)
    (fit : (if ibt then plt else plt+22+i*16) < 2^64) :
    let pair := Mir.gotWord got plt i ibt
    let slot := got+24+i*8
    let loaded := applyWrite m ⟨pair.1,octets 8 pair.2⟩
    pair.1 = slot ∧ Lazy.startup true loaded ⟨slot,.jump s⟩ =
      ⟨slot,.relative (if ibt then plt else plt+22+i*16)⟩ := by
  have eq : Mir.gotWord got plt i ibt = (got+24+i*8,if ibt then plt else plt+22+i*16) := by
    cases ibt <;> simp [Mir.gotWord] <;> omega
  rw [eq]
  exact ⟨rfl,congrArg (fun v => Dynamic.Request.mk (got+24+i*8) (.relative v))
    (read_word m (got+24+i*8) 8 _ false fit)⟩

end Relr.Dynamic.Emit
