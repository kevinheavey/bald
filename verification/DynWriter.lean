import DynWriterMir
import RelrStore

/-!
Each modeled store must have the correct physical range, containing
precisely its bytes in ELF64 little-endian field order. The independent
specification below derives each nonterminal link from the length of the
actual auxiliary stream. It groups the definition name with its parents.
-/
namespace Relr.Dynamic.Writer

open Store

def symbols (xs : List Nat) := serialize 2 false xs

def names : List Nat → List Nat
  | [] => []
  | n :: ns => octets 4 n ++ octets 4 (if ns.isEmpty then 0 else 8) ++ names ns

def requirements : List Aux → List Nat
  | [] => []
  | a :: rest =>
    (octets 4 a.hash ++ octets 2 a.flags ++ octets 2 a.index ++
      octets 4 a.name ++ octets 4 (if rest.isEmpty then 0 else 16)) ++ requirements rest

def needs : List VerNeed → List Nat
  | [] => []
  | v :: vs =>
    let payload := requirements v.auxes
    (octets 2 1 ++ octets 2 v.auxes.length ++ octets 4 v.file ++ octets 4 16 ++
      octets 4 (if vs.isEmpty then 0 else 16 + payload.length)) ++ (payload ++ needs vs)

def defs : List VerDef → List Nat
  | [] => []
  | v :: vs =>
    let entries := v.name :: v.parents
    let payload := names entries
    (octets 2 1 ++ octets 2 v.flags ++ octets 2 v.ndx ++ octets 2 entries.length ++
      octets 4 v.hash ++ octets 4 20 ++ octets 4 (if vs.isEmpty then 0 else 20 + payload.length)) ++
      (payload ++ defs vs)

/-- Every copy starts at the current cursor, ends exactly after the
payload, and the final cursor agrees with the section preflight. -/
inductive Exact : Nat → List Copy → List Nat → Nat → Prop where
  | nil (p) : Exact p [] [] p
  | step {p q r data ops rest} (len : q = p + data.length) (tail : Exact q ops rest r) :
      Exact p (⟨p,q,data⟩ :: ops) (data ++ rest) r

private theorem join {p q r a b x y}
    (first : Exact p a x q) (next : Exact q b y r) :
    Exact p (a ++ b) (x ++ y) r := by
  induction first with
  | nil => exact next
  | step len _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .step len (ih next)

def stores (ops : List Copy) := ops.map (fun s => Write.mk s.start s.bytes)

/-- Equality of byte events also rules out transient, subsequently
overwritten stores, including any store outside the table. -/
theorem bytes_exact {p q ops data} (h : Exact p ops data q) (atByte : Nat) :
    events atByte (stores ops) = events atByte [⟨p,data⟩] := by
  induction h with
  | nil => simp [events,stores,hit]
  | @step p q r xs ops ys len _ ih =>
    subst q
    rw [stores,List.map_cons]
    change events atByte ([⟨p,xs⟩] ++ stores ops) = _
    rw [events_append, ih, ← events_append]
    by_cases lo : p ≤ atByte
    · by_cases hi : p + xs.length ≤ atByte
      · simp only [events,List.singleton_append,List.filterMap_cons,hit,ite_eq_left lo,ite_eq_left hi,
          List.getElem?_append_right (show xs.length ≤ atByte-p by omega),
          List.getElem?_eq_none (show xs.length ≤ atByte-p by omega),Nat.sub_sub]
      · simp only [events,List.singleton_append,List.filterMap_cons,hit,ite_eq_left lo,ite_eq_right hi,
          List.getElem?_append_left (show atByte-p < xs.length by omega)]
    · simp [events, hit, lo, show ¬p + xs.length ≤ atByte by omega]

private theorem width (n v : Nat) : (octets n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ _ ih => simp [octets,ih]

private theorem names_size (ns : List Nat) : (names ns).length = ns.length * 8 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [names, List.length_append, List.length_cons, width, ih]
    omega

private theorem requirements_size (as : List Aux) :
    (requirements as).length = as.length * 16 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [requirements, List.length_append, List.length_cons, width, ih]
    omega

private theorem syms_exact (p i : Nat) (xs : List Nat) :
    Exact (p+i*2) (Mir.syms p i xs) (symbols xs) (p+i*2 + Mir.symRequired xs.length) := by
  induction xs generalizing i with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [Mir.syms,symbols,serialize,order,ite_eq_right (by decide)]
    apply Exact.step (by simp [width])
    have recursed := ih (i+1)
    simp only [Mir.symRequired, List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
      Nat.add_comm 2 (xs.length * 2)] at recursed ⊢
    exact recursed

private theorem aux_exact (p : Nat) (xs : List Aux) :
    Exact p (Mir.auxes p xs) (requirements xs) (p + xs.length*16) := by
  induction xs generalizing p with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [Mir.auxes,requirements]
    apply Exact.step (by simp [width,Mir.aux])
    rw [show p + (x :: xs).length * 16 = p + 16 + xs.length * 16 by simp; omega]
    exact ih _

private theorem parent_exact (p i : Nat) (ns : List Nat) :
    Exact (p+28+i*8) (Mir.parents p i ns) (names ns) (p+28+i*8+ns.length*8) := by
  induction ns generalizing i with
  | nil => exact .nil _
  | cons n ns ih =>
    rw [Mir.parents,names]
    apply Exact.step (by simp [width,Mir.parent])
    rw [show p+28+i*8+8 = p+28+(i+1)*8 by omega,
        show p+28+i*8+(n::ns).length*8 = p+28+(i+1)*8+ns.length*8 by simp; omega]
    exact ih _

private theorem needs_exact (p : Nat) (ns : List VerNeed) :
    Exact p (Mir.needs p ns) (needs ns) (p + (ns.map Mir.needRequired).foldr (· + ·) 0) := by
  induction ns generalizing p with
  | nil => exact .nil _
  | cons v vs ih =>
    simp only [Mir.needs, needs, requirements_size, Mir.need]
    apply Exact.step (by simp [width])
    apply join (aux_exact _ _)
    have h : ((v::vs).map Mir.needRequired).foldr (· + ·) 0 =
        Mir.needRequired v + (vs.map Mir.needRequired).foldr (· + ·) 0 := by simp
    rw [h, Mir.needRequired, show p + (v.auxes.length * 16 + 16 +
        (vs.map Mir.needRequired).foldr (· + ·) 0) = p+16+v.auxes.length*16+(vs.map Mir.needRequired).foldr (· + ·) 0 by omega]
    exact ih _

private theorem defs_exact (p : Nat) (ds : List VerDef) :
    Exact p (Mir.defs p ds) (defs ds) (p + (ds.map Mir.defRequired).foldr (· + ·) 0) := by
  induction ds generalizing p with
  | nil => exact .nil _
  | cons v vs ih =>
    simp only [Mir.defs, defs, names_size, Mir.header, Mir.count, Mir.defSize, List.length_cons]
    rw [names, List.append_assoc (octets 4 v.name ++ _)]
    apply Exact.step (by simp [width])
    apply Exact.step (by simp [width,Mir.own])
    apply join (parent_exact p 0 _)
    have h : ((v::vs).map Mir.defRequired).foldr (· + ·) 0 =
        Mir.defRequired v + (vs.map Mir.defRequired).foldr (· + ·) 0 := by simp
    rw [h, Mir.defRequired,
      show p+28+0*8+v.parents.length*8 = p+(20+(v.parents.length+1)*8) by omega,
      show p+(28+v.parents.length*8+(vs.map Mir.defRequired).foldr (· + ·) 0) =
        p+(20+(v.parents.length+1)*8)+(vs.map Mir.defRequired).foldr (· + ·) 0 by omega]
    exact ih _

theorem tables (s n d : Nat) (xs : List Nat) (ns : List VerNeed) (ds : List VerDef) :
    Exact s (Mir.syms s 0 xs) (symbols xs) (s + Mir.symRequired xs.length) ∧
    Exact n (Mir.needs n ns) (needs ns) (n + (ns.map Mir.needRequired).foldr (· + ·) 0) ∧
    Exact d (Mir.defs d ds) (defs ds) (d + (ds.map Mir.defRequired).foldr (· + ·) 0) :=
  ⟨syms_exact s 0 xs, needs_exact n ns, defs_exact d ds⟩

/-- Physical readback after all stores. The caller may use any previous
contents and any subsequent changes disjoint from this table. -/
theorem reopen {p q ops data} (h : Exact p ops data q) (f : File) (after : List Write)
    (separate : ∀ w ∈ after, w.offset + w.bytes.length ≤ p ∨ p + data.length ≤ w.offset) :
    read (queue f (stores ops ++ after)) p data.length = data := by
  have same : queue f (stores ops) = queue f [⟨p,data⟩] := by
    funext i
    rw [last_byte,last_byte,bytes_exact h]
  rw [queue_append,same,read_frame _ _ _ _ separate]
  exact read_write f ⟨p,data⟩

/-- Including all reserved, hidden, default and local bit patterns. -/
theorem symbols_roundtrip (p : Nat) (xs : List Nat) (f : File)
    (fit : ∀ x ∈ xs, x < 65536) :
    readWords 2 false xs.length
      (read (queue f (stores (Mir.syms p 0 xs))) p (xs.length*2)) = xs := by
  have h := reopen (tables p 0 0 xs [] []).1 f [] (by simp)
  simp only [List.append_nil,symbols,byteSize] at h
  rw [Nat.mul_comm xs.length 2,h]
  exact readSerialized 2 false xs fit

end Relr.Dynamic.Writer
