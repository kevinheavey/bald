import DynArchive
import DynFlowInput

/-! Read ordinary archive members and global symbols from the actual
linker's inputs. Use one unique global marker per test object to
certify its presence in the final .symtab, independent of trace order. -/
namespace Relr.Dynamic.Archive
open Elf Flow.Input

def classify (info shndx : Nat) : Kind :=
  if shndx == 0 then (if info / 16 == 2 then .weakRef else .strongRef)
  else if shndx == 0xfff2 then .common
  else if info / 16 == 2 then .weakDef
  else if info%16 == 2 then .strongCode else .strongData

def symbol (b : ByteArray) (symtab names : Section) (i : Nat) : Except String Sym := do
  let p := symtab.off+i*24
  let info := number b (p+4) 1
  let shndx := number b (p+6) 2
  let visibility := number b (p+5) 1
  -- Hidden strong definitions still participate in archive selection.
  let visible := visibility == 0 ||
    (visibility == 2 && info/16 == 1 && 0 < shndx && shndx < 0xff00)
  need (i*24+24 ≤ symtab.size && [1,2].contains (info/16) &&
    [0,1,2].contains (info%16) && visible &&
    (shndx < 0xff00 || shndx == 0xfff2)) "unsupported global symbol"
  let name ← Dir.nameAt b names.table (number b p 4)
  need (!name.isEmpty) "missing name"
  return (name,classify info shndx)

private theorem need_ok {t : Bool} {err : String} {x : Unit} (h : need t err = .ok x) : t := by
  cases t
  · cases h
  · rfl

theorem physical (b : ByteArray) (t names : Section) (i : Nat) (row : Sym)
    (ok : symbol b t names i = .ok row) :
    let p := t.off+i*24
    i*24+24 ≤ t.size ∧ Dir.StringAt b names.table (number b p 4) row.1 ∧
      row.2 = classify (number b (p+4) 1) (number b (p+6) 2) := by
  unfold symbol at ok
  obtain ⟨_,bound,ok⟩ := Dir.bound ok
  obtain ⟨_,name,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  have h := need_ok bound
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,Dir.name_sound name,rfl⟩

def symbols (b : ByteArray) (rel : Bool) : Except String (List Sym) := do
  let ss ← sections b rel
  let syms ← find ss ".symtab" 2
  let names ← find ss ".strtab" 3
  need (syms.stride == 24 && syms.size%24 == 0 && syms.link == names.idx &&
    0 < syms.info && syms.info ≤ syms.size/24) "bad global table"
  (List.range' syms.info (syms.size/24 - syms.info)).mapM (symbol b syms names)

private theorem fromMap {α β : Type} (f : α → Except String β) (is : List α)
    (xs : List β) (ok : is.mapM f = .ok xs) (y : β) :
    y ∈ xs ↔ ∃ i ∈ is, f i = .ok y := by
  induction is generalizing xs with
  | nil => cases ok; simp
  | cons a is ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨z,head,ok⟩ := Dir.bound ok
    obtain ⟨zs,tail,ok⟩ := Dir.bound ok
    cases ok
    simp only [List.mem_cons,ih _ tail]
    constructor
    · rintro (rfl | ⟨i,hi,got⟩)
      · exact ⟨a,.inl rfl,head⟩
      · exact ⟨i,.inr hi,got⟩
    · rintro ⟨i,rfl|hi,got⟩
      · exact .inl (Except.ok.inj (got.symm.trans head))
      · exact .inr ⟨i,hi,got⟩

theorem global_table (b : ByteArray) (rel : Bool) (xs : List Sym) (ok : symbols b rel = .ok xs) :
    ∃ ss t n, sections b rel = .ok ss ∧ find ss ".symtab" 2 = .ok t ∧
      find ss ".strtab" 3 = .ok n ∧ ∀ y, y ∈ xs ↔
        ∃ i ∈ List.range' t.info (t.size/24 - t.info), symbol b t n i = .ok y := by
  unfold symbols at ok
  obtain ⟨ss,hs,ok⟩ := Dir.bound ok
  obtain ⟨t,ht,ok⟩ := Dir.bound ok
  obtain ⟨n,hn,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  exact ⟨ss,t,n,hs,ht,hn,fromMap _ _ _ ok⟩

def field (b : ByteArray) (p n : Nat) : Except String String := do
  let some text := String.fromUTF8? (b.extract p (p+n)) | throw "non-UTF8 archive field"
  return text.trim

structure Member where
  name : String
  offset : Nat
  bytes : ByteArray

def step (b : ByteArray) (p : Nat) : Except String (Member × Nat) := do
  need (p+60 ≤ b.size && number b (p+58) 2 == 0xa60) "bad ar header"
  let name ← field b p 16
  let some n := (← field b (p+48) 10).toNat? | throw "bad ar size"
  let last := p+60+n
  need (last+n%2 ≤ b.size && (n%2 == 0 || number b last 1 == 10)) "truncated ar member"
  return (⟨name,p,b.extract (p+60) last⟩,last+n%2)

theorem member_bounds (b : ByteArray) (p : Nat) (m : Member) (q : Nat)
    (ok : step b p = .ok (m,q)) :
    ∃ n, m.offset = p ∧ m.bytes = b.extract (p+60) (p+60+n) ∧
      q = p+60+n+n%2 ∧ q ≤ b.size := by
  unfold step at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨str,_,ok⟩ := Dir.bound ok
  cases h : str.toNat? with
  | none => simp [h] at ok
  | some n =>
    simp only [h] at ok
    obtain ⟨_,bound,ok⟩ := Dir.bound ok
    cases ok
    have t := need_ok bound
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    exact ⟨n,rfl,rfl,rfl,t.1⟩

def members (b : ByteArray) : Nat → Nat → Except String (List Member)
  | 0,p => if p == b.size then .ok [] else .error "too many members"
  | n+1,p => if p == b.size then .ok [] else do
    let pair ← step b p
    return pair.1::(← members b n pair.2)

inductive Contiguous (b : ByteArray) : Nat → List Member → Prop where
  | done : Contiguous b b.size []
  | next {p q m ms} : step b p = .ok (m,q) → Contiguous b q ms → Contiguous b p (m::ms)

theorem coverage (b : ByteArray) (n p : Nat) (ms : List Member)
    (ok : members b n p = .ok ms) : Contiguous b p ms := by
  induction n generalizing p ms with
  | zero =>
    rw [members] at ok
    split at ok
    · rename_i eq; cases ok; rw [eq_of_beq eq]; exact .done
    · contradiction
  | succ n ih =>
    rw [members] at ok
    split at ok
    · rename_i eq; cases ok; rw [eq_of_beq eq]; exact .done
    · obtain ⟨⟨m,q⟩,hdr,ok⟩ := Dir.bound ok
      obtain ⟨xs,tail,ok⟩ := Dir.bound ok
      cases ok
      exact .next hdr (ih _ _ tail)

def marker (s : Sym) : Bool :=
  (string "marker_").isPrefixOf s.1 && (s.2 == .strongData || s.2 == .strongCode)

def namesOf (xs : List Sym) := (xs.filter marker).map Prod.fst

def witnessed (x : File) (out : List Sym) : Bool :=
  (namesOf x.syms).any fun k => (namesOf out).contains k

def validate (p : Policy) (roots : List Bytes) (xs : List File) (out : List Sym) : Bool :=
  let r := run p xs.length (initial roots) xs
  let labels := xs.bind (fun x => namesOf x.syms)
  decide (xs.map File.id).Nodup && decide labels.Nodup &&
    decide (namesOf out).Nodup && (namesOf out).all labels.contains &&
    xs.all fun x => (namesOf x.syms).length == 1 &&
      (witnessed x out == r.chosen.contains x)

theorem certificate {p : Policy} {roots : List Bytes} {xs : List File} {out : List Sym}
    (ok : validate p roots xs out) :
    let r := run p xs.length (initial roots) xs
    Trace p (initial roots) xs r.chosen r.rest r.state ∧
    ((r.chosen ++ r.rest).map File.id).Nodup ∧
    (∀ x ∈ xs, witnessed x out ↔ x ∈ r.chosen) ∧
    (∀ x ∈ r.rest, ¬eligible p r.state x) := by
  have tr := sound p xs.length (initial roots) xs (Nat.le_refl _)
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  refine ⟨tr,no_repeat tr ok.1.1.1.1,?_,(partition tr).2⟩
  intro x hx
  rw [(ok.2 x hx).2]
  simp

/-- Check a linked file against the computed archive closure. -/
def verify (p : Policy) (roots : List Bytes) (xs : List File) (file : ByteArray) :
    Except String Unit := do
  let out ← symbols file false
  need (xs.all (fun x => x.id < 2^32) && validate p roots xs out) "archive selection mismatch"

private theorem ordinals (xs : List File) (ids : (xs.map File.id).Nodup)
    (fit : ∀ x ∈ xs, x.id < 2^32) : Ordered xs := by
  have pair := List.pairwise_map.mp ids
  have eq : xs.Pairwise (fun x y => x.id = y.id → x = y) :=
    pair.imp (fun ne same => False.elim (ne same))
  refine ⟨fit,fun x hx y hy => ?_⟩
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun a b : File => a.id = b.id → a = b)
    (fun _ _ _ => rfl) eq (eq.imp fun h k => (h k.symm).symm) hx hy

theorem verified {p : Policy} {roots : List Bytes} {xs : List File} {file : ByteArray}
    (ok : verify p roots xs file = .ok ()) :
    ∃ out, symbols file false = .ok out ∧
      ∃ r : Result, Trace p (initial roots) xs r.chosen r.rest r.state ∧
        (∀ z : Result, Trace p (initial roots) xs z.chosen z.rest z.state → r = z) ∧
        (∀ x ∈ xs, x ∈ r.chosen ↔ ∃ k ∈ namesOf x.syms, ∃ row ∈ out, marker row ∧ row.1 = k) ∧
        (∀ x ∈ r.rest, ¬eligible p r.state x) := by
  unfold verify at ok
  obtain ⟨out,read,check⟩ := Dir.bound ok
  obtain ⟨fits,h⟩ := Bool.and_eq_true _ _ |>.mp (need_ok check)
  obtain ⟨tr,_,present,closed⟩ := certificate h
  simp only [List.all_eq_true,decide_eq_true_eq] at fits
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at h
  have ord := ordinals xs h.1.1.1.1 fits
  refine ⟨out,read,run p xs.length (initial roots) xs,tr,?_,?_,closed⟩
  · intro z hz
    exact (exact_trace _ _ _ _ ord).mpr hz
  · intro x hx
    rw [← present x hx]
    simp [witnessed,List.any_eq_true,namesOf]
    constructor
    · rintro ⟨k,hk,b,mem,mark⟩
      exact ⟨k,hk,k,b,mem,mark,rfl⟩
    · rintro ⟨k,hk,a,b,mem,mark,rfl⟩
      exact ⟨a,hk,b,mem,mark⟩

end Relr.Dynamic.Archive
