import DriverNoInterpreterSettings
import DriverCtorOrderTables
import ShortImageProofs

/-! Stage 124 reads both halves of r_info. Type zero is skipped by the
reader. Relative and indirect requests need no name, and no other request
can find even an undefined dynamic symbol without DT_SYMTAB. -/
namespace SystemLink.Meaning.DriverStaticTableJoin
open Case DriverNoInterpreter

def accepted (info : Nat) : Bool :=
  info % 2^32 == 0 || info == 8 || info == 37

def records (b : ByteArray) (a z : Nat) : Bool :=
  a == z || (Relr.Mapping.mapRange ((Short.headers b).map Short.Header.segment) b.size a (z-a)).any fun off =>
    (List.range ((z-a)/24)).all fun i => accepted (Short.num b (off+24*i+8) 8)

private theorem request_eq {code : Nat} {r : LoaderRequest}
    (h : Machine.x86.request code = some r) : Machine.x86.number r = code := by
  unfold Machine.request at h
  split at h
  · contradiction
  have hit := List.find?_some h
  exact beq_iff_eq.mp hit

private theorem nameless (code : Nat) :
    [some LoaderRequest.relative,some .indirect].contains (Machine.x86.request code) = true ↔
      code = 8 ∨ code = 37 := by
  rw [List.contains_iff_mem,List.mem_cons,List.mem_singleton]
  constructor
  · rintro (h|h)
    · exact .inl (request_eq h).symm
    · exact .inr (request_eq h).symm
  · rintro (rfl|rfl) <;> decide

def Good (e : Entry) : Prop := (e.code = 8 ∨ e.code = 37) ∧ e.row = 0

variable {b : ByteArray} {c : Case} {a z : Nat}

private theorem good_iff (r : Short.Reads b c.view) (s : Short.Started b a z c.view) :
    (∀ e ∈ c.view.entries, Good e) ↔ records b a z = true := by
  rcases s.entries with ⟨rfl,empty⟩ | ⟨ne,off,mapped,rows⟩
  · simp [records,empty]
  rw [rows]
  simp only [records,← r.segments,mapped,beq_eq_false_iff_ne.mpr ne,Bool.false_or,Option.any_some,
    List.all_eq_true,List.mem_filterMap]
  constructor
  · intro h i hi
    unfold accepted
    generalize eq : Short.num b (off+24*i+8) 8 = n
    by_cases zero : n % 2^32 = 0
    · simp [zero]
    have g := h ⟨Short.num b (off+24*i) 8,n % 2^32,n / 2^32,Short.num b (off+24*i+16) 8⟩
      ⟨i,hi,by simp [eq,zero]⟩
    simp only [Good] at g
    simp only [Bool.or_eq_true,beq_iff_eq]
    omega
  · rintro h e ⟨i,hi,found⟩
    have ok := h i hi
    simp only [accepted,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with (zero|eight)|indirect
    · simp [zero] at found
    · simp [eight] at found
      subst e
      simp [Good]
    · simp [indirect] at found
      subst e
      simp [Good]

theorem reads (opened : File.open b (some (a,z)) = .ok c.file) :
    Short.Reads b c.view ∧ ((∀ e ∈ c.view.entries, Good e) ↔ records b a z = true) := by
  have read : View.read b .x86 (some (a,z)) = .ok c.view := by
    change View.read b .x86 (some (a,z)) = .ok c.file.view
    generalize c.file = f at opened ⊢
    unfold File.open at opened
    split at opened
    · rename_i v h
      cases opened
      exact h
    · contradiction
  obtain ⟨r,s⟩ := Short.view_reads read
  exact ⟨r,good_iff r s⟩

theorem requests_iff (launch : Launch c) (tags : c.view.tags = [])
    (machine : c.view.machine = .x86) :
    c.requests = true ↔ ∀ e ∈ c.view.entries, Good e := by
  rw [requests,launch.unloaded]
  simp only [Bool.not_false,ite_true,List.all_eq_true,machine]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  have missing : c.view.symbol c.bytes e.row = none := by rw [View.symbol,tags]; rfl
  simp only [nameless,missing,Option.any_none,Good]
  split <;> simp_all

theorem aliases (machine : c.view.machine = .x86) (rows : ∀ e ∈ c.view.entries, Good e) :
    c.aliases = true := by
  rw [Case.aliases,List.all_eq_true]
  intro e he
  rw [machine]
  have ne : Machine.x86.request e.code ≠ some .copy := by
    intro h
    have eq : 5 = e.code := request_eq h
    have := (rows e he).1
    omega
  simp [ne]

end SystemLink.Meaning.DriverStaticTableJoin
