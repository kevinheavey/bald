import ScanFile
import LinkTlsRows
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
/-! A section whose relocations the reference takes, after it made its thread-local accesses shorter, is one that Bald's scan takes. -/
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem before_length (l : List Nat) (p n : Nat) : (before l p n).length ≤ p := by
  unfold before
  split
  · rw [List.length_take]; omega
  · exact Nat.zero_le _

private theorem gd_back {b a : List Nat} {f c} (h : gdForm b a = some (f,c)) : f.back ≤ b.length := by
  unfold gdForm at h
  dsimp only at h
  repeat' split at h
  · rename_i k; cases h; simp only [Bool.and_eq_true,beq_iff_eq] at k; rw [k.1]; exact Nat.le_refl _
  · rename_i k; cases h; simp only [Bool.and_eq_true,beq_iff_eq] at k; rw [k.1]; exact Nat.le_refl _
  · rename_i k; cases h; simp only [Bool.and_eq_true,beq_iff_eq] at k
    have := congrArg List.length k.1
    rw [List.length_drop] at this
    change b.length - (b.length - 3) = 3 at this
    change 3 ≤ b.length
    omega
  · cases h

private theorem ld_back {b a : List Nat} {f c} (h : ldForm b a = some (f,c)) : f.back ≤ b.length := by
  unfold ldForm at h
  split at h
  · cases h
  · rename_i k
    have : b = [0x48,0x8d,0x3d] := by simpa using k
    rw [this]
    repeat' split at h
    all_goals first | (cases h; exact Nat.le_refl _) | cases h

/-- The section in the file has these bytes. -/
structure Shows (v : View) (l : List Nat) : Prop where
  size : v.text.size = l.length
  read : ∀ p n, p + n ≤ l.length → v.read p n = (l.drop p).take n

theorem Shows.before {v : View} {l : List Nat} (h : Shows v l) {p : Nat} (fits : p ≤ l.length) (n : Nat) : v.before p n = Scan.Forms.before l p n := by
  unfold View.before Scan.Forms.before
  split
  · exact h.read _ _ (by omega)
  · rfl

theorem Shows.after {v : View} {l : List Nat} (h : Shows v l) {p : Nat} (fits : p + 4 ≤ l.length) (n : Nat) : v.after p n = Scan.Forms.after l p n := by
  unfold View.after Scan.Forms.after
  rw [h.read _ _ (by rw [h.size]; omega),h.size]
  by_cases le : n ≤ l.length - (p+4)
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by simp),List.take_of_length_le (by simp; omega)]

/-- An access that the reference changes alone. -/
theorem single_heard {v : View} {l : List Nat} (h : Shows v l) {x : LinkReference.TlsLower.Row} {c : Change} (made : LinkReference.TlsLower.single none v x = some c)
    (inside : x.record.offset ≤ l.length) : x.record.code ∈ plain ∨ Single l x.record := by
  rcases single_needs made with e | e | ⟨e,bytes⟩ | ⟨addend,fits,forms⟩
  · exact .inl (by rw [e]; decide)
  · exact .inl (by rw [e]; decide)
  · right; left
    refine ⟨e,?_⟩
    by_cases fits : x.record.offset + 2 ≤ l.length
    · rw [← h.read _ _ fits]; exact bytes
    · unfold View.read at bytes
      rw [ite_eq_right (by rw [h.size]; exact fits)] at bytes
      cases bytes
  · rw [h.size] at fits
    simp only [h.before inside] at forms
    exact .inr (.inr ⟨addend,fits,forms⟩)

private theorem not_calls {l : List Nat} {x : LinkCrel.Record} (h : x.code ∈ plain ∨ Single l x) : x.code ≠ 19 ∧ x.code ≠ 20 := by
  rcases h with h | ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
  · constructor <;> (intro e; rw [e] at h; revert h; decide)
  all_goals rw [h]; decide

/-- An access that the reference changes together with the call in the next row. -/
theorem pair_heard {v : View} {l : List Nat} {obj : bald_input_types.ObjectFile} (h : Shows v l) {x y : LinkReference.TlsLower.Row} {c : Change}
    (made : LinkReference.TlsLower.pair none v x y = some c)
    (calls : v.symbol y.record resolver = true → Resolver obj y.record.symbol) (inside : x.record.offset + 4 ≤ l.length) : Call l obj x.record y.record := by
  obtain ⟨f,c',form,at_,code,addend,call,fits⟩ := pair_needs made
  simp only [h.before (Nat.le_trans (Nat.le_add_right _ 4) inside),h.after inside] at form
  rw [h.size] at fits
  refine ⟨f,c',?_,at_,code,addend,calls call⟩
  refine form.imp (fun ⟨e,form⟩ => ⟨e,?_⟩) fun ⟨e,form⟩ => ⟨e,?_⟩
  · unfold gd
    refine Option.filter_eq_some_iff.mpr ⟨form,?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_,fits⟩
    rcases Option.or_eq_some_iff.mp form with form | ⟨_,form⟩ <;> exact Nat.le_trans (gd_back form) (before_length ..)
  · unfold ld
    refine Option.filter_eq_some_iff.mpr ⟨form,?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨Nat.le_trans (ld_back form) (before_length ..),fits⟩

/-- What the reference takes and what Bald reads about the section fit together. `own` is the condition of Bald that a relocation of a thread-local
access names a thread-local symbol. -/
structure Matches (cx : FileCx) (text : X86Section) (rows : Relocations) (v : View) (rs : List LinkCrel.Record) : Prop where
  bytes : Shows v (nats text.bytes)
  count : count rows = rs.length
  get : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → rs[i.val]? = some (row r)
  calls : ∀ r ∈ rs, v.symbol r resolver = true → Resolver cx.obj r.symbol
  own : ∀ r ∈ rs, r.code ∉ plain → ∀ n : Std.Usize, n.val = r.symbol → Local cx.obj n
  inside : ∀ r ∈ rs, r.offset ≤ text.bytes.val.length ∧ (r.code = 19 ∨ r.code = 20 → r.offset + 4 ≤ text.bytes.val.length)

/-- **What the reference takes after it made the thread-local accesses shorter, Bald's scan takes as it is.** -/
theorem heard_of_handled {cx : FileCx} {text : X86Section} {rows : Relocations} {v : View} {rs : List LinkCrel.Record} (same : Matches cx text rows v rs)
    {good : Nat → Prop} (easy : ∀ n, good n → n ∈ plain) (all : Handled none v good (rs.map (LinkReference.TlsLower.Row.mk 0))) : Heard cx text rows 0 := by
  suffices go : ∀ qs : List LinkReference.TlsLower.Row, Handled none v good qs → ∀ i, qs = (rs.drop i).map (LinkReference.TlsLower.Row.mk 0) → Heard cx text rows i from go _ all 0 rfl
  have take {i : Nat} {q : LinkReference.TlsLower.Row} {qs : List LinkReference.TlsLower.Row} (eq : q::qs = (rs.drop i).map (LinkReference.TlsLower.Row.mk 0)) :
      ∃ (n : Std.Usize) (r : bald_elf_abi.Rela), n.val = i ∧ Relocations.get rows n = ok (some r) ∧ q.record = row r ∧ row r ∈ rs ∧ rs[i]? = some (row r) ∧
        qs = (rs.drop (i+1)).map (LinkReference.TlsLower.Row.mk 0) := by
    obtain ⟨r₀,rest,cut,rfl,rfl⟩ := List.map_eq_cons_iff.mp eq.symm
    have at_ : rs[i]? = some r₀ := by have := congrArg (·[0]?) cut; simpa using this
    have lt : i < Static.count rows := by rw [same.count]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨n,vn⟩ : ∃ n : Std.Usize, n.val = i := by
      obtain ⟨len,_,vl⟩ := len_exact rows
      exact ⟨Std.Usize.ofNatCore i (by have := len.hBounds; scalar_tac),by simp⟩
    obtain ⟨r,here,_⟩ := read rows n (by omega)
    have is := same.get n r here
    rw [vn,at_] at is
    refine ⟨n,r,vn,here,Option.some.inj is,by rw [← Option.some.inj is]; exact List.mem_of_getElem? at_,by rw [at_]; exact is,?_⟩
    rw [← List.tail_drop,cut]; rfl
  have next {n : Std.Usize} {r : bald_elf_abi.Rela} (_ : rs[n.val]? = some (row r)) {o : Option bald_elf_abi.Rela}
      (at_ : ∀ j : Std.Usize, j.val = n.val + 1 → Relocations.get rows j = ok o) {j : Std.Usize} {y} (vj : j.val = n.val + 1) (here : Relocations.get rows j = ok (some y)) : o = some y := by
    have := (at_ j vj).symm.trans here
    simpa using this
  intro qs h
  induction h with
  | nil =>
    intro i eq
    refine .done ?_
    have := List.map_eq_nil_iff.mp eq.symm
    rw [List.drop_eq_nil_iff] at this
    rw [same.count]; exact this
  | @plain x rest ok _ ih =>
    intro i eq
    obtain ⟨n,r,rfl,here,is,mem,at_,tail_⟩ := take eq
    have code := easy _ ok
    rw [is] at code
    refine .step here ⟨fun no => absurd code no,(same.inside _ mem).1,fun _ _ => .inl code⟩ (fun _ => ih _ tail_) fun ⟨_,_,_,_,_,_,kind,_⟩ => ?_
    rcases kind with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] at code <;> exact absurd code (by decide)
  | @alone x rest c made _ ih =>
    intro i eq
    obtain ⟨n,r,rfl,here,is,mem,at_,tail_⟩ := take eq
    have one := single_heard same.bytes made (by rw [is]; simpa using (same.inside _ mem).1)
    rw [is] at one
    refine .step here ⟨same.own _ mem,(same.inside _ mem).1,fun _ _ => one.elim .inl fun h => .inr (.inl h)⟩ (fun _ => ih _ tail_) fun ⟨_,_,_,_,_,_,kind,_⟩ => ?_
    exact (kind.elim (fun k => (not_calls one).1 k.1) fun k => (not_calls one).2 k.1).elim
  | @pair x y rest c made _ ih =>
    intro i eq
    obtain ⟨n,r,rfl,here,is,mem,at_,tail_⟩ := take eq
    obtain ⟨j,q,vj,here',is',mem',at',tail'⟩ := take tail_
    have kind : x.record.code = 19 ∨ x.record.code = 20 := by
      obtain ⟨_,_,form,_⟩ := pair_needs made
      exact form.imp (·.1) (·.1)
    have call : Call (nats text.bytes) cx.obj (row r) (row q) := by
      rw [← is,← is']
      exact pair_heard same.bytes made (by rw [is']; exact same.calls _ mem') (by rw [is] at kind ⊢; simpa using (same.inside _ mem).2 kind)
    refine .step here ⟨same.own _ mem,(same.inside _ mem).1,fun o get => .inr (.inr ⟨q,next at_ get vj here',call⟩)⟩ (fun one => ?_) fun _ => ih _ tail'
    obtain ⟨_,_,kind,_⟩ := call
    exact (kind.elim (fun k => (not_calls one).1 k.1) fun k => (not_calls one).2 k.1).elim

#print axioms heard_of_handled
end Scan.Static
