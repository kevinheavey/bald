import ImportArranged
import ImportTable

/-! The parts of an import table that is arranged one after another have room, and none overlaps another. -/
open Aeneas Aeneas.Std Result bald_pe_import
open PeBytes (raw)
open PeParts ImportWrites
open ImportTable (table nullPart)
open ImportSizes ImportGroups ImportPlaces ImportArranged
namespace ImportLayout
set_option linter.unusedSimpArgs false

/-! ## Places of hints and names -/

/-- Hints and names have places that go up. -/
theorem hint_cells : ∀ {ps : List ImportPlan} {a b : Nat}, Hinted a ps b → ∃ H : Nat → Nat, Monotone H ∧ H 0 = a ∧ H ps.length = b ∧
    ∀ (i : Nat) (p : ImportPlan), ps[i]? = some p → p.by_ordinal = false → p.hint_name_off.val = H i ∧ H i+p.name.bytes.val.length+3 ≤ H (i+1)
  | [], a, _, h => ⟨fun _ => a,monotone_const,rfl,h,by simp⟩
  | p :: ps, a, b, h => by
    obtain ⟨c,le,rest,own⟩ : ∃ c, a ≤ c ∧ Hinted c ps b ∧ (p.by_ordinal = false → p.hint_name_off.val = a ∧ a+p.name.bytes.val.length+3 ≤ c) := by
      unfold Hinted at h
      split at h
      · rename_i is
        exact ⟨a,Nat.le_refl _,h,fun no => by simp [no] at is⟩
      · obtain ⟨at_,c,le,rest⟩ := h
        exact ⟨c,by omega,rest,fun _ => ⟨at_,le⟩⟩
    obtain ⟨H,up,start,stop,each⟩ := hint_cells rest
    refine ⟨fun i => match i with | 0 => a | i+1 => H i,monotone_nat_of_le_succ fun i => ?_,rfl,stop,fun i q at_ no => ?_⟩
    · cases i with
      | zero => simpa [start] using le
      | succ i => exact up (Nat.le_succ i)
    · cases i with
      | zero =>
        cases Option.some.inj at_
        have := own no
        exact ⟨this.1,by simpa [start] using this.2⟩
      | succ i => exact each i q (by simpa using at_) no

theorem string_cells : ∀ {ds : List DllPlan} {a b : Nat}, Strung a ds b → ∃ N : Nat → Nat, Monotone N ∧ N 0 = a ∧ N ds.length = b ∧
    ∀ (i : Nat) (d : DllPlan), ds[i]? = some d → d.name_rva_off.val = N i ∧ N i+d.name.bytes.val.length+1 ≤ N (i+1)
  | [], a, _, h => ⟨fun _ => a,monotone_const,rfl,h,by simp⟩
  | d :: ds, a, b, ⟨at_,rest⟩ => by
    obtain ⟨N,up,start,stop,each⟩ := string_cells rest
    refine ⟨fun i => match i with | 0 => a | i+1 => N i,monotone_nat_of_le_succ fun i => ?_,rfl,stop,fun i e there => ?_⟩
    · cases i with
      | zero => simp [start]; omega
      | succ i => exact up (Nat.le_succ i)
    · cases i with
      | zero =>
        cases Option.some.inj there
        exact ⟨at_,by simp [start]⟩
      | succ i => exact each i e (by simpa using there)

/-! ## Cells -/

/-- The places of the libraries: rows, lookup tables, address tables, hints and names. -/
structure Cells (R I A H N : Nat → Nat) (n size : Nat) : Prop where
  rows : Monotone R
  lookups : Monotone I
  addresses : Monotone A
  hints : Monotone H
  names : Monotone N
  first : R (n+1) ≤ I 0
  second : I n ≤ A 0
  third : A n ≤ H 0
  fourth : H n ≤ N 0
  last : N n ≤ size

/-- A part is in one of the places of library `j`. -/
def Inside (R I A H N : Nat → Nat) (j : Nat) (p : Part) : Prop :=
  (R j ≤ p.off ∧ p.off+p.bytes.length ≤ R (j+1)) ∨ (I j ≤ p.off ∧ p.off+p.bytes.length ≤ I (j+1)) ∨ (A j ≤ p.off ∧ p.off+p.bytes.length ≤ A (j+1)) ∨
    (H j ≤ p.off ∧ p.off+p.bytes.length ≤ H (j+1)) ∨ (N j ≤ p.off ∧ p.off+p.bytes.length ≤ N (j+1))

variable {R I A H N : Nat → Nat} {n size : Nat}

theorem Inside.clear (c : Cells R I A H N n size) {i j : Nat} {p q : Part} (h : Inside R I A H N i p) (k : Inside R I A H N j q) (lt : i < j) (small : j < n) :
    Clear p q := by
  have all {F : Nat → Nat} (up : Monotone F) : F 0 ≤ F i ∧ F (i+1) ≤ F j ∧ F (j+1) ≤ F n := ⟨up (by omega),up (by omega),up (by omega)⟩
  have r := all c.rows
  have rn := c.rows (show n ≤ n+1 by omega)
  have l := all c.lookups
  have a := all c.addresses
  have h' := all c.hints
  have n' := all c.names
  have := c.first
  have := c.second
  have := c.third
  have := c.fourth
  have := c.rows (show j ≤ j+1 by omega)
  have := c.lookups (show j ≤ j+1 by omega)
  have := c.addresses (show j ≤ j+1 by omega)
  have := c.hints (show j ≤ j+1 by omega)
  have := c.names (show j ≤ j+1 by omega)
  have := c.lookups (show i ≤ i+1 by omega)
  have := c.addresses (show i ≤ i+1 by omega)
  have := c.hints (show i ≤ i+1 by omega)
  have := c.names (show i ≤ i+1 by omega)
  have := c.rows (show i ≤ i+1 by omega)
  unfold Clear
  rcases h with h | h | h | h | h <;> rcases k with k | k | k | k | k <;> omega

/-! ## The parts of one library -/

/-- Where the parts of a library are: its row, its tables, its hints from `h` on, and its name. -/
structure Own (w : Nat) (d : DllPlan) (h : Nat → Nat) (hints last : Nat) : Prop where
  up : Monotone h
  tables : d.ilt_off.val+(d.imports.val.length+1)*w ≤ d.iat_off.val
  row : d.descriptor_off.val+20 ≤ d.ilt_off.val
  text : d.iat_off.val+(d.imports.val.length+1)*w ≤ h 0
  hints_end : h d.imports.val.length = hints
  label : hints ≤ d.name_rva_off.val
  room : d.name_rva_off.val+d.name.bytes.val.length+1 ≤ last
  each : ∀ (k : Nat) (p : ImportPlan), d.imports.val[k]? = some p → p.by_ordinal = false → p.hint_name_off.val = h k ∧ h k+p.name.bytes.val.length+3 ≤ h (k+1)

variable {w rva iatRva : Nat} {d : DllPlan} {h : Nat → Nat} {hints name_ : Nat}

private theorem row_in {p : Part} (mem : p ∈ rowParts rva iatRva d) : d.descriptor_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.descriptor_off.val+20 := by
  simp only [rowParts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega

private theorem import_in (own : Own w d h hints name_) {q : ImportPlan × Nat} (there : d.imports.val[q.2]? = some q.1) {p : Part} (mem : p ∈ importParts w rva d q) :
    (p.off = d.ilt_off.val+q.2*w ∧ p.bytes.length = w) ∨ (p.off = d.iat_off.val+q.2*w ∧ p.bytes.length = w) ∨
      h q.2 ≤ p.off ∧ p.off+p.bytes.length ≤ h (q.2+1) := by
  rcases List.mem_append.mp mem with mem | mem
  · simp only [entryParts,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl ⟨rfl,by simp⟩
    · exact .inr (.inl ⟨rfl,by simp⟩)
  · unfold nameParts at mem
    split at mem
    · cases mem
    · rename_i ord
      obtain ⟨at_,room⟩ := own.each q.2 q.1 there (by simpa using ord)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      refine .inr (.inr ?_)
      rcases mem with rfl | rfl | rfl <;>
        simp only [PeLink.Tables.leBytes_length,PeBytes.raw_length,List.length_cons,List.length_nil] <;> omega

private theorem end_in (own : Own w d h hints name_) {p : Part} (mem : p ∈ endParts w d) :
    (d.name_rva_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ name_) ∨ (p.off = d.ilt_off.val+d.imports.val.length*w ∧ p.bytes.length = w) ∨
      (p.off = d.iat_off.val+d.imports.val.length*w ∧ p.bytes.length = w) := by
  have := own.room
  simp only [endParts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine .inl ?_
    simp only [PeBytes.raw_length]; omega
  · refine .inl ?_
    simp only [List.length_cons,List.length_nil]; omega
  · exact .inr (.inl (by simp))
  · exact .inr (.inr (by simp))

private theorem numbered {α : Type} {xs : List α} {q : α × Nat} (mem : q ∈ xs.zipIdx) : xs[q.2]? = some q.1 := by
  simpa using (List.mem_zipIdx_iff_getElem?.mp (show (q.1,q.2) ∈ xs.zipIdx from mem))

theorem own_clear (own : Own w d h hints name_) : (dllParts w rva iatRva d).Pairwise Clear := by
  have tables := own.tables
  have text := own.text
  have row := own.row
  have grow : (d.imports.val.length+1)*w = d.imports.val.length*w+w := by ring
  have top (k : Nat) (lt : k < d.imports.val.length) : k*w+w ≤ d.imports.val.length*w := by
    calc k*w+w = (k+1)*w := by ring
      _ ≤ _ := Nat.mul_le_mul_right w lt
  have ends (k : Nat) (lt : k < d.imports.val.length) : h 0 ≤ h k ∧ h (k+1) ≤ hints := ⟨own.up (by omega),own.hints_end ▸ own.up (by omega)⟩
  have all : h 0 ≤ hints := own.hints_end ▸ own.up (by omega)
  have label := own.label
  unfold dllParts
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_,?_,?_⟩,?_,?_⟩
  · simp [rowParts,Clear]
  · refine List.pairwise_flatMap.mpr ⟨fun q mem => ?_,?_⟩
    · have there := numbered mem
      have lt := (List.getElem?_eq_some_iff.mp there).1
      have a := top q.2 lt
      have b := ends q.2 lt
      refine List.pairwise_append.mpr ⟨?_,?_,fun x mx y my => ?_⟩
      · simp only [entryParts,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq,Clear,PeLink.Tables.leBytes_length,
          List.Pairwise.nil,and_true,false_implies,implies_true]
        omega
      · unfold nameParts
        split
        · exact .nil
        · simp [Clear,PeBytes.raw_length]
      · simp only [entryParts,List.mem_cons,List.not_mem_nil,or_false] at mx
        unfold nameParts at my
        split at my
        · cases my
        · rename_i ord
          obtain ⟨at_,room⟩ := own.each q.2 q.1 there (by simpa using ord)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at my
          rcases mx with rfl | rfl <;> rcases my with rfl | rfl | rfl <;> simp only [Clear,PeLink.Tables.leBytes_length] <;> omega
    · refine List.Pairwise.imp_of_mem (R := fun q r : ImportPlan × Nat => q.2 < r.2) (fun {q r} mq mr lt x mx y my => ?_) ?_
      · have hq := numbered mq
        have hr := numbered mr
        have lr := (List.getElem?_eq_some_iff.mp hr).1
        have a := top q.2 (by omega)
        have b := top r.2 lr
        have c := ends q.2 (by omega)
        have e := ends r.2 lr
        have f : q.2*w+w ≤ r.2*w := by
          calc q.2*w+w = (q.2+1)*w := by ring
            _ ≤ _ := Nat.mul_le_mul_right w lt
        have g : h (q.2+1) ≤ h r.2 := own.up lt
        unfold Clear
        rcases import_in own hq mx with u | u | u <;> rcases import_in own hr my with v | v | v <;> omega
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj lt
        simpa using lt
  · intro x mx y my
    obtain ⟨q,mq,my⟩ := List.mem_flatMap.mp my
    have there := numbered mq
    have a := top q.2 (List.getElem?_eq_some_iff.mp there).1
    have b := ends q.2 (List.getElem?_eq_some_iff.mp there).1
    have r := row_in mx
    unfold Clear
    rcases import_in own there my with v | v | v <;> omega
  · simp only [endParts,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Clear,PeBytes.raw_length,List.length_cons,
      List.length_nil,List.length_replicate,List.Pairwise.nil,and_true,false_implies,implies_true]
    omega
  · intro x mx y my
    have v := end_in own my
    unfold Clear
    rcases List.mem_append.mp mx with mx | mx
    · have r := row_in mx
      omega
    · obtain ⟨q,mq,mx⟩ := List.mem_flatMap.mp mx
      have there := numbered mq
      have a := top q.2 (List.getElem?_eq_some_iff.mp there).1
      have b := ends q.2 (List.getElem?_eq_some_iff.mp there).1
      rcases import_in own there mx with u | u | u <;> rcases v with v | v | v <;> omega

/-- Every part of the library is in one of its places. -/
theorem own_in (own : Own w d h hints name_) {p : Part} (mem : p ∈ dllParts w rva iatRva d) :
    (d.descriptor_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.descriptor_off.val+20) ∨
    (d.ilt_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.ilt_off.val+(d.imports.val.length+1)*w) ∨
    (d.iat_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.iat_off.val+(d.imports.val.length+1)*w) ∨
    (h 0 ≤ p.off ∧ p.off+p.bytes.length ≤ hints) ∨ (d.name_rva_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ name_) := by
  have grow : (d.imports.val.length+1)*w = d.imports.val.length*w+w := by ring
  unfold dllParts at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact .inl (row_in mem)
    · obtain ⟨q,mq,mem⟩ := List.mem_flatMap.mp mem
      have there := numbered mq
      have lt := (List.getElem?_eq_some_iff.mp there).1
      have a : q.2*w+w ≤ d.imports.val.length*w := by
        calc q.2*w+w = (q.2+1)*w := by ring
          _ ≤ _ := Nat.mul_le_mul_right w lt
      have b : h 0 ≤ h q.2 ∧ h (q.2+1) ≤ hints := ⟨own.up (by omega),own.hints_end ▸ own.up (by omega)⟩
      rcases import_in own there mem with v | v | v <;> omega
  · rcases end_in own mem with v | v | v <;> omega

/-! ## The whole table -/

private theorem taken {gs : List Library} {w j : Nat} {g : Library} (at_ : gs[j]? = some g) : room w (gs.take (j+1)) = room w (gs.take j)+(g.2.val.length+1)*w := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.take_succ_eq_append_getElem lt,room_append,is]
  simp [room]

private theorem room_up (gs : List Library) (w : Nat) : Monotone fun j => room w (gs.take j) := by
  refine monotone_nat_of_le_succ fun j => ?_
  cases at_ : gs[j]? with
  | some g => simp only [taken at_]; omega
  | none =>
    have := List.getElem?_eq_none_iff.mp at_
    simp only [List.take_of_length_le this,List.take_of_length_le (Nat.le_succ_of_le this),le_refl]

/-- The imports of the libraries before number `j`. -/
private def before (ds : List DllPlan) (j : Nat) : Nat := ((ds.take j).flatMap fun d => d.imports.val).length

private theorem before_up (ds : List DllPlan) : Monotone (before ds) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold before
  rw [List.take_add_one,List.flatMap_append,List.length_append]
  omega

private theorem before_next {ds : List DllPlan} {j : Nat} {d : DllPlan} (at_ : ds[j]? = some d) : before ds (j+1) = before ds j+d.imports.val.length := by
  unfold before
  rw [List.take_add_one,at_,List.flatMap_append,List.length_append]
  simp

private theorem import_at {ds : List DllPlan} {j k : Nat} {d : DllPlan} {p : ImportPlan} (at_ : ds[j]? = some d) (there : d.imports.val[k]? = some p) :
    (ds.flatMap fun d => d.imports.val)[before ds j+k]? = some p := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  have parts : ds = ds.take j ++ d :: ds.drop (j+1) := by rw [← is,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  generalize is_ : before ds j+k = n
  unfold before at is_
  conv => lhs; rw [parts]
  rw [List.flatMap_append,List.getElem?_append_right (by omega),List.flatMap_cons]
  have : n-((ds.take j).flatMap fun d => d.imports.val).length = k := by omega
  rw [this,List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]
  exact there

/-- **An arranged table has its parts apart, and room for all.** The lookup tables come after the rows, and the address tables after those. -/
theorem table_clear {size ilt iat w : Nat} {gs : List Library} {t : Idata} (h : Arranged 0 size ilt iat w gs t) (rows : 20*gs.length+20 ≤ ilt)
    (addresses : ilt+room w gs ≤ iat) (rva iatRva : Nat) :
    (table w rva iatRva t).Pairwise Clear ∧ ∀ p ∈ table w rva iatRva t, p.off+p.bytes.length ≤ t.size.val := by
  obtain ⟨first,second,f1,f2,f3,hinted,strung⟩ := h.texts
  obtain ⟨H,hup,h0,hn,heach⟩ := hint_cells hinted
  obtain ⟨N,nup,n0,nn,neach⟩ := string_cells strung
  have count := h.count
  have dir := h.directory
  have whole : room w (gs.take gs.length) = room w gs := by rw [List.take_length]
  have total : before t.dlls.val t.dlls.val.length = (t.dlls.val.flatMap fun d => d.imports.val).length := by unfold before; rw [List.take_length]
  have cells : Cells (fun j => 20*j) (fun j => ilt+room w (gs.take j)) (fun j => iat+room w (gs.take j)) (fun j => H (before t.dlls.val j)) N gs.length t.size.val := by
    refine ⟨fun a b le => by omega,fun a b le => by have := room_up gs w le; dsimp only at this ⊢; omega,
      fun a b le => by have := room_up gs w le; dsimp only at this ⊢; omega,fun a b le => hup (before_up _ le),nup,?_,?_,?_,?_,?_⟩
    · omega
    · rw [whole]; omega
    · have : before t.dlls.val 0 = 0 := by simp [before]
      rw [whole,this,h0]; omega
    · rw [← count,total,hn,n0]
    · rw [← count,nn]
  have own (j : Nat) (d : DllPlan) (at_ : t.dlls.val[j]? = some d) : Own w d (fun k => H (before t.dlls.val j+k)) (H (before t.dlls.val (j+1))) (N (j+1)) ∧
      ∀ p ∈ dllParts w rva iatRva d, Inside (fun j => 20*j) (fun j => ilt+room w (gs.take j)) (fun j => iat+room w (gs.take j)) (fun j => H (before t.dlls.val j)) N j p := by
    have small : j < gs.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨e,there,fits⟩ := h.placed j _ (List.getElem?_eq_getElem small)
    cases Option.some.inj (at_.symm.trans there)
    have len : d.imports.val.length = gs[j].2.val.length := fits.imports.length_eq.symm
    have next := taken (w := w) (List.getElem?_eq_getElem small)
    have up := room_up gs w (show j+1 ≤ gs.length from small)
    have more := room_up gs w (show 0 ≤ j by omega)
    dsimp only at up more
    rw [whole] at up
    have low : H 0 ≤ H (before t.dlls.val j+0) := hup (by omega)
    have high : H (before t.dlls.val (j+1)) ≤ second := by rw [← hn,← total]; exact hup (before_up _ (by omega))
    have nlow : N 0 ≤ N j := nup (by omega)
    have label := neach j d at_
    have own : Own w d (fun k => H (before t.dlls.val j+k)) (H (before t.dlls.val (j+1))) (N (j+1)) := by
      refine ⟨fun a b le => hup (by omega),?_,?_,?_,by rw [before_next at_],by omega,by omega,fun k p at' no => heach _ p (import_at at_ at') no⟩
      · rw [fits.ilt,fits.iat,len]; omega
      · rw [fits.row,fits.ilt]; omega
      · rw [fits.iat,len]; omega
    refine ⟨own,fun p mem => ?_⟩
    have := own_in own mem
    rw [fits.row,fits.ilt,fits.iat,len,label.1] at this
    unfold Inside
    dsimp only
    rw [next]
    simp only [Nat.add_zero] at this
    omega
  have null_in : Inside (fun j => 20*j) (fun j => ilt+room w (gs.take j)) (fun j => iat+room w (gs.take j)) (fun j => H (before t.dlls.val j)) N gs.length (nullPart t) := by
    left
    simp only [nullPart,List.length_replicate,dir,count]
    omega
  have limits : ∀ j ≤ gs.length, ilt+room w (gs.take j) ≤ t.size.val ∧ iat+room w (gs.take j) ≤ t.size.val ∧ H (before t.dlls.val j) ≤ t.size.val ∧ N j ≤ t.size.val := by
    intro j le
    have a := cells.lookups le
    have b := cells.addresses le
    have c := cells.hints le
    have d := cells.names le
    have := cells.second
    have := cells.third
    have := cells.fourth
    have := cells.last
    have := cells.addresses (Nat.zero_le gs.length)
    have := cells.hints (Nat.zero_le gs.length)
    have := cells.names (Nat.zero_le gs.length)
    omega
  have fits_all : ∀ p ∈ table w rva iatRva t, p.off+p.bytes.length ≤ t.size.val := by
    intro p mem
    have base := (limits 0 (by omega)).1
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [nullPart,List.length_replicate,dir,count]
      omega
    · obtain ⟨d,md,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨j,lt,is⟩ := List.getElem_of_mem md
      have small : j < gs.length := count ▸ lt
      have l := limits (j+1) small
      have := (own j d (List.getElem?_eq_some_iff.mpr ⟨lt,is⟩)).2 p mem
      unfold Inside at this
      dsimp only at this
      omega
  refine ⟨List.pairwise_cons.mpr ⟨fun q mem => ?_,?_⟩,fits_all⟩
  · obtain ⟨d,md,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,lt,is⟩ := List.getElem_of_mem md
    have small : j < gs.length := count ▸ lt
    have here := (own j d (List.getElem?_eq_some_iff.mpr ⟨lt,is⟩)).2 q mem
    have a := cells.lookups (Nat.zero_le j)
    have b := cells.addresses (Nat.zero_le j)
    have c := cells.hints (Nat.zero_le j)
    have e := cells.names (Nat.zero_le j)
    have a' := cells.lookups (Nat.zero_le gs.length)
    have b' := cells.addresses (Nat.zero_le gs.length)
    have c' := cells.hints (Nat.zero_le gs.length)
    have := cells.first
    have := cells.second
    have := cells.third
    have := cells.fourth
    unfold Inside at here
    dsimp only at *
    simp only [Clear,nullPart,List.length_replicate,dir,count]
    omega
  · refine List.pairwise_flatMap.mpr ⟨fun d md => ?_,?_⟩
    · obtain ⟨j,lt,is⟩ := List.getElem_of_mem md
      exact own_clear (own j d (List.getElem?_eq_some_iff.mpr ⟨lt,is⟩)).1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj lt x mx y my
      exact (own i _ (List.getElem?_eq_getElem hi)).2 x mx |>.clear cells ((own j _ (List.getElem?_eq_getElem hj)).2 y my) lt (count ▸ hj)

#print axioms table_clear
#print axioms own_clear
#print axioms own_in
#print axioms hint_cells
#print axioms string_cells
#print axioms Inside.clear
end ImportLayout
