import ExceptionSort
import LeFields
import PeLinkRowed
import PeLinkRowsFilled
import EditedBytes

/-! The stage of exceptions of the claim about PE links (clanker-docs/pe-link-claim.md) for x64 and ARM64: Windows finds the rows that Bald has
in `.pdata` before `exceptions::write` sorts them. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata
open ExceptionSort
open PeLink PeLink.Meaning PeLink.Link
namespace PeExceptionStage
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The addresses in the bytes of a row, as the claim has them. -/
def rowOf (arm : Bool) (r : List Std.U8) : Nat × Nat × Nat :=
  (LeFields.word r 0,if arm then 0 else LeFields.word r 4,LeFields.word r (r.length-4))

/-- The rows of the table in the bytes of a file. -/
def rows (t : exceptions.Table) (file : List Std.U8) : List (Nat × Nat × Nat) :=
  (List.range (used t/width t)).map fun i => rowOf t.arm64 (part file (t.file_off.val+width t*i) (width t))

/-- Row `i` of a table. -/
private theorem nth {w : Nat} : ∀ {rs : List (List Std.U8)}, (∀ r ∈ rs, r.length = w) → ∀ i (h : i < rs.length), part rs.flatten (w*i) w = rs[i]
  | r :: rs, all, 0, _ => by
    have len := all r (.head _)
    simp [part,← len]
  | r :: rs, all, i+1, h => by
    have len := all r (.head _)
    have rest := nth (fun r mem => all r (.tail _ mem)) i (by simpa using h)
    simp only [part,List.flatten_cons,List.getElem_cons_succ] at rest ⊢
    rw [← rest,List.drop_append,List.drop_eq_nil_of_le (by rw [len,Nat.mul_succ]; omega),List.nil_append,len,Nat.mul_succ,Nat.add_sub_cancel]

private theorem flat_length {w : Nat} : ∀ {rs : List (List Std.U8)}, (∀ r ∈ rs, r.length = w) → rs.flatten.length = w*rs.length
  | [], _ => by simp
  | r :: rs, all => by
    rw [List.flatten_cons,List.length_append,all r (.head _),flat_length fun r mem => all r (.tail _ mem),List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- The rows of some bytes are those of the table that they are. -/
private theorem rows_are {t : exceptions.Table} {file : List Std.U8} {rs : List (List Std.U8)} (all : ∀ r ∈ rs, r.length = width t)
    (is : part file t.file_off.val (used t) = rs.flatten) (room : t.file_off.val+used t ≤ file.length) : rows t file = rs.map (rowOf t.arm64) := by
  have pos : 0 < width t := by unfold width; split <;> omega
  have len : used t = width t*rs.length := by
    rw [← flat_length all,← is,part,List.length_take,List.length_drop]; omega
  have count : used t/width t = rs.length := by rw [len,Nat.mul_div_cancel_left _ pos]
  unfold rows
  rw [count]
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have h : i < rs.length := by simpa using h
  have fits : width t*i+width t ≤ used t := by rw [len,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  simp only [List.getElem_map,List.getElem_range]
  rw [← nth all i h,← is]
  congr 1
  simp only [part,List.drop_take,List.drop_drop,List.take_take]
  rw [Nat.min_eq_left (by omega)]

/-- The sort keeps the rows. -/
theorem rows_kept {t : exceptions.Table} {file file' : List Std.U8} {mingw : Bool} {directory : Array Std.U64 2#usize} (h : Written file t mingw directory file')
    (some_ : ¬ Empty t) : ∀ k, k ∈ rows t file' ↔ k ∈ rows t file := by
  obtain ⟨_,room,rs,out,a,b,all,perm,_⟩ := h.some_ some_
  have all' : ∀ r ∈ out, r.length = width t := fun r mem => all r (perm.mem_iff.mp mem)
  intro k
  rw [rows_are all' b (by rw [h.length]; exact room),rows_are all a room]
  exact (perm.map _).mem_iff

private theorem num_step (l : List Std.U8) (p n : Nat) : Stub.unsigned ((l.drop p).take (n+1)) = ((l[p]?).map (·.val)).getD 0 + 256 * Stub.unsigned ((l.drop (p+1)).take n) := by
  rw [← List.drop_drop]
  cases h : l.drop p with
  | nil =>
    have : l[p]? = none := by rw [List.getElem?_eq_none]; simpa using h
    simp [this,Stub.unsigned]
  | cons a t =>
    have : l[p]? = some a := by rw [← List.head?_drop,h]; rfl
    simp [this,Stub.unsigned]

/-- A number of the finished file, if its bytes are known. -/
private theorem same (b : ByteArray) (l : List Std.U8) (n : Nat) : ∀ p, (∀ i, p ≤ i → i < p+n → Relr.Elf.bytes b i = ((l[i]?).map (·.val)).getD 0) →
    Relr.Elf.number b p n = Stub.unsigned ((l.drop p).take n) := by
  induction n with
  | zero => intro p _; simp [Stub.unsigned,Relr.Elf.number,Relr.Store.read,Relr.value]
  | succ n ih =>
    intro p h
    have rest := ih (p+1) fun i lo hi => h i (by omega) (by omega)
    rw [num_step,← rest,← h p (Nat.le_refl _) (by omega)]
    simp [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,Relr.value,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

private theorem word_part {l : List Std.U8} {a n p : Nat} (fits : p+4 ≤ n) : LeFields.word (part l a n) p = LeFields.word l (a+p) := by
  unfold LeFields.word part
  rw [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]

/-- What the finished file has to have of the table: its bytes, a section that stores it, and the directory. -/
structure Finished (x : PeLink.Meaning.Output) (b : ByteArray) (t : exceptions.Table) (directory : Array Std.U64 2#usize) (file : List Std.U8) : Prop where
  /-- Nothing writes to the table afterwards. -/
  bytes : ∀ p, t.file_off.val ≤ p → p < t.file_off.val+used t → Relr.Elf.bytes b p = ((file[p]?).map (·.val)).getD 0
  directory : directory.val.map (·.val) = [(x.view.directory 3).1,(x.view.directory 3).2]
  section_ : ¬ Empty t → ∃ s ∈ x.view.regions.toList, s.address = t.rva.val ∧ s.offset = t.file_off.val ∧ used t ≤ min s.size s.stored

/-- **The exception stage for x64 and ARM64.** `file` is what Bald has before `exceptions::write`, with all rows in place. -/
theorem exceptions_stage {l : PeLink.Meaning.Link} {x : PeLink.Meaning.Output} {im : PeLink.Meaning.Image} {r : Runtime} {b : ByteArray} {kept : Thing → Bool}
    {par : bald_par.Par} {file file' : Slice Std.U8} {t : exceptions.Table} {mingw : Bool} {directory : Array Std.U64 2#usize} {own : List (Nat × Nat × Nat)}
    (run : exceptions.write par file t mingw none = ok (.Ok directory,file')) (wide : t.i386 = false) (is64 : l.options.machine ≠ .i386)
    (arm : t.arm64 = decide (l.options.machine = .arm64)) (finished : Finished x b t directory file'.val)
    (formed : Formed x r b) (machine : x.view.machine = l.options.machine) (places : Places l kept im) (fresh : im.routes = {})
    (ruled : l.Ruled) (rowed : Rowed l im (if t.rva.val = 0 ∨ used t < width t then [] else rows t file.val) own) (clear : Clear l x im own) : Excepted l x im := by
  obtain ⟨_,_,run',post⟩ := write_sorts par file t mingw wide
  have both := run.symm.trans run'
  simp only [ok.injEq,Prod.mk.injEq] at both
  obtain ⟨rfl,rfl⟩ := both
  have wrote := post directory rfl
  refine excepted formed machine places fresh (fun _ => ruled) (fun _ => rowed) ?_ clear fun e => absurd e is64
  by_cases none_ : Empty t
  · have zero := (wrote.none_ none_).1
    rw [finished.directory] at zero
    rw [no_rows formed (by simpa using (List.cons.inj zero).1),ite_eq_left (show t.rva.val = 0 ∨ used t < width t from none_)]
    simp
  rw [ite_eq_right (show ¬(t.rva.val = 0 ∨ used t < width t) from none_)]
  obtain ⟨given,room,_⟩ := wrote.some_ none_
  rw [finished.directory] at given
  have da : (x.view.directory 3).1 = t.rva.val := (List.cons.inj given).1
  have dn : (x.view.directory 3).2 = used t := (List.cons.inj (List.cons.inj given).2).1
  have there : t.rva.val ≠ 0 := fun z => none_ (.inl z)
  obtain ⟨s,mem,sa,so,fits⟩ := finished.section_ none_
  have size : rowSize x.view.machine = width t := by
    unfold rowSize width; rw [machine,arm]; by_cases h : l.options.machine = .arm64 <;> simp [h]
  have found := rows_stored formed (by rw [da]; exact there) mem (by omega) (by omega)
  have equal : x.view.unwind.toList.map (rowKey x.view.machine) = rows t file'.val := by
    rw [found,dn,size,da,sa,so,Nat.sub_self,Nat.add_zero]
    refine List.map_congr_left fun i hi => ?_
    have pos : 0 < width t := by unfold width; split <;> omega
    have inside : width t*i+width t ≤ used t := by
      have := List.mem_range.mp hi
      have := (Nat.lt_div_iff_mul_lt pos).mp this
      obtain ⟨k,hk⟩ := wrote.whole
      rw [hk] at this ⊢
      rw [← Nat.mul_succ]
      refine Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left (a := width t) (by rw [Nat.mul_comm i] at this; omega))
    have wide8 : 8 ≤ width t := by unfold width; split <;> omega
    have len : (part file'.val (t.file_off.val+width t*i) (width t)).length = width t := by
      rw [part,List.length_take,List.length_drop,wrote.length]; omega
    have num : ∀ p, p+4 ≤ width t → Relr.Elf.number b (t.file_off.val+width t*i+p) 4 = LeFields.word (part file'.val (t.file_off.val+width t*i) (width t)) p := by
      intro p hp
      rw [word_part hp]
      exact same b _ 4 _ fun j lo hi => finished.bytes j (by omega) (by omega)
    unfold PeLink.Meaning.rowAt rowOf
    rw [size,len,← num 0 (by omega),← num (width t-4) (by omega),Nat.add_zero,machine,arm]
    by_cases h : l.options.machine = .arm64
    · simp only [h,ite_true,decide_true,Prod.mk.injEq,true_and]
      exact ⟨rfl,congrArg (Relr.Elf.number b · 4) (by omega)⟩
    · have : width t = 12 := by unfold width; rw [arm]; simp [h]
      simp only [h,ite_false,decide_false,Bool.false_eq_true,Prod.mk.injEq]
      exact ⟨rfl,num 4 (by omega),congrArg (Relr.Elf.number b · 4) (by omega)⟩
  rw [equal]
  exact rows_kept wrote none_

/-- The rows before the sort, as `rowed` has them. `b` are the bytes of `file`. -/
theorem rows_table {l : PeLink.Meaning.Link} {t : exceptions.Table} {file : List Std.U8} {b : ByteArray} (arm : t.arm64 = decide (l.options.machine = .arm64))
    (bytes : ∀ p, Relr.Elf.bytes b p = ((file[p]?).map (·.val)).getD 0) (room : t.file_off.val+used t ≤ file.length) :
    rows t file = tableAt l.options.machine b t.file_off.val (used t) := by
  have size : rowSize l.options.machine = width t := by
    unfold rowSize width; rw [arm]; by_cases h : l.options.machine = .arm64 <;> simp [h]
  unfold rows tableAt
  rw [size]
  refine List.map_congr_left fun i mem => ?_
  have wide8 : 8 ≤ width t := by unfold width; split <;> omega
  have inside : width t*i+width t ≤ used t := by
    have := (Nat.le_div_iff_mul_le (by omega)).mp (List.mem_range.mp mem)
    rwa [Nat.mul_comm,Nat.mul_succ] at this
  have num : ∀ p, p+4 ≤ width t → LeFields.word (part file (t.file_off.val+width t*i) (width t)) p = Relr.Elf.number b (t.file_off.val+width t*i+p) 4 := by
    intro p hp
    rw [word_part hp]
    exact (same b file 4 _ fun j _ _ => bytes j).symm
  have len : (part file (t.file_off.val+width t*i) (width t)).length = width t := by
    rw [part,List.length_take,List.length_drop]; omega
  unfold rowOf PeLink.Meaning.rowAt
  rw [size,len,num 0 (by omega),num (width t-4) (by omega),Nat.add_zero,arm]
  by_cases h : l.options.machine = .arm64
  · simp only [h,decide_true,ite_true,Prod.mk.injEq,true_and]
    exact congrArg (Relr.Elf.number b · 4) (by omega)
  · have : width t = 12 := by unfold width; rw [arm]; simp [h]
    simp only [h,decide_false,Bool.false_eq_true,ite_false,Prod.mk.injEq,true_and]
    exact ⟨num 4 (by omega),congrArg (Relr.Elf.number b · 4) (by omega)⟩

/-- **What `exceptions_stage` asks of the table,** from the row sections of the inputs in it. -/
theorem table_rowed {l : PeLink.Meaning.Link} {im : PeLink.Meaning.Image} {t : exceptions.Table} {file : List Std.U8} {b : ByteArray} {own : List (Nat × Nat × Nat)}
    (arm : t.arm64 = decide (l.options.machine = .arm64)) (bytes : ∀ p, Relr.Elf.bytes b p = ((file[p]?).map (·.val)).getD 0)
    (room : t.file_off.val+used t ≤ file.length) (empty : t.rva.val = 0 → used t = 0)
    (each : ∀ f n s i, l.RowOf im f n s i → ∃ p, RowsIn l im b t.file_off.val p f n s ∧ p+s.data.size ≤ used t)
    (nothing_else : ∀ i, i < used t/rowSize l.options.machine → rowAt l.options.machine b (t.file_off.val+rowSize l.options.machine*i) ∈ own ∨
      ∃ f n s p, RowsIn l im b t.file_off.val p f n s ∧ p ≤ rowSize l.options.machine*i ∧ rowSize l.options.machine*i < p+s.data.size) :
    Rowed l im (if t.rva.val = 0 ∨ used t < width t then [] else rows t file) own := by
  have all := rowed each nothing_else
  rw [← rows_table arm bytes room] at all
  split
  · rename_i none_
    have pos : 0 < width t := by unfold width; split <;> omega
    have few : used t/width t = 0 := Nat.div_eq_of_lt (none_.elim (fun z => by rw [empty z]; exact pos) id)
    have nothing : rows t file = [] := by unfold rows; rw [few]; rfl
    rwa [nothing] at all
  · exact all

/-- **Only the table changes,** with the room for patches behind it. -/
theorem table_edited {par : bald_par.Par} {file out : Slice Std.U8} {t : exceptions.Table} {mingw : Bool} {r} (wide : t.i386 = false)
    (run : exceptions.write par file t mingw none = ok (.Ok r,out)) :
    Edited (LinkBytes.bytes file.val) (LinkBytes.bytes out.val) [(t.file_off.val,used t+t.reserve.2.val)] := by
  obtain ⟨r',out',run',all⟩ := write_sorts par file t mingw wide
  have same := run.symm.trans run'
  simp only [Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  have h := all r rfl
  refine EditedBytes.edited h.length fun i free => h.others i ?_
  have free := free _ (.head _)
  dsimp only at free
  omega

#print axioms table_edited
#print axioms exceptions_stage
#print axioms table_rowed
end PeExceptionStage
