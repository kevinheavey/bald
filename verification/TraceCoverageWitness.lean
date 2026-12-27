import TraceCoverage
import TraceCoverageBytes
import LinkEvaluate

/-! Kernel tests of the trace condition alone. Both readers run on the complete files.
The selection and placement are supplied here, not inferred by a driver theorem. -/
namespace TraceCoverage
open SystemLink SystemLink.Meaning LinkReference.Equivalence

/-- One regular object, no discarded sections, its .text at the entry point. -/
def sample (o : ObjectFile) (f : File) : Case :=
  let source : Resolved := {files := #[o], dropped := #[{}]}
  let program : Selection := {
    options := {fixed := true}
    link := ⟨source,#[]⟩
    atoms := #[⟨0,o.sections[1]!⟩]
    named := {0} }
  ⟨program,{base := ({} : Std.HashMap Meaning.Section Nat).insert (0,1) f.view.start,
            startup := some (0,0)},f⟩

def reads (input output : ByteArray) (test : Case → Bool) : Bool :=
  match ObjectFile.read "exit.o" input, File.open output (some (0,0)) with
  | .ok o, .ok f => test (sample o f)
  | _, _ => false

def FromBytes (input output : ByteArray) (c : Case) : Prop :=
  ∃ o f, ObjectFile.read "exit.o" input = .ok o ∧
    File.open output (some (0,0)) = .ok f ∧ c = sample o f

theorem read_ok {input output test} (h : reads input output test = true) :
    ∃ c, FromBytes input output c ∧ test c = true := by
  unfold reads at h
  split at h
  · rename_i o f ho hf
    exact ⟨_,⟨o,f,ho,hf,rfl⟩,h⟩
  · contradiction

def exit37 : List Nat := [0xb8,60,0,0,0,0xbf,37,0,0,0,0x0f,5]

/-- ET_EXEC without PT_DYNAMIC or PT_INTERP. Both the input and the mapped
entry contain the same exit system call. -/
def executable (c : Case) : Bool :=
  c.view.kind == 2 && c.view.segments.all (fun s => s.kind != 2 && s.kind != 3) &&
  c.program.atoms[0]!.data.index == 1 && (c.data 0).name == ".text" &&
  (c.data 0).code && (c.data 0).size == 12 &&
  (c.data 0).data.toList.map UInt8.toNat == exit37 && c.has c.view.start exit37

theorem present {input output c} (read : FromBytes input output c)
    (runs : executable c = true) : (0,c.view.start) ∈ c.present := by
  obtain ⟨o,f,_,_,rfl⟩ := read
  have index : o.sections[1]!.index = 1 := by
    simp only [executable, Bool.and_eq_true, beq_iff_eq] at runs
    exact runs.1.1.1.1.1.2
  unfold Case.present
  apply List.mem_filterMap.mpr
  refine ⟨0, List.mem_range.mpr (by change 0 < 1; decide), ?_⟩
  change Option.map (fun a => (0,a)) ((({} : Std.HashMap Meaning.Section Nat).insert (0,1) f.view.start)[((0,o.sections[1]!.index) : Meaning.Section)]?) = _
  simp [index, sample, Case.view]

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

-- Use the proved list implementation of relocation lookup. Reducing a hash
-- bucket index directly would depend on the host word size.
-- Rewrite the reader before applying it to the fixtures so checking the
-- rewrite itself doesn't evaluate the files a second time.
private theorem baseline :
    reads object image (fun c => executable c && quiet c && bare c.view) = true := by
  conv =>
    lhs; arg 0
    delta reads ObjectFile.read ObjectFile.decode readSection
    simp only [LinkEvaluate.tables_plain]
  decide +kernel

theorem untraced :
    ∃ c, FromBytes object image c ∧ executable c = true ∧ (0,c.view.start) ∈ c.present ∧
      c.Untraced ∧ bare c.view = true ∧ c.traces = none ∧ Delivers Stage.traces c := by
  obtain ⟨c,read,h⟩ := read_ok baseline
  simp only [Bool.and_eq_true] at h
  exact ⟨c,read,h.1.1,present read h.1.1,(quiet_iff c).mp h.1.2,h.2,absent h.2,delivers h.1.2 h.2⟩

def entryRow (c : Case) : Case.Trace := (c.view.start,12,[0,0],1,[0,3,8])

def hasRow (c : Case) : Bool :=
  c.traces.any fun (a,p,t) => t.sorted && c.said a p t == [entryRow c]

/-- The control object itself has an allocated .sframe at index 4, and
the matching output decodes to the row for the entry function. -/
theorem framed :
    ∃ c, FromBytes framedObject framedImage c ∧ executable c = true ∧
      ¬ c.Untraced ∧ hasRow c = true := by
  have checked : reads framedObject framedImage (fun c =>
      executable c && (Live.places c.link.source).contains (0,4) &&
      Traces.named c.link.source.files[0]!.sections[4]! && hasRow c) = true := by
    conv =>
      lhs; arg 0
      delta reads ObjectFile.read ObjectFile.decode readSection
      simp only [LinkEvaluate.tables_plain]
    decide +kernel
  obtain ⟨c,read,h⟩ := read_ok checked
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  refine ⟨c,read,h.1.1.1,?_,h.2⟩
  intro inputs
  have dropped := inputs (0,4) h.1.1.2 h.1.2
  obtain ⟨o,f,_,_,rfl⟩ := read
  change (∅ : Std.HashSet Nat).contains 4 = true at dropped
  simp at dropped

-- The input section checks depend only on the object. The segment and
-- mapped code checks, like the trace row, depend only on the opened file.
private theorem swap_output {o o' : ObjectFile} {f f' : File}
    (input : executable (sample o f) = true)
    (output : executable (sample o' f') = true) :
    executable (sample o f') = true := by
  simp only [executable, Bool.and_eq_true, and_assoc] at input output ⊢
  obtain ⟨_,_,index,name,code,size,bytes,_⟩ := input
  obtain ⟨kind,segments,_,_,_,_,_,mapped⟩ := output
  exact ⟨kind,segments,index,name,code,size,bytes,mapped⟩

private theorem reads_of_sample {input output} {test : Case → Bool} {o : ObjectFile} {f : File}
    (ho : ObjectFile.read "exit.o" input = .ok o)
    (hf : File.open output (some (0,0)) = .ok f)
    (ok : test (sample o f) = true) : reads input output test = true := by
  unfold reads
  rw [ho,hf]
  exact ok

/-- The very same code in the control file has a sorted row. Assigning that
file to the untraced input wrongly describes live code as synthetic. -/
theorem mismatch :
    ∃ c, FromBytes object framedImage c ∧ executable c = true ∧ c.Untraced ∧
      bare c.view = false ∧ hasRow c = true ∧ ¬ Delivers Stage.traces c := by
  have checked : reads object framedImage
      (fun c => executable c && quiet c && !bare c.view && hasRow c) = true := by
    obtain ⟨_,⟨o,f,ho,_,rfl⟩,input,_,q,_⟩ := untraced
    obtain ⟨_,⟨o',f',_,hf,rfl⟩,output,_,row⟩ := framed
    have header : bare (sample o' f').view = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      unfold hasRow at row
      rw [absent h] at row
      exact Bool.false_ne_true row
    apply reads_of_sample ho hf
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨swap_output input output,(quiet_iff _).mpr q⟩,header⟩,row⟩
  obtain ⟨c,read,h⟩ := read_ok checked
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨runs,q⟩,header⟩,row⟩ := h
  have inputs := (quiet_iff c).mp q
  refine ⟨c,read,runs,inputs,header,row,?_⟩
  have live := present read runs
  simp only [executable, Bool.and_eq_true, beq_iff_eq] at runs
  unfold hasRow at row
  cases found : c.traces with
  | none => rw [found] at row; contradiction
  | some x =>
    obtain ⟨a,p,t⟩ := x
    simp only [found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at row
    exact unexpected inputs found row.2 live runs.1.1.1.2
      (by rw [runs.1.1.2]; decide) (by simp [entryRow])

end TraceCoverage
