import TraceJoin
import TracesStage

/-! The stage `traces`: Bald's joined table tells for each function what the inputs say about it. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceStore TraceRow TraceMove TraceWrite TraceLoop TraceKeep TraceSection TraceStarts TraceJoin
open SystemLink (Machine Traces.Row Traces.Table Traces.Kept)
namespace TraceStage
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- What is there for each row of a table. -/
theorem table_reads {m : Machine} {b : ByteArray} {p top : Nat} {t : SystemLink.Traces.Table} (reads : SystemLink.Traces.table m b p top = some t) :
    top ≤ b.size ∧ t.stop ≤ top ∧ (t.version = 2 ∨ t.version = 3) ∧ ∀ r ∈ t.rows, r.site < t.stop ∧ ∃ block, r.first = block+(if t.version = 3 then 5 else 0) ∧ r.first+r.length ≤ t.stop ∧
      Reads m b t.version r.site block r.size r.count r.form r.length := by
  unfold SystemLink.Traces.table at reads
  obtain ⟨_,g1,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨_,g2,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨_,g3,reads⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨rows,all_,reads⟩ := Option.bind_eq_some_iff.mp reads
  have fact : ∀ {q : Bool}, (guard (q = true) : Option Unit) = some () → q = true := by
    intro q h; cases q with
    | true => rfl
    | false => simp [guard] at h
  have g1 := fact g1
  have g2 := fact g2
  have g3 := fact g3
  cases Option.some.inj reads
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at g1 g2 g3
  have mix : Relr.Elf.bytes b (p+2) = 2 ∨ Relr.Elf.bytes b (p+2) = 3 := g2.imp id fun h => h.1
  refine ⟨g1.1.2,g3.1,mix,fun r mem => ?_⟩
  have found : ∀ (xs : List Nat) (rs : List SystemLink.Traces.Row) (f : Nat → Option SystemLink.Traces.Row), xs.mapM f = some rs → ∀ r ∈ rs, ∃ i ∈ xs, f i = some r := by
    intro xs
    induction xs with
    | nil => intro rs f h r mem; cases h; cases mem
    | cons x xs ih =>
      intro rs f h r mem
      rw [List.mapM_cons] at h
      obtain ⟨y,one,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,more,h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨x,by simp,one⟩
      · obtain ⟨i,own,is⟩ := ih ys f more r mem
        exact ⟨i,by simp [own],is⟩
  obtain ⟨i,own,is⟩ := found _ _ _ all_ r mem
  refine ⟨?_,reads_of mix is⟩
  rw [row_site is]
  have lt := List.mem_range.mp own
  dsimp only at lt
  have step := Nat.mul_le_mul_right (SystemLink.Traces.stride (Relr.Elf.bytes b (p+2))) (show i+1 ≤ _ from lt)
  rw [Nat.add_mul,Nat.one_mul] at step
  have pos : 0 < SystemLink.Traces.stride (Relr.Elf.bytes b (p+2)) := by unfold SystemLink.Traces.stride; split <;> decide
  have := g3.2
  dsimp only
  omega

/-- Each table of a section is a table at some place in it. -/
theorem tables_at {m : Machine} {b : ByteArray} {ts : List SystemLink.Traces.Table} (reads : SystemLink.Traces.tables m b = .ok ts) : ∀ t ∈ ts, ∃ p, SystemLink.Traces.table m b p b.size = some t := by
  have go : ∀ (fuel p : Nat) (ts : List SystemLink.Traces.Table), SystemLink.Traces.tables.go m b fuel p = .ok ts → ∀ t ∈ ts, ∃ p, SystemLink.Traces.table m b p b.size = some t := by
    intro fuel
    induction fuel with
    | zero => intro p ts h t mem; cases h; cases mem
    | succ n ih =>
      intro p ts h t mem
      unfold SystemLink.Traces.tables.go at h
      dsimp only at h
      split at h
      · cases h; cases mem
      · split at h
        · rename_i t' isT
          obtain ⟨rest,more,h⟩ := CoreLink.bind_ok.mp h
          cases h
          rcases List.mem_cons.mp mem with rfl | mem
          · split at isT
            · exact ⟨_,isT⟩
            · cases isT
          · exact ih _ _ more t mem
        · cases h
  exact go _ _ _ reads

theorem pick {α : Type} {c : Prop} [Decidable c] {a b : α} (h : (if c then some a else none) = some b) : a = b := by
  split at h
  · exact Option.some.inj h
  · cases h

theorem picked {α : Type} {c : Prop} [Decidable c] {a b : α} (h : (if c then some a else none) = some b) : c := by
  split at h
  · assumption
  · cases h

/-- A kept row is a row of its table, and its function stays. -/
theorem keep_from {m : Machine} {file index : Nat} {f : SystemLink.ObjectFile} {live : Nat → Bool} {t : SystemLink.Traces.Table} {ks : List SystemLink.Traces.Kept}
    (keeps : SystemLink.Traces.keep m file index f live t = .ok ks) : ∀ k ∈ ks, k.row ∈ t.rows ∧ k.file = file ∧ k.section_ = index ∧
      ∃ n, f.symbols[k.symbol]!.location = .inside n ∧ live n = true := by
  rw [keep_is] at keeps
  obtain ⟨rows,each,is⟩ := CoreLink.bind_ok.mp keeps
  cases is
  have go : ∀ (rs : List SystemLink.Traces.Row) (os : List (Option SystemLink.Traces.Kept)), rs.mapM (one m file index t.version f live) = .ok os →
      ∀ k, some k ∈ os → k.row ∈ rs ∧ k.file = file ∧ k.section_ = index ∧ ∃ n, f.symbols[k.symbol]!.location = .inside n ∧ live n = true := by
    intro rs
    induction rs with
    | nil => intro os h k mem; cases h; cases mem
    | cons r rs ih =>
      intro os h k mem
      rw [List.mapM_cons] at h
      obtain ⟨o,first,h⟩ := CoreLink.bind_ok.mp h
      obtain ⟨rest,more,h⟩ := CoreLink.bind_ok.mp h
      cases h
      rcases List.mem_cons.mp mem with is | mem
      · subst is
        unfold one at first
        split at first
        · split at first
          · cases first
          · obtain ⟨_,_,first⟩ := CoreLink.bind_ok.mp first
            have stays := picked (Except.ok.inj first)
            cases pick (Except.ok.inj first)
            refine ⟨by simp,rfl,rfl,?_⟩
            dsimp only
            split at stays
            · rename_i n at_; exact ⟨n,at_,stays⟩
            · cases stays
        · cases first
      · obtain ⟨a,b,c⟩ := ih rest more k mem
        exact ⟨by simp [a],b,c⟩
  intro k mem
  obtain ⟨o,own_,is⟩ := List.mem_filterMap.mp mem
  exact go _ _ each k (by rw [← is]; exact own_)

theorem list_loop (b : ByteArray) : ∀ (n i : Nat) (r : List UInt8), b.size-i = n → ByteArray.toList.loop b i r = r.reverse++b.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    unfold ByteArray.toList.loop
    rw [ite_eq_right (by omega),List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact (show b.size ≤ i by omega))]; simp
  | succ n ih =>
    intro i r h
    have lt : i < b.data.toList.length := by simp only [Array.length_toList]; exact (show i < b.size by omega)
    unfold ByteArray.toList.loop
    rw [ite_eq_left (by omega),ih (i+1) _ (by omega),List.drop_eq_getElem_cons lt]
    have : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      rw [getElem!_pos b.data i (by simpa using lt)]; simp
    simp [this]

/-- The bytes of steps, as the claim takes them. -/
theorem extracted (l : List Std.U8) (a n : Nat) : ((LinkBytes.bytes l).extract a (a+n)).toList.map UInt8.toNat = (Stub.field l a n).map (·.val) := by
  have whole : ∀ b : ByteArray, b.toList = b.data.toList := fun b => by
    unfold ByteArray.toList; rw [list_loop b _ 0 [] rfl]; simp
  rw [whole]
  simp [LinkBytes.bytes,Stub.field]
  rfl

open SystemLink.Meaning (Case)

/-- Bald took the tables of section `s` of the case: `own` is its number in Bald, and `input` is what it has of them. Bald and the claim look at the same bytes,
relocations and symbols, and Bald keeps the sections that the file has. No section has more than 512 GiB. -/
def Took (c : Case) (files : Slice bald_input_types.ObjectFile) (own : bald_input_types.InputSectionId) (s : Nat × Nat) (input : Input) : Prop :=
  ∃ (version front : Nat) (stride : Std.Usize) (object : bald_input_types.ObjectFile) (placements : Slice bald_layout_placement.Placement) (relocation : Std.U32) (relas : Relas)
    (data : Slice Std.U8) (all : List Rela), Shape version stride front ∧ dataOf files own = ok (.Ok data) ∧ data.val.length ≤ 2^39 ∧
    LinkBytes.bytes data.val = c.link.source.files[s.1]!.sections[s.2]!.data ∧
    Same .x86 version object placements relocation c.link.source.files[s.1]! s.2 (c.kept s.1) all ∧ Left relas all ∧
    tables stride object own placements ⟨data,false⟩ relocation relas = ok (.Ok input)

/-- A row that Bald keeps, and what it says. -/
structure RowOf (c : Case) (files : Slice bald_input_types.ObjectFile) (version front : Nat) (own : bald_input_types.InputSectionId) (s : Nat × Nat) (f : Fde) (k : SystemLink.Traces.Kept) : Prop where
  own_ : f.section = own
  file_ : k.file = s.1
  stays : ∃ n, c.link.source.files[s.1]!.symbols[k.symbol]!.location = .inside n ∧ c.kept s.1 n = true
  fits : Fits front f k.row
  symbol : k.symbol = f.sym.val
  addend : k.addend = f.addend.val
  there : ∃ data block, dataOf files f.section = ok (.Ok data) ∧ data.val.length ≤ 2^39 ∧ LinkBytes.bytes data.val = c.link.source.files[k.file]!.sections[k.section_]!.data ∧
    k.row.site < data.val.length ∧ k.row.first = block+front ∧ k.row.first+k.row.length ≤ data.val.length ∧
    Reads .x86 (LinkBytes.bytes data.val) version k.row.site block k.row.size k.row.count k.row.form k.row.length

theorem took_ok {c : Case} {files : Slice bald_input_types.ObjectFile} {own : bald_input_types.InputSectionId} {s : Nat × Nat} {input : Input} (big64 : 2^40+2^39 ≤ Std.Usize.max)
    (took : Took c files own s input) : ∃ version front ts kss, (version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5) ∧ c.Sorted s ts kss ∧ input.big_endian = false ∧
      input.version = (if version = 3 then .V3 else .V2) ∧ input.frame_pointer = ts.all (·.pointers) ∧ (∀ t ∈ ts, t.version = version ∧ t.abi = input.abi.val.map (·.val)) ∧
      List.Forall₂ (RowOf c files version front own s) input.fdes.val kss.flatten := by
  obtain ⟨version,front,stride,object,placements,relocation,relas,data,all,shape,isData,small,bytes,same,left,ran⟩ := took
  have size : (file ⟨data,false⟩).size = data.val.length := by rw [file_size]
  obtain ⟨ts,kss,h1,_,h3,whole⟩ := tables_ok shape same (r := ⟨data,false⟩) rfl (by rw [size]; omega) left ran
  have fileIs : file ⟨data,false⟩ = c.link.source.files[s.1]!.sections[s.2]!.data := bytes
  have shape' : version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5 := by
    rcases shape with ⟨e1,_,e3⟩ | ⟨e1,_,e3⟩ <;> subst e1 e3 <;> simp
  refine ⟨version,front,ts,kss,shape',⟨by rw [← fileIs]; exact h1,h3⟩,whole.big,whole.version,by rw [whole.pointers]; simp,whole.each,?_⟩
  -- Where the rows come from.
  have source : ∀ k ∈ kss.flatten, ∃ t ∈ ts, k.row ∈ t.rows ∧ k.file = s.1 ∧ k.section_ = s.2 ∧ ∃ n, c.link.source.files[s.1]!.symbols[k.symbol]!.location = .inside n ∧ c.kept s.1 n = true := by
    have go : ∀ (ts : List SystemLink.Traces.Table) (kss : List (List SystemLink.Traces.Kept)),
        ts.mapM (SystemLink.Traces.keep .x86 s.1 s.2 c.link.source.files[s.1]! (c.kept s.1)) = .ok kss → ∀ k ∈ kss.flatten, ∃ t ∈ ts, k.row ∈ t.rows ∧ k.file = s.1 ∧ k.section_ = s.2 ∧ ∃ n, c.link.source.files[s.1]!.symbols[k.symbol]!.location = .inside n ∧ c.kept s.1 n = true := by
      intro ts
      induction ts with
      | nil => intro kss h k mem; cases h; cases mem
      | cons t ts ih =>
        intro kss h k mem
        rw [List.mapM_cons] at h
        obtain ⟨ks,one,h⟩ := CoreLink.bind_ok.mp h
        obtain ⟨rest,more,h⟩ := CoreLink.bind_ok.mp h
        cases h
        rw [List.flatten_cons] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact ⟨t,by simp,keep_from one k mem⟩
        · obtain ⟨t',a,b⟩ := ih rest more k mem
          exact ⟨t',by simp [a],b⟩
    exact go ts kss h3
  have each : ∀ (fs : List Fde) (ks : List SystemLink.Traces.Kept), List.Forall₂ (Holds front s.1 s.2 own) fs ks → (∀ k ∈ ks, k ∈ kss.flatten) →
      List.Forall₂ (RowOf c files version front own s) fs ks := by
    intro fs ks h
    induction h with
    | nil => intro _; exact .nil
    | @cons f k fs ks one _ ih =>
      intro mem
      refine .cons ?_ (ih fun x own => mem x (by simp [own]))
      obtain ⟨t,isT,isRow,_,_,lives⟩ := source k (mem k (by simp))
      obtain ⟨p,at_⟩ := tables_at h1 t isT
      obtain ⟨_,b2,_,rows⟩ := table_reads at_
      have ver := (whole.each t isT).1
      obtain ⟨c1,block,c2,c3,c4⟩ := rows k.row isRow
      rw [ver] at c2 c4
      rw [size] at b2
      refine ⟨one.own,one.file,lives,one.fits,one.symbol,one.addend,data,block,by rw [one.own]; exact isData,small,by rw [one.file,one.index]; exact bytes,by omega,?_,by omega,c4⟩
      rw [c2]; rcases shape' with ⟨e1,e2⟩ | ⟨e1,e2⟩ <;> subst e1 e2 <;> rfl
  exact each _ _ whole.rows fun _ h => h

def unraw (u : UInt8) : Std.U8 := ⟨u.toBitVec⟩

/-- What a kept row says about its function. -/
def ofKept (c : Case) (k : SystemLink.Traces.Kept) : TraceLoop.Tells :=
  ⟨k.row.size,k.row.count,k.row.form,k.row.length,
    ((c.link.source.files[k.file]!.sections[k.section_]!.data.extract k.row.first (k.row.first+k.row.length)).toList.map unraw)⟩

/-- What Bald says about code of its own. -/
def ofOwn (version : Nat) (f : Synthetic) : TraceLoop.Tells := ⟨f.size.val,f.fres.val.length/3,TraceOwn.own version f,f.fres.val.length,f.fres.val⟩

/-- What the row with this number says. -/
def tellsOf (c : Case) (version : Nat) (ks : List SystemLink.Traces.Kept) (made : List Synthetic) (i : Nat) : TraceLoop.Tells :=
  match ks[i]?,made[i-ks.length]? with
  | some k,_ => ofKept c k
  | _,some f => ofOwn version f
  | _,_ => ⟨0,0,[],0,[]⟩

theorem taken (l : List Std.U8) (a n : Nat) : ((LinkBytes.bytes l).extract a (a+n)).toList.map unraw = Stub.field l a n := by
  have whole : ∀ b : ByteArray, b.toList = b.data.toList := fun b => by
    unfold ByteArray.toList; rw [list_loop b _ 0 [] rfl]; simp
  have id_ : unraw ∘ LinkBytes.raw = id := by funext x; cases x; rfl
  rw [whole]
  simp [LinkBytes.bytes,Stub.field,← List.map_drop,← List.map_take,id_]

theorem unraw_val (u : UInt8) : (unraw u).val = u.toNat := rfl

/-- What a reader learns from a row. -/
def traceOf (start : Nat) (d : TraceLoop.Tells) : SystemLink.Meaning.Case.Trace := (start,d.size,d.form,d.count,d.steps.map (·.val))

theorem nth_pair {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.length = ys.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y
  | _,_,.nil => ⟨rfl,by simp⟩
  | _,_,.cons one rest => by
    obtain ⟨len,each⟩ := nth_pair rest
    refine ⟨by simp [len],fun i x h => ?_⟩
    cases i with
    | zero => cases h; exact ⟨_,rfl,one⟩
    | succ i => exact each i x h

/-- The rows of the plan, given those of its inputs. -/
theorem rows_ok {m : Machine} {c : Case} {files : Slice bald_input_types.ObjectFile} {version front : Nat} (x86 : m = .x86) {fdes : List Fde} {ks : List SystemLink.Traces.Kept} {made : List Synthetic}
    (big64 : 2^40+2^39 ≤ Std.Usize.max) (pairs : List.Forall₂ (fun f k => ∃ own s, RowOf c files version front own s f k) fdes ks) (own : ∀ f ∈ made, TraceOwn.Proper version f) :
    TraceLoop.Rows m version front files false fdes made (tellsOf c version ks made) := by
  subst x86
  obtain ⟨len,each⟩ := nth_pair pairs
  refine ⟨fun i f h => ?_,fun i f h => ⟨own f (List.mem_of_getElem? h),?_⟩⟩
  · obtain ⟨k,isK,_,_,row⟩ := each i f h
    obtain ⟨data,block,isData,small,bytes,site,first,fit,reads⟩ := row.there
    have here : tellsOf c version ks made i = ofKept c k := by unfold tellsOf; rw [isK]
    have fits := row.fits
    have e1 := fits.site; have e2 := fits.first; have e3 := fits.length
    have blockIs : block = f.fres.val := by omega
    rw [here]
    refine ⟨by omega,by omega,by omega,e3.symm,fun d isD => ?_⟩
    have := ok_inj (isD.symm.trans isData)
    cases core.result.Result.Ok.inj this
    refine ⟨?_,?_⟩
    · rw [← e1,← blockIs]; exact reads
    · unfold ofKept; dsimp only
      rw [← bytes,taken,e2]
  · unfold tellsOf
    rw [List.getElem?_eq_none (by omega),show fdes.length+i-ks.length = i by omega,h]; rfl

#print axioms took_ok
#print axioms rows_ok
end TraceStage
