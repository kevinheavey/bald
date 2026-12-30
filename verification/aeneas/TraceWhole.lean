import TraceStage
import TracePlan

/-! The condition `stack traces` of the claim holds for the table that Bald joins. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceStore TraceWrite TraceLoop TraceKeep TraceStarts TraceJoin TraceStage TracePlan
open SystemLink (Machine)
open SystemLink.Meaning (Case)
namespace TraceWhole
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def tsOf (c : Case) (s : Nat × Nat) : List SystemLink.Traces.Table := match SystemLink.Traces.tables .x86 c.link.source.files[s.1]!.sections[s.2]!.data with
  | .ok ts => ts
  | _ => []

def kssOf (c : Case) (s : Nat × Nat) : List (List SystemLink.Traces.Kept) :=
  match (tsOf c s).mapM (SystemLink.Traces.keep .x86 s.1 s.2 c.link.source.files[s.1]! (c.kept s.1)) with
  | .ok kss => kss
  | _ => []

theorem sorted_is {c : Case} {s : Nat × Nat} {ts kss} (h : c.Sorted s ts kss) : ts = tsOf c s ∧ kss = kssOf c s := by
  have a : tsOf c s = ts := by unfold tsOf; rw [h.tables]
  have b : kssOf c s = kss := by unfold kssOf; rw [a,h.rows]
  exact ⟨a.symm,b.symm⟩

/-- An input of the table: its number in Bald, its place in the case, and what Bald has of it. -/
abbrev Sec := bald_input_types.InputSectionId × (Nat × Nat) × Input

/-- The rows of these inputs that a linker keeps. -/
def keptOf (c : Case) (secs : List Sec) : List SystemLink.Traces.Kept := secs.flatMap fun x => (kssOf c x.2.1).flatten

/-- A row of one of these inputs. -/
def From (c : Case) (files : Slice bald_input_types.ObjectFile) (version front : Nat) (secs : List Sec) (f : Fde) (k : SystemLink.Traces.Kept) : Prop :=
  ∃ x ∈ secs, RowOf c files version front x.1 x.2.1 f k

theorem Forall₂.imp' {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → List.Forall₂ S xs ys
  | _,_,.nil => .nil
  | _,_,.cons one rest => .cons (h _ _ one) (Forall₂.imp' h rest)

theorem all_ok {c : Case} {files : Slice bald_input_types.ObjectFile} {version front : Nat} (big64 : 2^40+2^39 ≤ Std.Usize.max) (shape : version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5)
    {ver : Version} (isVer : ver = if version = 3 then .V3 else .V2) :
    ∀ (secs : List Sec), (∀ x ∈ secs, Took c files x.1 x.2.1 x.2.2 ∧ x.2.2.version = ver) →
      List.Forall₂ (From c files version front secs) (secs.flatMap (·.2.2.fdes.val)) (keptOf c secs) ∧
      ∀ x ∈ secs, c.Sorted x.2.1 (tsOf c x.2.1) (kssOf c x.2.1) ∧ x.2.2.big_endian = false ∧ x.2.2.frame_pointer = (tsOf c x.2.1).all (·.pointers) ∧
        ∀ t ∈ tsOf c x.2.1, t.version = version ∧ t.abi = x.2.2.abi.val.map (·.val) := by
  intro secs
  induction secs with
  | nil => intro _; exact ⟨.nil,by simp⟩
  | cons x secs ih =>
    intro each
    obtain ⟨took,same⟩ := each x (by simp)
    obtain ⟨rest1,rest2⟩ := ih fun y mem => each y (by simp [mem])
    obtain ⟨v,fr,ts,kss,shape',sorted,big,isV,fp,agree,rows⟩ := took_ok big64 took
    have ev : v = version := by
      rw [same,isVer] at isV
      rcases shape with ⟨a,_⟩ | ⟨a,_⟩ <;> rcases shape' with ⟨b,_⟩ | ⟨b,_⟩ <;> subst a b <;> first | rfl | (exfalso; simp at isV)
    have ef : fr = front := by
      rcases shape with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases shape' with ⟨a',b'⟩ | ⟨a',b'⟩ <;> omega
    subst ev ef
    obtain ⟨e1,e2⟩ := sorted_is sorted
    subst e1 e2
    refine ⟨?_,fun y mem => ?_⟩
    · rw [List.flatMap_cons]
      unfold keptOf
      rw [List.flatMap_cons]
      refine TraceSection.joined (Forall₂.imp' (fun f k h => ⟨x,by simp,h⟩) rows) (Forall₂.imp' (fun f k h => ?_) rest1)
      obtain ⟨y,mem,h⟩ := h
      exact ⟨y,by simp [mem],h⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨sorted,big,fp,agree⟩
      · exact rest2 y mem

/-- How far a function starts from zero, as the claim says it. -/
def startOf (c : Case) (k : SystemLink.Traces.Kept) : Int :=
  let base : Nat := match c.link.source.files[k.file]!.symbols[k.symbol]!.location with
    | .inside m => (c.home (k.file,m) c.link.source.files[k.file]!.symbols[k.symbol]!.value).getD 0
    | _ => 0
  (base : Int)+k.addend

theorem tells_is (c : Case) (k : SystemLink.Traces.Kept) : c.tells k = traceOf (startOf c k).toNat (ofKept c k) := by
  have steps : ∀ l : List UInt8, (l.map unraw).map (·.val) = l.map UInt8.toNat := fun l => by rw [List.map_map]; rfl
  unfold traceOf ofKept
  dsimp only
  rw [steps]
  unfold SystemLink.Meaning.Case.tells startOf SystemLink.Meaning.Case.trace
  dsimp only
  cases c.link.source.files[k.file]!.symbols[k.symbol]!.location <;> rfl

/-- What Bald says about a function of its own. -/
def ownTrace (version : Nat) (outsecs : Slice bald_layout_merge_types.OutputSection) (f : Synthetic) : SystemLink.Meaning.Case.Trace :=
  traceOf (((outsecs.val[f.section.val]?).map (·.addr.val)).getD 0+f.offset.val) (ofOwn version f)

/-- What Bald's table should say, in the order in which Bald found the functions. -/
def should (c : Case) (version : Nat) (secs : List Sec) (outsecs : Slice bald_layout_merge_types.OutputSection) (made : List Synthetic) : List SystemLink.Meaning.Case.Trace :=
  (keptOf c secs).map c.tells++made.map (ownTrace version outsecs)

/-- The values of symbols in Bald are the addresses of the claim. -/
def Valued (c : Case) (secs : List Sec) (values : Slice (Slice bald_input_types.SymbolValue)) (flags : Slice (Slice Std.U8)) : Prop :=
  ∀ x ∈ secs, ∀ (sym n a : Nat), c.link.source.files[x.2.1.1]!.symbols[sym]!.location = .inside n → c.kept x.2.1.1 n = true →
    valueOf values flags x.1.file.val sym = some a → c.home (x.2.1.1,n) c.link.source.files[x.2.1.1]!.symbols[sym]!.value = some a

/-- Bald's functions with their starts are those that it should tell of. -/
theorem starts_are {c : Case} {files : Slice bald_input_types.ObjectFile} {version front : Nat} {secs : List Sec} {plan : Plan} {outsecs : Slice bald_layout_merge_types.OutputSection}
    {values : Slice (Slice bald_input_types.SymbolValue)} {flags : Slice (Slice Std.U8)} {out : alloc.vec.Vec (Std.U64 × Std.Usize)}
    (pairs : List.Forall₂ (From c files version front secs) plan.fdes.val (keptOf c secs)) (valued : Valued c secs values flags)
    (inside : ∀ k ∈ keptOf c secs, 0 ≤ startOf c k ∧ startOf c k < 2^63)
    (small : plan.fdes.val.length+plan.synthetic.val.length ≤ Std.Usize.max)
    (room : ∀ f ∈ plan.synthetic.val, ∀ o : bald_layout_merge_types.OutputSection, outsecs.val[f.section.val]? = some o → o.addr.val+f.offset.val < 2^63)
    (ran : starts plan outsecs values flags = ok (.Ok out)) :
    out.val.map (fun s => traceOf s.1.val (tellsOf c version (keptOf c secs) plan.synthetic.val s.2.val)) = should c version secs outsecs plan.synthetic.val ∧
      ∀ s ∈ out.val, s.1.val < 2^63 := by
  obtain ⟨len,own,made⟩ := starts_ok small (fun f mem o h => Nat.lt_trans (room f mem o h) (by decide)) ran
  obtain ⟨len2,each⟩ := nth_pair pairs
  have one : ∀ (j : Nat) (s : Std.U64 × Std.Usize), out.val[j]? = some s → (should c version secs outsecs plan.synthetic.val)[j]? = some (traceOf s.1.val (tellsOf c version (keptOf c secs) plan.synthetic.val s.2.val)) ∧ s.1.val < 2^63 := by
    intro j s h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    unfold should
    by_cases low : j < plan.fdes.val.length
    · obtain ⟨st,i,a,h1,h2,h3,h4⟩ := own j _ (List.getElem?_eq_getElem low)
      rw [h] at h1; cases h1
      obtain ⟨k,isK,x,mem,row⟩ := each j _ (List.getElem?_eq_getElem low)
      obtain ⟨n,at_,lives⟩ := row.stays
      rw [← row.symbol,row.own_] at h3
      have home := valued x mem k.symbol n a at_ lives h3
      have start : startOf c k = (a : Int)+k.addend := by
        unfold startOf; rw [row.file_,at_]; dsimp only; rw [home]; rfl
      have fits := inside k (List.mem_of_getElem? isK)
      have isS : st.val = (startOf c k).toNat := by
        rw [h4,← row.addend,← start,Int.emod_eq_of_lt fits.1 (Int.lt_trans fits.2 (by decide))]
      rw [List.getElem?_append_left (by simp; omega),List.getElem?_map,isK]
      refine ⟨?_,by dsimp only; omega⟩
      dsimp only [Option.map]
      rw [tells_is,isS,h2]
      unfold tellsOf; rw [isK]
    · obtain ⟨f,isF⟩ : ∃ f, plan.synthetic.val[j-plan.fdes.val.length]? = some f := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨st,i,o,h1,h2,h3,h4⟩ := made _ f isF
      rw [show plan.fdes.val.length+(j-plan.fdes.val.length) = j by omega] at h1 h2
      rw [h] at h1; cases h1
      have := room f (List.mem_of_getElem? isF) o h3
      rw [List.getElem?_append_right (by simp; omega),List.length_map,← len2,List.getElem?_map,isF]
      refine ⟨?_,by dsimp only; omega⟩
      dsimp only [Option.map]
      unfold ownTrace
      rw [h3,h4,h2]
      unfold tellsOf
      rw [List.getElem?_eq_none (by omega),← len2,isF]; rfl
  refine ⟨List.ext_getElem? fun j => ?_,fun s mem => ?_⟩
  · rw [List.getElem?_map]
    cases h : out.val[j]? with
    | some s => rw [(one j s h).1]; rfl
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      rw [List.getElem?_eq_none (by unfold should; simp; omega)]; rfl
  · obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp mem
    exact (one j s h).2


/-- Two rows are about functions apart from each other, or say the same. -/
def Apart (a b : SystemLink.Meaning.Case.Trace) : Prop := a = b ∨ a.1+a.2.1 ≤ b.1 ∨ b.1+b.2.1 ≤ a.1

theorem Apart.symm {a b : SystemLink.Meaning.Case.Trace} (h : Apart a b) : Apart b a := by
  rcases h with h | h | h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- What holds for a row and any later one also holds for a row and the next one. -/
theorem in_order {α : Type} {S T : α → α → Prop} : ∀ {l : List α}, l.Pairwise S → (∀ a ∈ l, ∀ b ∈ l, S a b → T a b) → ∀ x ∈ l.zip (l.drop 1), T x.1 x.2
  | [],_,_ => by simp
  | [_],_,_ => by simp
  | a::b::l,sorted,each => by
    intro x mem
    have s := List.pairwise_cons.mp sorted
    simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact each a (by simp) b (by simp) (s.1 b (by simp))
    · exact in_order s.2 (fun a h b g => each a (by simp [h]) b (by simp [g])) x (by simpa using mem)

/-- All rows together have the bytes that Bald counts. -/
theorem before_all {version front : Nat} {files : Slice bald_input_types.ObjectFile} {fdes : List Fde} {made : List Synthetic} {tells : Nat → TraceLoop.Tells}
    (rows : TraceLoop.Rows .x86 version front files false fdes made tells) {out order : List (Std.U64 × Std.Usize)} (perm : order.Perm out) (len : out.length = fdes.length+made.length)
    (nums : ∀ (j : Nat) (s : Std.U64 × Std.Usize), out[j]? = some s → s.2.val = j) :
    before front tells order order.length = bytesOf fdes+(made.map fun f => f.fres.val.length).sum+made.length*front := by
  have all_ : out.map (fun s => (tells s.2.val).length+front) = fdes.map (·.fre_len.val)++made.map fun f => f.fres.val.length+front := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_map]
    cases h : out[j]? with
    | none => 
      have := List.getElem?_eq_none_iff.mp h
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
    | some s =>
      have lt := (List.getElem?_eq_some_iff.mp h).1
      dsimp only [Option.map]
      rw [nums j s h]
      by_cases low : j < fdes.length
      · have := (rows.input j _ (List.getElem?_eq_getElem low)).2.2.2.1
        rw [List.getElem?_append_left (by simpa using low),List.getElem?_map,List.getElem?_eq_getElem low]
        dsimp only [Option.map]; rw [this]
      · have := (rows.own (j-fdes.length) _ (List.getElem?_eq_getElem (by omega))).2
        rw [show fdes.length+(j-fdes.length) = j by omega] at this
        rw [List.getElem?_append_right (by simp; omega),List.length_map,List.getElem?_map,List.getElem?_eq_getElem (by omega),this]; rfl
  have more : ∀ l : List Synthetic, (l.map fun f => f.fres.val.length+front).sum = (l.map fun f => f.fres.val.length).sum+l.length*front := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul]; omega
  unfold before
  rw [List.take_length,(perm.map _).sum_nat,all_,List.sum_append,more]
  unfold bytesOf; omega

/-- Bald's inputs with what it has of each, if it joins them. -/
theorem inputs_are {P : bald_input_types.InputSectionId × (Nat × Nat) → Input → Prop} : ∀ {places : List (bald_input_types.InputSectionId × (Nat × Nat))} {ins : List Input}
    {rs : List (core.result.Result Input String)}, rs = ins.map .Ok → List.Forall₂ (fun x r => ∀ i, r = .Ok i → P x i) places rs →
    ∃ secs : List Sec, secs.map (·.2.2) = ins ∧ secs.map (fun x => (x.1,x.2.1)) = places ∧ ∀ x ∈ secs, P (x.1,x.2.1) x.2.2
  | [],[],_,_,_ => ⟨[],rfl,rfl,by simp⟩
  | [],_::_,_,is,h => by subst is; cases h
  | _::_,[],_,is,h => by subst is; cases h
  | p::places,i::ins,_,is,h => by
    subst is
    rw [List.map_cons] at h
    cases h with
    | cons one rest =>
      obtain ⟨secs,h1,h2,h3⟩ := inputs_are rfl rest
      refine ⟨(p.1,p.2,i)::secs,by simp [h1],by simp [h2],fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact one i rfl
      · exact h3 x mem


theorem bytes_sum {ins : List Input} {rs : List (core.result.Result Input String)} (is : rs = ins.map .Ok) :
    bytesOf (ins.flatMap (·.fdes.val)) = (rs.map fun r => match r with | .Ok i => bytesOf i.fdes.val | .Err _ => 0).sum := by
  subst is
  induction ins with
  | nil => rfl
  | cons i ins ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons]
    rw [← ih]; unfold bytesOf; simp

/-- The rows of the inputs that a linker keeps. -/
def rowsOf (c : Case) (places : List (bald_input_types.InputSectionId × (Nat × Nat))) : List SystemLink.Traces.Kept := places.flatMap fun x => (kssOf c x.2).flatten

/-- What the stage needs to know. The other stages, or the assemblers, provide it. -/
structure Known (c : Case) (files : Slice bald_input_types.ObjectFile) (places : List (bald_input_types.InputSectionId × (Nat × Nat))) (version front : Nat) (stride : Std.Usize)
    (inputs : Slice bald_input_types.InputSectionId) (parsed : alloc.vec.Vec (core.result.Result Input String)) (joined plan : Plan)
    (outsecs : Slice bald_layout_merge_types.OutputSection) (values : Slice (Slice bald_input_types.SymbolValue)) (flags : Slice (Slice Std.U8))
    (out : alloc.vec.Vec (Std.U64 × Std.Usize)) (order : Slice (Std.U64 × Std.Usize)) (base : Std.U64) (t t' : Slice Std.U8) (x : Reader) (p top : Nat) : Prop where
  /-- Bald has read the tables of these sections, which are all that count. -/
  took : List.Forall₂ (fun x r => ∀ i, r = .Ok i → Took c files x.1 x.2 i) places parsed.val
  all_ : ∀ s, s ∈ places.map (·.2) ↔ s ∈ SystemLink.Live.places c.link.source ∧ c.takesPart s = true
  joins : join files inputs parsed = ok (.Ok joined)
  shape : TraceTable.Shape version stride front
  is_version : joined.version = if version = 3 then .V3 else .V2
  /-- Bald's functions add rows for its own code. -/
  made : ∃ n ≤ 2^32, Made joined plan n
  /-- Each function gets its address. -/
  valued : ∀ x ∈ places, ∀ (sym n a : Nat), c.link.source.files[x.2.1]!.symbols[sym]!.location = .inside n → c.kept x.2.1 n = true →
    valueOf values flags x.1.file.val sym = some a → c.home (x.2.1,n) c.link.source.files[x.2.1]!.symbols[sym]!.value = some a
  room : ∀ f ∈ plan.synthetic.val, ∀ o : bald_layout_merge_types.OutputSection, outsecs.val[f.section.val]? = some o → o.addr.val+f.offset.val < 2^63
  starts : bald_sframe.starts plan outsecs values flags = ok (.Ok out)
  /-- The rows are sorted, of those at one address the shorter ones first, and written to the section, which has the size that Bald counts. -/
  perm : order.val.Perm out.val
  sorted : order.val.Pairwise fun a b => a.1.val < b.1.val ∨ a.1.val = b.1.val ∧
    (tellsOf c version (rowsOf c places) plan.synthetic.val a.2.val).size ≤ (tellsOf c version (rowsOf c places) plan.synthetic.val b.2.val).size
  size : ∃ n, Plan.size plan = ok n ∧ t.val.length = n.val
  wrote : write_sorted stride t plan base files order = ok (.Ok (),t')
  /-- Numbers are in range. -/
  wide : 2^40+2^39 ≤ Std.Usize.max
  few : (parsed.val.map fun r => match r with | .Ok i => bytesOf i.fdes.val | .Err _ => 0).sum < 2^62
  many : joined.fdes.val.length ≤ 2^33
  small : t.val.length < 2^32
  high : base.val+t.val.length < 2^63
  /-- The file has the section, and the header that leads to it. -/
  bytes : c.bytes = file x
  image : TraceWrite.Alike x ⟨t',false⟩ p 0 t.val.length
  within : p+t.val.length ≤ top
  most : top ≤ (file x).size
  leads : c.traces = (SystemLink.Traces.table .x86 c.bytes p top).map fun w => (base.val,p,w)

/-- What the inputs say about their functions, and Bald about its own. -/
def rows (c : Case) (places : List (bald_input_types.InputSectionId × (Nat × Nat))) (version : Nat) (outsecs : Slice bald_layout_merge_types.OutputSection) (made : List Synthetic) :
    List SystemLink.Meaning.Case.Trace := (rowsOf c places).map c.tells++made.map (ownTrace version outsecs)

/-- Where the section with the function of a row starts. -/
def base (c : Case) (k : SystemLink.Traces.Kept) : Nat := (c.home (c.lies k).1 0).getD 0

/-- What assemblers and the layout guarantee about functions. The rows of one object can contradict each other. -/
structure Functions (c : Case) (places : List (bald_input_types.InputSectionId × (Nat × Nat))) (version : Nat) (outsecs : Slice bald_layout_merge_types.OutputSection) (made : List Synthetic) : Prop where
  inside : ∀ k ∈ rowsOf c places, 0 ≤ startOf c k ∧ startOf c k < 2^63
  /-- A function starts in its section. Only an empty one can start at the end. -/
  starts : ∀ k ∈ rowsOf c places, base c k ≤ (c.tells k).1 ∧ (c.tells k).1 ≤ (c.lies k).2 ∧ ((c.tells k).1 = (c.lies k).2 → (c.tells k).2.1 = 0)
  /-- Sections have places of their own, unless Bald folds functions that are the same. -/
  apart : ∀ k ∈ rowsOf c places, ∀ l ∈ rowsOf c places, (c.lies k).1 ≠ (c.lies l).1 → (c.lies k).2 ≤ base c l ∨ (c.lies l).2 ≤ base c k ∨ c.tells k = c.tells l
  /-- Bald's own rows have a size, and are about code apart from all that. -/
  sized : ∀ f ∈ made, 0 < (ownTrace version outsecs f).2.1
  own : ∀ f ∈ made, ∀ g ∈ made, Apart (ownTrace version outsecs f) (ownTrace version outsecs g)
  beside : ∀ f ∈ made, ∀ k ∈ rowsOf c places, (ownTrace version outsecs f).1+(ownTrace version outsecs f).2.1 ≤ base c k ∨ (c.lies k).2 ≤ (ownTrace version outsecs f).1
  clear : ∀ f ∈ made, ∀ x ∈ c.present, (c.data x.1).code = true → (c.data x.1).size ≠ 0 →
    (ownTrace version outsecs f).1+(ownTrace version outsecs f).2.1 ≤ x.2 ∨ x.2+(c.data x.1).size ≤ (ownTrace version outsecs f).1

/-- In the order of their addresses, no row reaches into the next one, unless its own object contradicts it. -/
theorem reaches {c : Case} {places : List (bald_input_types.InputSectionId × (Nat × Nat))} {version : Nat} {outsecs : Slice bald_layout_merge_types.OutputSection} {made : List Synthetic}
    (functions : Functions c places version outsecs made) {told : List SystemLink.Meaning.Case.Told} (all_ : ∀ k ∈ rowsOf c places, c.told k ∈ told)
    {a b : SystemLink.Meaning.Case.Trace} (hasA : a ∈ rows c places version outsecs made) (hasB : b ∈ rows c places version outsecs made)
    (order : a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 ≤ b.2.1) :
    a.1 ≤ b.1 ∧ (a.1+a.2.1 ≤ b.1 ∨ a = b ∨ SystemLink.Meaning.Case.astray told a = true) := by
  refine ⟨by omega,?_⟩
  have behind : ∀ k ∈ rowsOf c places, (c.lies k).2 < (c.tells k).1+(c.tells k).2.1 → SystemLink.Meaning.Case.astray told (c.tells k) = true := by
    intro k mem far
    unfold SystemLink.Meaning.Case.astray
    exact List.any_eq_true.mpr ⟨_,all_ k mem,by simp [SystemLink.Meaning.Case.told,far]⟩
  rcases List.mem_append.mp hasA with hasA | hasA <;> rcases List.mem_append.mp hasB with hasB | hasB <;>
    obtain ⟨k,isK,rfl⟩ := List.mem_map.mp hasA <;> obtain ⟨l,isL,rfl⟩ := List.mem_map.mp hasB
  · by_cases same : c.tells k = c.tells l
    · exact .inr (.inl same)
    by_cases short : (c.tells k).1+(c.tells k).2.1 ≤ (c.tells l).1
    · exact .inl short
    by_cases far : (c.lies k).2 < (c.tells k).1+(c.tells k).2.1
    · exact .inr (.inr (behind k isK far))
    by_cases one : (c.lies k).1 = (c.lies l).1
    · refine .inr (.inr ?_)
      unfold SystemLink.Meaning.Case.astray
      refine List.any_eq_true.mpr ⟨_,all_ k isK,?_⟩
      simp only [Bool.and_eq_true,Bool.or_eq_true]
      refine ⟨by simp [SystemLink.Meaning.Case.told],.inr (List.any_eq_true.mpr ⟨_,all_ l isL,?_⟩)⟩
      simp only [SystemLink.Meaning.Case.told,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
      have h1 : (c.tells k).1 ≤ (c.tells l).1 := by omega
      have h2 : (c.tells l).1 < (c.tells k).1+(c.tells k).2.1 := by omega
      exact ⟨⟨⟨one.symm,fun h => same h.symm⟩,decide_eq_true h1⟩,decide_eq_true h2⟩
    · have sk := functions.starts k isK
      have sl := functions.starts l isL
      rcases functions.apart k isK l isL one with h | h | h
      · omega
      · have := sl.2.2 (by omega); omega
      · exact absurd h same
  · by_cases far : (c.lies k).2 < (c.tells k).1+(c.tells k).2.1
    · exact .inr (.inr (behind k isK far))
    have sk := functions.starts k isK
    have := functions.sized l isL
    rcases functions.beside l isL k isK with h | h <;> omega
  · have sl := functions.starts l isL
    have := functions.sized k isK
    rcases functions.beside k isK l isL with h | h
    · omega
    · have := sl.2.2 (by omega); omega
  · have := functions.sized k isK
    have := functions.sized l isL
    rcases functions.own k isK l isL with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · omega

variable {c : Case} {files : Slice bald_input_types.ObjectFile} {places : List (bald_input_types.InputSectionId × (Nat × Nat))} {version front : Nat} {stride : Std.Usize}
    {inputs : Slice bald_input_types.InputSectionId} {parsed : alloc.vec.Vec (core.result.Result Input String)} {joined plan : Plan}
    {outsecs : Slice bald_layout_merge_types.OutputSection} {values : Slice (Slice bald_input_types.SymbolValue)} {flags : Slice (Slice Std.U8)}
    {out : alloc.vec.Vec (Std.U64 × Std.Usize)} {order : Slice (Std.U64 × Std.Usize)} {base : Std.U64} {t t' : Slice Std.U8} {x : Reader} {p top : Nat}

theorem traceable (known : Known c files places version front stride inputs parsed joined plan outsecs values flags out order base t t' x p top)
    (functions : Functions c places version outsecs plan.synthetic.val) : c.traceable = true := by
  obtain ⟨ins,some_,isIns,joins⟩ := join_ok (Nat.lt_trans known.few (by decide)) known.joins
  obtain ⟨calls,fewCalls,made_⟩ := known.made
  have fewBytes : joined.fre_bytes.val < 2^62 := by
    rw [joins.bytes,joins.rows]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (bytes_sum isIns)) known.few
  have more := made_more fewBytes made_ fewCalls
  obtain ⟨new,newRows,newBytes,newFew,newShort,newProper⟩ := more.rows
  rw [joins.own,List.nil_append] at newRows
  subst newRows
  have proper := newProper version
  obtain ⟨secs,h1,h2,h3⟩ := inputs_are (P := fun x i => Took c files x.1 x.2 i) isIns known.took
  have rowsIs : keptOf c secs = rowsOf c places := by
    unfold keptOf rowsOf; rw [← h2,List.flatMap_map]
  have shouldIs : should c version secs outsecs plan.synthetic.val = rows c places version outsecs plan.synthetic.val := by unfold should rows; rw [rowsIs]
  have shape' : version = 2 ∧ front = 0 ∨ version = 3 ∧ front = 5 := by
    rcases known.shape with ⟨a,_,b⟩ | ⟨a,_,b⟩ <;> simp [a,b]
  obtain ⟨pairs,each⟩ := all_ok known.wide shape' known.is_version secs fun x mem =>
    ⟨h3 x mem,(joins.each _ (by rw [← h1]; exact List.mem_map_of_mem mem)).1⟩
  have fdesIs : plan.fdes.val = secs.flatMap (·.2.2.fdes.val) := by rw [more.fdes,joins.rows,← h1,List.flatMap_map]
  rw [← fdesIs] at pairs
  have pos : 16 ≤ stride.val := by rcases known.shape with ⟨_,e,_⟩ | ⟨_,e,_⟩ <;> subst e <;> decide
  have little : plan.big_endian = false := by
    obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil _ some_
    have same := (joins.each i mem).2.2
    rw [← h1] at mem
    obtain ⟨z,own_,is⟩ := List.mem_map.mp mem
    rw [more.order,← same,← is]; exact (each z own_).2.1
  have size : t.val.length = 28+(plan.fdes.val.length+plan.synthetic.val.length)*stride.val+plan.fre_bytes.val+plan.synthetic.val.length*front := by
    obtain ⟨n,ran,is⟩ := known.size
    have many := known.many
    rw [is]
    exact size_ok known.shape (by rw [more.version]; exact known.is_version) known.wide (by rw [more.fdes]; omega) (by omega) (by omega) ran
  have small := known.small
  have count : plan.fdes.val.length+plan.synthetic.val.length ≤ (plan.fdes.val.length+plan.synthetic.val.length)*stride.val := Nat.le_mul_of_pos_right _ (by omega)
  have wide := known.wide
  have valued : Valued c secs values flags := fun x mem => known.valued (x.1,x.2.1) (by rw [← h2]; exact List.mem_map_of_mem (f := fun x : Sec => (x.1,x.2.1)) mem)
  obtain ⟨told,far⟩ := starts_are pairs valued (by rw [rowsIs]; exact functions.inside) (by omega) known.room known.starts
  obtain ⟨len,own,made⟩ := starts_ok (by omega) (fun f mem o h => Nat.lt_trans (known.room f mem o h) (by decide)) known.starts
  have nums : ∀ (j : Nat) (s : Std.U64 × Std.Usize), out.val[j]? = some s → s.2.val = j := by
    intro j s h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    by_cases low : j < plan.fdes.val.length
    · obtain ⟨_,_,_,h1,h2,_⟩ := own j _ (List.getElem?_eq_getElem low)
      rw [h] at h1; cases h1; exact h2
    · obtain ⟨_,_,_,h1,h2,_⟩ := made (j-plan.fdes.val.length) _ (List.getElem?_eq_getElem (by omega))
      rw [show plan.fdes.val.length+(j-plan.fdes.val.length) = j by omega] at h1 h2
      rw [h] at h1; cases h1; exact h2
  have rows_ := rows_ok (m := .x86) rfl wide (Forall₂.imp' (fun f k h => by obtain ⟨x,_,row⟩ := h; exact ⟨x.1,x.2.1,row⟩) pairs) proper
  have total := before_all rows_ known.perm len nums
  have lenO : order.val.length = plan.fdes.val.length+plan.synthetic.val.length := by rw [known.perm.length_eq]; exact len
  have bytesIs : plan.fre_bytes.val = bytesOf plan.fdes.val+(plan.synthetic.val.map fun f => f.fres.val.length).sum := by
    rw [newBytes,joins.bytes,more.fdes]; rfl
  have total' : before front (tellsOf c version (keptOf c secs) plan.synthetic.val) order.val order.val.length = plan.fre_bytes.val+plan.synthetic.val.length*front := by
    rw [total,bytesIs]
  obtain ⟨w,isW,v1,v2,v3,v4,v5,v6,v7,v8⟩ := TraceJoined.written_ok (m := .x86) known.shape (by rw [little]; rfl) (by rw [little]; exact rows_) (starts := order) lenO (by omega) known.high
    (by rw [total',lenO]; omega) (fun b h => by rw [total']; exact bytes_are known.shape (by rw [more.version]; exact known.is_version) wide (by omega) (by omega) h)
    (by rw [total']; omega) (by rw [lenO]; omega) (fun s mem => far s (known.perm.mem_iff.mp mem)) known.wrote (by rw [little]; exact known.image) known.within known.most
  -- The rows of the joined table are those that Bald should write, in the order of their starts.
  have said : c.said base.val p w = order.val.map (fun s => traceOf s.1.val (tellsOf c version (keptOf c secs) plan.synthetic.val s.2.val)) := by
    refine List.ext_getElem? fun j => ?_
    unfold SystemLink.Meaning.Case.said
    rw [List.getElem?_map,List.getElem?_map]
    cases h : order.val[j]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some s =>
      have lt := (List.getElem?_eq_some_iff.mp h).1
      have isR := List.getElem?_eq_getElem (l := w.rows) (i := j) (by omega)
      have tell := v8 j s _ h isR
      rw [isR]
      dsimp only [Option.map]
      have e : w.fields = decide (version = 3) := by rw [v5]; rfl
      have from_ : (if w.fields = true then base.val+(w.rows[j].site-p) else base.val) = if version = 3 then base.val+(w.rows[j].site-p) else base.val := by rw [e]; simp
      unfold SystemLink.Meaning.Case.trace traceOf
      rw [from_,tell.start,tell.size,tell.form,tell.count,← tell.steps,known.bytes]
      unfold file; rw [extracted]; rfl
  have perm : (c.said base.val p w).Perm (rows c places version outsecs plan.synthetic.val) := by
    rw [said,← shouldIs,← told]; exact known.perm.map _
  have found : c.traces = some (base.val,p,w) := by rw [known.leads,known.bytes,isW]; rfl
  obtain ⟨⟨tables,told_⟩,asked,tables_,wanted_⟩ := SystemLink.Meaning.Case.traced_ok (c := c) (ts := tsOf c) (kss := kssOf c) fun s mem part => by
    obtain ⟨y,own_,is⟩ := List.mem_map.mp ((known.all_ s).mpr ⟨mem,part⟩)
    rw [← h2] at own_
    obtain ⟨z,inside_,is'⟩ := List.mem_map.mp own_
    subst is'; subst is
    exact (each z inside_).1
  have place : ∀ s, s ∈ SystemLink.Live.places c.link.source → c.takesPart s = true → ∃ z ∈ secs, z.2.1 = s := by
    intro s mem part
    obtain ⟨y,own_,is⟩ := List.mem_map.mp ((known.all_ s).mpr ⟨mem,part⟩)
    rw [← h2] at own_
    obtain ⟨z,inside_,is'⟩ := List.mem_map.mp own_
    subst is'; exact ⟨z,inside_,is⟩
  have iff_ : ∀ r, r ∈ told_ ↔ r ∈ (rowsOf c places).map c.told := by
    intro r
    refine (wanted_ r).trans ⟨?_,?_⟩
    · rintro ⟨s,mem,part,k,isK,rfl⟩
      obtain ⟨y,own_,is⟩ := List.mem_map.mp ((known.all_ s).mpr ⟨mem,part⟩)
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨y,own_,by rw [is]; exact isK⟩)
    · intro h
      obtain ⟨k,isK,rfl⟩ := List.mem_map.mp h
      obtain ⟨y,own_,isK⟩ := List.mem_flatMap.mp isK
      obtain ⟨mem,part⟩ := (known.all_ y.2).mp (List.mem_map_of_mem own_)
      exact ⟨y.2,mem,part,k,isK,rfl⟩
  have alone : ∀ r, r ∈ told_.map (·.1) ↔ r ∈ (rowsOf c places).map c.tells := by
    intro r
    constructor
    · intro h
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp h
      obtain ⟨k,isK,rfl⟩ := List.mem_map.mp ((iff_ w).mp mem)
      exact List.mem_map_of_mem isK
    · intro h
      obtain ⟨k,isK,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨_,(iff_ _).mpr (List.mem_map_of_mem isK),rfl⟩
  refine SystemLink.Meaning.Case.traceable_of asked found v4 (fun s mem => ?_) ?_ (fun r mem => ?_) (fun r mem new y own_ code size_ => ?_)
  · obtain ⟨q,mem,part,isT⟩ := (tables_ s).mp mem
    obtain ⟨z,own_,is⟩ := place q mem part
    subst is
    obtain ⟨_,_,fp,agree⟩ := each z own_
    obtain ⟨a,b⟩ := agree s isT
    have known_ := joins.each z.2.2 (by rw [← h1]; exact List.mem_map_of_mem own_)
    refine ⟨by rw [v1]; exact a,by rw [v2,b,more.abi,known_.2.1],?_⟩
    cases h : w.pointers with
    | false => exact .inr rfl
    | true =>
      left
      rw [v3,Bool.and_eq_true,more.pointer,joins.pointers,List.all_eq_true] at h
      have := h.2 z.2.2 (by rw [← h1]; exact List.mem_map_of_mem own_)
      rw [fp,List.all_eq_true] at this
      exact this s isT
  · refine in_order (S := fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 ≤ b.2.1)
      (T := fun a b => a.1 ≤ b.1 ∧ (a.1+a.2.1 ≤ b.1 ∨ a = b ∨ SystemLink.Meaning.Case.astray told_ a = true)) ?_
      fun a hasA b hasB order => reaches functions (fun k isK => (iff_ _).mpr (List.mem_map_of_mem isK)) (perm.mem_iff.mp hasA) (perm.mem_iff.mp hasB) order
    rw [said,List.pairwise_map,rowsIs]; exact known.sorted
  · refine perm.mem_iff.mpr (List.mem_append_left _ ((alone r).mp mem))
  · rcases List.mem_append.mp (perm.mem_iff.mp mem) with h | h
    · exact absurd ((alone r).mpr h) new
    · obtain ⟨f,isF,rfl⟩ := List.mem_map.mp h
      exact functions.clear f isF y own_ code size_

/-- The stage `traces` delivers its condition of the claim. -/
theorem delivers (known : Known c files places version front stride inputs parsed joined plan outsecs values flags out order base t t' x p top)
    (functions : Functions c places version outsecs plan.synthetic.val) : LinkReference.Equivalence.Delivers LinkReference.Equivalence.Stage.traces c :=
  SystemLink.Meaning.Case.delivers_traces (traceable known functions)

#print axioms starts_are
#print axioms traceable
#print axioms delivers
end TraceWhole
