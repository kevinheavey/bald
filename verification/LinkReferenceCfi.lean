import LinkReferenceAttributes
import LinkReferenceLocal

/-! For each accepted FDE, identify its section symbol and recover the
initial PC from the four bytes in the mapped executable. This treats the
CFI program as payload. It makes no assumptions about its interpretation. -/
namespace LinkReference.Frame
open LinkObjects LinkObjects.Cfi LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects Relr.Mapping
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {r : Request} {j : Job} {part : Part} {b out : ByteArray} {l : Layout}
    {f : FileInfo} {s : Section} {idx p : Nat} {ms : List ByteArray}

/-- Contiguous records from the end of the CIE through the last byte
of the input. Each consumes exactly one PC relocation, in file order. -/
inductive Chain (b : ByteArray) (f : FileInfo) (s : Section) : Nat → List Nat → Prop
  | done : Chain b f s s.size []
  | step {off pos ps} : Cfi.record b f s off pos →
      Chain b f s (stop b s off) ps → Chain b f s off (pos :: ps)

theorem chain {off ps} : records b f s off ps ↔ Chain b f s off ps := by
  induction ps generalizing off with
  | nil =>
    simp only [records,beq_iff_eq]
    constructor
    · rintro rfl
      exact .done
    · rintro h
      cases h
      rfl
  | cons pos ps ih =>
    rw [records,Bool.and_eq_true,ih]
    constructor
    · exact fun ⟨first,rest⟩ => .step first rest
    · rintro h
      cases h with | step first rest => exact ⟨first,rest⟩

theorem Chain.member {off ps} (h : Chain b f s off ps) (mem : p ∈ ps) :
    ∃ n, off ≤ n ∧ Cfi.record b f s n p := by
  induction h with
  | done => contradiction
  | @step n pos ps first _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨n,Nat.le_refl _,first⟩
    obtain ⟨i,bound,item⟩ := ih tail
    unfold stop at bound
    exact ⟨i,by omega,item⟩

def Entry (b : ByteArray) (f : FileInfo) (s : Section) (n p : Nat)
    (sym : Objects.Symbol) (text : Section) (len : Nat) :=
  let field := s.start+n+8
  24 ≤ n ∧ n+17 ≤ stop b s n ∧ stop b s n ≤ s.size ∧
  number b (s.start+n+4) 4 = n+4 ∧ number b field 4 = 0 ∧ number b (field+4) 4 = len ∧
  number b p 8 = n+8 ∧ number b (p+8) 4 = 2 ∧ number b (p+12) 4 ≠ 0 ∧
  f.symbols[number b (p+12) 4]? = some sym ∧ sym.info = 3 ∧ sym.value = 0 ∧ sym.size = 0 ∧
  f.sections[sym.sect]? = some text ∧ text.kind = 1 ∧ text.flags &&& 7 = 6 ∧
  0 < len ∧ len < 2^31 ∧ number b (p+16) 8 < 2^63 ∧ number b (p+16) 8 + len ≤ text.size

theorem entry (h : Chain b f s 24 (rowOffsets f s)) (mem : p ∈ rowOffsets f s) :
    ∃ n sym text len, Entry b f s n p sym text len := by
  obtain ⟨n,min,item⟩ := h.member mem
  simp only [Cfi.record,codeRange,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,Option.any_eq_true] at item
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨size,limit⟩,_⟩,pointer⟩,pc⟩,_⟩,position⟩,kind⟩,sym,row,text,atText,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨index,info⟩,value⟩,empty⟩,code⟩,flags⟩,pos⟩,hi⟩,small⟩,range⟩⟩ := item
  exact ⟨n,sym,text,number b (s.start+n+12) 4,min,size,limit,pointer,pc,rfl,position,
    kind,index,row,info,value,empty,atText,code,flags,pos,hi,small,range⟩

def pc (out : ByteArray) (base : Base) (off : Nat) : Int :=
  (Form.signed.extend (number out (base.file+off) 4) + ↑(base.address+off)) % modulus

private theorem offset_eq {n : Nat} (h : n < 2^63) : signed64 n = n := by
  unfold signed64 modulus
  omega

private theorem pc_eq {base size off len : Nat} (limit : base + size < 2^47)
    (within : off + len ≤ size) :
    (↑base + (off : Int)) % modulus = ↑base + (off : Int) := by
  exact Int.emod_eq_of_lt (by omega) (by unfold modulus; omega)

private theorem shape {inputs} (src : Origin inputs part idx b f s) (frame : part.block.unwind) :
    (s.kind == 1 || s.kind == x86Unwind) ∧
    ∀ pos ∈ rowOffsets f s, ∃ n sym text len, Entry b f s n pos sym text len := by
  rcases (attributes src).frame frame with valid | last
  · simp only [Cfi.valid,Bool.and_eq_true] at valid
    exact ⟨valid.1.1.1.1,fun _ slot => entry (chain.mp valid.2) slot⟩
  simp only [Cfi.terminator,Bool.and_eq_true,List.isEmpty_iff] at last
  obtain ⟨⟨⟨⟨⟨⟨⟨_,kind⟩,_⟩,_⟩,_⟩,_⟩,empty⟩,_⟩ := last
  simp [kind,rowOffsets,empty,offsetsOf]

/-- The FDE pointer is relative to the PC field.
The exact section and function offset come from the input RELA slot. -/
theorem points_to (ok : prepare r = .ok j) (file : Implements j l out)
    (archive : r.members = .ok ms) (src : Origin (r.regular ++ ms) part idx b f s)
    (frame : part.block.unwind) (mem : part ∈ j.parts) (slot : p ∈ rowOffsets f s) :
    ∃ n sym text len q, Entry b f s n p sym text len ∧
      q ∈ j.parts ∧ Origin (r.regular ++ ms) q idx b f text ∧
      q.block.id = sym.sect + LinkIndex.stride * idx ∧ number b (p+16) 8 + len ≤ q.size ∧
      let base := atId l part.block.id
      mapRange (segments out) out.size (base.address+(n+8)) 4 = some (base.file+(n+8)) ∧
      pc out base (n+8) = (atId l q.block.id).address + (number b (p+16) 8 : Int) := by
  obtain ⟨kind,fields⟩ := shape src frame
  obtain ⟨n,sym,text,len,item⟩ := fields p slot
  have unpack := item
  obtain ⟨_,_,_,_,_,_,pos,code,nonzero,row,info,value,empty,atText,exec,_,_,_,small,span⟩ := unpack
  have init : part.zeroFill = false := by
    have ty := src.2.2.2.2.2.2.1
    cases h : part.zeroFill <;> simp [h] at ty ⊢
    simp [ty,x86Unwind] at kind
  have live : part.block ∈ kept j.source (oracle j.source.input) := by
    obtain ⟨_,_,plan,_⟩ := prepared ok
    rw [← plan]
    exact List.mem_map_of_mem mem
  obtain ⟨_,_,rs,rows,active,_⟩ := initialized file (supported ok) live src init
  have applies : p ∈ activeRows b s (rowOffsets f s) :=
    List.mem_filter.mpr ⟨slot,by simp [skipRow,code]⟩
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp applies
  obtain ⟨a,loc,raw⟩ := rows.2.2 i p atRow
  have site := active a (List.mem_iff_getElem?.mpr ⟨i,loc⟩)
  rcases raw with zero | ⟨_,actual⟩
  · exact False.elim (nonzero zero.1)
  obtain ⟨other,found,owner,off,read,named,add,weak⟩ := actual
  rw [row] at found
  cases found
  have binding : sym.binding = 0 := by simp [Objects.Symbol.binding,info]
  rw [ite_eq_left binding] at named
  simp [LinkLegacy.destination,code,pos] at off
  rw [code] at read
  have rel : a.kind = .pc32 := by simpa [kindOf,pure,Except.pure] using read.symm
  let key := localKey idx (number b (p+12) 4)
  obtain ⟨d,win⟩ : ∃ d, lookup j.source.input key = some d := by
    cases hit : lookup j.source.input key with
    | some d => exact ⟨d,rfl⟩
    | none =>
      rw [lookup_oracle] at hit
      have impossible := (live_binding file.2 site named).2 hit
      simp [weak,weakZero,binding] at impossible
  obtain ⟨rfl,_,_,_,_⟩ := local_winner ok archive src.1 src.2.1 row win
  have positive : 0 < sym.sect := by
    have foundText : text ∈ f.sections.toList := List.mem_iff_getElem?.mpr
      ⟨sym.sect,by rwa [Array.getElem?_toList]⟩
    have yes := (input_extent src.2.1 foundText (by omega)).1
    rwa [((tables src.2.1).2.2.1 _ _ atText).2.1] at yes
  obtain ⟨_,q,m,input,id,_⟩ := section_target ok file archive src.1 src.2.1 atText positive
    (by omega) (retains_target ok site named win)
  have size := input.2.2.2.2.1
  refine ⟨n,sym,text,len,q,item,m,input,id,by omega,?_⟩
  have reach := (loaded file (supported ok) site).1
  have bits := LinkLayout.loaded_ok file.2.valid (file.2.field site)
  let base := atId l part.block.id
  constructor
  · simp only [place,owner,off,Field.width,rel] at reach
    exact reach
  have high := file.1.extent m
  have plus : a.addend = (number b (p+16) 8 : Int) := add.trans (offset_eq small)
  rw [lookup_oracle] at win
  change oracle j.source.input (localKey idx (number b (p+12) 4)) = _ at win
  simp only [LinkLayout.loaded,place,owner,off,Field.width,Field.base,rel,named,Option.bind_some,
    Kind.form,Form.decode_signed,
    win,Option.map_some,Option.getD_some,targetFor,Kind.isSize,Bool.false_eq_true,ite_false,
    target,fromSymbol,value,Nat.add_zero,plus,← id] at bits
  change pc out base (n+8) =
    (↑(atId l q.block.id).address + (number b (p+16) 8 : Int)) % modulus at bits
  exact bits.trans (pc_eq high (by rw [size]; exact span : number b (p+16) 8 + len ≤ q.size))

/-- Keeping a function also keeps its selected frame contribution. The
direction is independent of the addend or the order of the inputs. -/
theorem kept_with_code {src : Source} {resolve : Resolve} {b text : Block}
    {a : Site} {d : Defn} (chosen : b ∈ selected src) (frame : b.unwind)
    (slot : a ∈ b.sites) (owner : a.owner = b.id) (win : a.key.bind resolve = some d)
    (live : text ∈ kept src resolve) (key : text.id = d.sectionId) : b ∈ kept src resolve := by
  have edge : (text.id,b.id) ∈ referenceEdges src resolve := by
    refine List.mem_flatMap.mpr ⟨b,chosen,List.mem_filterMap.mpr ⟨a,slot,?_⟩⟩
    simp [win,Block.edge,frame,owner,key]
  simp only [kept,List.mem_filter,reachable,Bool.or_eq_true,List.contains_iff_mem,live_exact] at live ⊢
  exact ⟨chosen,live.2.imp_right (fun path => .step path (List.mem_append_left _ edge))⟩

/-- The CIE, FDE headers, lengths, padding and instruction bytes are
copied verbatim. Only a four-byte initial PC can differ in memory. -/
theorem preserved (ok : prepare r = .ok j) (file : Implements j l out)
    {inputs} (src : Origin inputs part idx b f s) (frame : part.block.unwind)
    (mem : part ∈ j.parts) {i : Nat} (bound : i < s.size)
    (plain : ∀ pos ∈ rowOffsets f s, i < number b pos 8 ∨ number b pos 8 + 4 ≤ i) :
    loadedByte (segments out) (bytes out) ((atId l part.block.id).address+i) =
      some (bytes b (s.start+i)) := by
  obtain ⟨kind,fields⟩ := shape src frame
  have init : part.zeroFill = false := by
    have ty := src.2.2.2.2.2.2.1
    cases h : part.zeroFill <;> simp [h] at ty ⊢
    simp [ty,x86Unwind] at kind
  obtain ⟨_,_,plan,_,_⟩ := prepared ok
  have live := List.mem_map_of_mem (f := Part.block) mem
  rw [plan] at live
  obtain ⟨_,_,rs,rows,_,data⟩ := initialized file (supported ok) live src init
  obtain ⟨v,read,byte⟩ := data i (by rwa [src.2.2.2.2.1])
  have miss : rs.find? (fun a => coversByte a i) = none := by
    apply List.find?_eq_none.mpr
    intro a m
    obtain ⟨pos,real,raw⟩ := rows.record m
    have included := (rows.1 pos).mpr real
    obtain ⟨n,sym,text,len,_,_,_,_,_,_,_,code,nonzero,_⟩ := fields pos included
    rcases raw with zero | ⟨_,actual⟩
    · exact False.elim (nonzero zero.1)
    obtain ⟨_,_,_,off,rel,_⟩ := actual
    rw [code] at rel
    have pc32 : a.kind = .pc32 := by simpa [kindOf,pure,Except.pure] using rel.symm
    simp [LinkLegacy.destination,code] at off
    have outside := plain pos included
    simp only [coversByte,off,pc32,Kind.form,Form.width,decide_eq_true_eq]
    omega
  rw [miss] at byte
  change v = _ at byte
  exact byte ▸ read

/-- With no FDE pointers, the sole record is a four-byte end
marker and all four mapped bytes are zero. -/
theorem end_marker (ok : prepare r = .ok j) (file : Implements j l out)
    {inputs} (src : Origin inputs part idx b f s) (frame : part.block.unwind)
    (mem : part ∈ j.parts) (empty : rowOffsets f s = []) :
    s.size = 4 ∧ tablesFor f s = [] ∧ ∀ i < 4,
      loadedByte (segments out) (bytes out) ((atId l part.block.id).address+i) = some 0 := by
  rcases (attributes src).frame frame with valid | last
  · simp [Cfi.valid,empty] at valid
  simp only [Cfi.terminator,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at last
  obtain ⟨⟨⟨⟨_,size⟩,_⟩,tables⟩,raw⟩ := last
  refine ⟨size,tables,?_⟩
  intro i bound
  rw [preserved ok file src frame mem (by omega) (by simp [empty])]
  simp only [Relr.Store.read,show List.range 4 = [0,1,2,3] by decide,List.map_cons,List.map_nil,
    List.cons.injEq,Nat.add_zero] at raw
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [raw]

end LinkReference.Frame
