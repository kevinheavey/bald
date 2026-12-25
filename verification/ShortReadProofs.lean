import ShortImageProofs
import ShortDynamicProofs

/-! The detailed description and the short one read the tables for the loader in the same way. `SystemLink.View` is the reader of the detailed one,
and `ShortLoader` that of the short one. This is about files with a dynamic section. -/
namespace Short
open SystemLink (View)
open CoreLink (bind_ok)
open Relr
open Relr.Elf (Format)

/-! ## The dynamic section -/

theorem tagsIn_while (b : ByteArray) : ∀ (n p : Nat), tagsIn b n p = ((List.range n).map fun i => (num b (p+16*i) 8,num b (p+16*i+8) 8)).takeWhile (·.1 != 0)
  | 0, _ => rfl
  | n+1, p => by
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,tagsIn,List.takeWhile_cons]
    by_cases zero : num b p 8 = 0
    · simp [zero]
    · have next := tagsIn_while b n (p+16)
      simp only [zero,ite_false,next,Nat.mul_zero,Nat.add_zero,bne_iff_ne,ne_eq,not_false_eq_true,ite_true]
      congr 3
      funext i
      simp only [Function.comp,Nat.succ_eq_add_one]
      rw [show p+16*(i+1) = p+16+16*i by omega]

private def section_ (m : SystemLink.Machine) (b : ByteArray) (s : Mapping.Segment) : SystemLink.Result Elf.Tags := do
  let w := m.word
  let all := (List.range (s.filesz/(2*w))).map fun i => (m.read b (s.offset+2*w*i) w,m.read b (s.offset+2*w*i+w) w)
  let ts := all.takeWhile (·.1 != 0)
  SystemLink.require (ts.length < all.length) "unterminated dynamic section"
  let single := (ts.filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)
  SystemLink.require (single.eraseDups.length == single.length) "repeated dynamic tag"
  return ts

private theorem section_tags {b : ByteArray} {s : Mapping.Segment} {ts : Elf.Tags} (ok : section_ .x86 b s = .ok ts) :
    ts = tagsIn b (s.filesz/16) s.offset ∧ ((ts.filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)).eraseDups.length =
      ((ts.filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)).length := by
  unfold section_ at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,one,ok⟩ := bind_ok.mp ok
  cases ok
  refine ⟨?_,by simpa using checked one⟩
  rw [tagsIn_while]
  simp only [machine_read]
  rfl

private def rows_ (m : SystemLink.Machine) (b : ByteArray) (t : Option Elf.Table) : List SystemLink.Entry :=
  match t with
  | none => []
  | some t => (List.range (t.size/m.relocation)).filterMap fun i =>
    let p := t.offset+m.relocation*i
    let site := m.format.address b p
    let (row,code) := m.format.info (m.format.address b (p+m.word))
    if code == 0 then none else some ⟨site,code,row,m.format.address b (p+2*m.word)⟩

private def needs_ (b : ByteArray) (ss : List Mapping.Segment) (strings first count : Nat) : Except String (List (Nat × List Nat × List Nat) × List Nat) := do
  let at_ := fun (p : Nat) => match Mapping.mapRange ss b.size p 16 with
    | some n => (.ok n : Except String Nat)
    | none => .error "unmapped version requirements"
  let mut out := []
  let mut weak := []
  let mut p := first
  for i in [:count] do
    let n ← at_ p
    SystemLink.require (SystemLink.Machine.read .x86 b n 2 == 1 && (i+1 == count || SystemLink.Machine.read .x86 b (n+12) 4 != 0)) "invalid version requirements"
    let library := View.text b (strings+SystemLink.Machine.read .x86 b (n+4) 4)
    let mut q := p+SystemLink.Machine.read .x86 b (n+8) 4
    for _ in [:SystemLink.Machine.read .x86 b (n+2) 2] do
      let m ← at_ q
      let name := View.text b (strings+SystemLink.Machine.read .x86 b (m+8) 4)
      SystemLink.require (SystemLink.Machine.read .x86 b m 4 == Dynamic.HashIndex.sysvHash name) "invalid version hash"
      out := (SystemLink.Machine.read .x86 b (m+6) 2,library,name) :: out
      if SystemLink.Machine.read .x86 b (m+4) 2 / 2 % 2 == 1 then weak := SystemLink.Machine.read .x86 b (m+6) 2 :: weak
      q := q+SystemLink.Machine.read .x86 b (m+12) 4
    p := p+SystemLink.Machine.read .x86 b (n+12) 4
  return (out,weak)

private def defs_ (b : ByteArray) (ss : List Mapping.Segment) (strings first count : Nat) : Except String (List (Nat × List Nat)) := do
  let mut out := []
  let mut p := first
  for i in [:count] do
    let some n := Mapping.mapRange ss b.size p 28 | throw "unmapped version definitions"
    let name := View.text b (strings+SystemLink.Machine.read .x86 b (n+SystemLink.Machine.read .x86 b (n+12) 4) 4)
    SystemLink.require (SystemLink.Machine.read .x86 b n 2 == 1 && SystemLink.Machine.read .x86 b (n+4) 2 == i+1 && (SystemLink.Machine.read .x86 b (n+2) 2 % 2 == 1) == (i == 0) &&
      SystemLink.Machine.read .x86 b (n+8) 4 == Dynamic.HashIndex.sysvHash name) "invalid version definition"
    if i != 0 then out := (i+1,name) :: out
    p := p+SystemLink.Machine.read .x86 b (n+16) 4
  return out

/-- The table of DT_JMPREL. -/
private inductive Jumps (b : ByteArray) (ss : List Mapping.Segment) (ts : Elf.Tags) : Option Elf.Table → Prop
  | none : ts.lookup 23 = none → ts.lookup 2 = none → ts.lookup 20 = none → Jumps b ss ts none
  | empty {kind} : (ts.lookup 23).isSome = true → ts.lookup 2 = some 0 → ts.lookup 20 = some kind → Jumps b ss ts none
  | some {p n off} : ts.lookup 23 = some p → ts.lookup 2 = some n → ts.lookup 20 = some 7 → Mapping.mapRange ss b.size p n = some off → Jumps b ss ts (some ⟨p,off,n⟩)

/-- One of the two tables of versions. -/
private inductive Versions (b : ByteArray) (ss : List Mapping.Segment) (ts : Elf.Tags) (tag : Nat) (read : Nat → Nat → Nat → Except String α) (empty : α) : α → Prop
  | none : ts.lookup tag = none → ts.lookup (tag+1) = none → Versions b ss ts tag read empty empty
  | some {p n s strings l} : ts.lookup tag = some p → ts.lookup (tag+1) = some n → ts.lookup 5 = some s → Mapping.mapRange ss b.size s 1 = some strings →
    read strings p n = .ok l → Versions b ss ts tag read empty l

private theorem mapped_rows {g : Nat → Option Nat} {h : Nat → Nat → SystemLink.Entry} {why : String} : ∀ {sites : List Nat} {acc out : List SystemLink.Entry},
    (forIn sites acc fun p s => match g p with
      | some off => pure (ForInStep.yield (h p off :: s))
      | _ => do throw why; pure (ForInStep.yield s) : Except String (List SystemLink.Entry)) = .ok out →
    (∀ p ∈ sites, (g p).isSome = true) ∧ out = (sites.map fun p => h p ((g p).getD 0)).reverse ++ acc
  | [], acc, out, ok => by cases ok; simp
  | p :: sites, acc, out, ok => by
    rw [List.forIn_cons] at ok
    cases at_ : g p with
    | none => simp only [at_] at ok; cases ok
    | some off =>
      simp only [at_] at ok
      obtain ⟨all,made⟩ := mapped_rows ok
      refine ⟨fun q mem => ?_,by simp [made,at_]⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · simp [at_]
      · exact all q mem

/-- The parts of the reader's result, each with the step that makes it. -/
private structure Steps (b : ByteArray) (w : View) (dyn : Mapping.Segment) : Prop where
  one : w.segments.filter (·.kind == 2) = [dyn]
  mapped : Mapping.mapRange w.segments b.size dyn.vaddr dyn.filesz = some dyn.offset
  tags : section_ .x86 b dyn = .ok w.tags
  entries : ∃ packed sites firsts main jumps, Elf.table b w.segments w.tags 36 35 37 8 = .ok packed ∧ readIncremental (Elf.payload b packed) = some sites ∧
    (∀ p ∈ sites, (Mapping.mapRange w.segments b.size p 8).isSome = true) ∧
    firsts = (sites.map fun p => (⟨p,8,0,num b ((Mapping.mapRange w.segments b.size p 8).getD 0) 8⟩ : SystemLink.Entry)).reverse ∧
    Elf.table b w.segments w.tags 7 8 9 24 = .ok main ∧ Jumps b w.segments w.tags jumps ∧ w.entries = firsts ++ rows_ .x86 b main ++ rows_ .x86 b jumps
  versions : Versions b w.segments w.tags 0x6ffffffe (needs_ b w.segments) ([],[]) (w.versions,w.optional)
  own : Versions b w.segments w.tags 0x6ffffffc (defs_ b w.segments) [] w.own

set_option hygiene false in
/-- Both tables of versions, and the end of the reader. -/
local macro "versions_tail" j:term : tactic => `(tactic| (
  split at parsed
  · rename_i _ v1 v2
    obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed; cases x
    split at parsed
    · rename_i _ o1 o2
      obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed; cases x
      obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
      cases parsed
      exact finish $j rfl ⟨_,rfl⟩ rfl rfl (.none v1 v2) (.none o1 o2)
    · rename_i o1 o2 o3
      split at parsed
      · rename_i o4
        obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed
        obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
        cases parsed
        exact finish $j rfl ⟨_,rfl⟩ rfl rfl (.none v1 v2) (.some o1 o2 o3 o4 x)
      · cases parsed
    · cases parsed
  · rename_i v1 v2 v3
    split at parsed
    · rename_i v4
      obtain ⟨_,y,parsed⟩ := bind_ok.mp parsed
      split at parsed
      · rename_i _ o1 o2
        obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed; cases x
        obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
        cases parsed
        exact finish $j rfl ⟨_,rfl⟩ rfl rfl (.some v1 v2 v3 v4 y) (.none o1 o2)
      · rename_i o1 o2 o3
        split at parsed
        · rename_i o4
          obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed
          obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
          cases parsed
          exact finish $j rfl ⟨_,rfl⟩ rfl rfl (.some v1 v2 v3 v4 y) (.some o1 o2 o3 o4 x)
        · cases parsed
      · cases parsed
    · cases parsed
  · cases parsed))

attribute [local irreducible] Format.address Format.number in
private theorem view_steps {b : ByteArray} {v : View} (ok : View.read b .x86 none = .ok v) : Reads b v ∧ ∃ dyn, Steps b v dyn := by
  unfold View.read at ok
  obtain ⟨w,parsed,last_⟩ := bind_ok.mp ok
  clear ok
  split at last_ <;> cases last_
  suffices Reads b w ∧ ∃ dyn, Steps b w dyn from
    ⟨⟨this.1.1,this.1.2,this.1.3,this.1.4,this.1.5,this.1.6,this.1.7,this.1.8⟩,this.2.imp fun _ s => ⟨s.1,s.2,s.3,s.4,s.5,s.6⟩⟩
  obtain ⟨_,head,parsed⟩ := bind_ok.mp parsed
  dsimp only at parsed
  obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
  generalize rows : List.map (fun i => Format.readProgram _ b _) _ = rs at parsed
  generalize segs : List.map _ (List.map _ rs) = ss at parsed
  have read : ∀ {w : View}, (w.machine,w.access,w.segments,w.kind,w.start) =
      (.x86,rs.map (fun h => ((⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩ : Mapping.Segment),h.flags,h.align)),ss,
        SystemLink.Machine.read .x86 b 16 2,SystemLink.Machine.read .x86 b 24 8) →
      (∃ loader, w.interp = (ss.find? (·.kind == 3)).map loader) → Reads b w := by
    intro w same ⟨_,a6⟩
    simp only [Prod.mk.injEq,machine_read] at same
    obtain ⟨a1,a2,a3,a4,a5⟩ := same
    have rows : rs = (List.range (num b 56 2)).map fun i => let p := num b 32 8+56*i
        (⟨num b p 4,num b (p+4) 4,num b (p+8) 8,num b (p+16) 8,num b (p+24) 8,num b (p+32) 8,num b (p+40) 8,num b (p+48) 8⟩ : Format.Program) := by
      rw [← rows]
      simp only [x86_format,Format.programs,Format.program,usual_address,usual_number,Format.readProgram]
      rfl
    have segs : ss = (headers b).map Header.segment := by
      rw [← segs,rows]
      simp only [headers,List.map_map]
      rfl
    have start := checked head
    simp only [machine_read,x86_format,Bool.and_eq_true,beq_iff_eq] at start
    refine ⟨a1,?_,a3.trans segs,a4,a5,by simpa using start.1.1.2,⟨start.1.2,start.2⟩,?_⟩
    · rw [a2,rows]
      simp only [headers,List.map_map]
      rfl
    · intro none_ h mem loader
      rw [a6] at none_
      simp only [Option.map_eq_none_iff,List.find?_eq_none,segs,List.mem_map] at none_
      exact none_ _ ⟨h,mem,rfl⟩ (by simp [Header.segment,loader])
  clear head rows segs
  split at parsed
  · rename_i dyn one _
    obtain ⟨_,at_,parsed⟩ := bind_ok.mp parsed
    obtain ⟨ts,named,parsed⟩ := bind_ok.mp parsed
    obtain ⟨_,made,parsed⟩ := bind_ok.mp parsed
    cases made
    dsimp only at parsed
    obtain ⟨packed,table,parsed⟩ := bind_ok.mp parsed
    split at parsed
    · rename_i sites wire
      obtain ⟨packedEntries,loop,parsed⟩ := bind_ok.mp parsed
      obtain ⟨main,mains,parsed⟩ := bind_ok.mp parsed
      have finish : ∀ {w : View} {jumps}, Jumps b ss ts jumps → (w.machine,w.access,w.segments,w.kind,w.start) =
          (.x86,rs.map (fun h => ((⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩ : Mapping.Segment),h.flags,h.align)),ss,
            SystemLink.Machine.read .x86 b 16 2,SystemLink.Machine.read .x86 b 24 8) →
          (∃ loader, w.interp = (ss.find? (·.kind == 3)).map loader) → w.tags = ts → w.entries = packedEntries ++ rows_ .x86 b main ++ rows_ .x86 b jumps →
          Versions b ss ts 0x6ffffffe (needs_ b ss) ([],[]) (w.versions,w.optional) → Versions b ss ts 0x6ffffffc (defs_ b ss) [] w.own → Reads b w ∧ ∃ dyn, Steps b w dyn := by
        intro w jumps j same loader tags entries versions own
        have segs : w.segments = ss := by simp only [Prod.mk.injEq] at same; exact same.2.2.1
        refine ⟨read same loader,dyn,by rw [segs]; exact one,by rw [segs]; simpa using checked at_,by rw [tags]; exact named,?_,by rw [segs,tags]; exact versions,by rw [segs,tags]; exact own⟩
        rw [segs,tags]
        obtain ⟨all,made⟩ := mapped_rows loop
        exact ⟨packed,sites,packedEntries,main,jumps,table,wire,all,made.trans (by simp only [List.append_nil,machine_read]; rfl),mains,j,entries⟩
      clear table wire loop mains one at_ named
      split at parsed
      · rename_i a1 a2 a3
        obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed; cases x
        versions_tail (Jumps.none a1 a2 a3)
      · rename_i a1 a2 a3
        obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed; cases x
        versions_tail (Jumps.empty (by rw [a1]; rfl) a2 a3)
      · rename_i p n kind _ a1 a2 a3
        obtain ⟨_,seven,parsed⟩ := bind_ok.mp parsed
        have seven : kind = 7 := by simpa [SystemLink.Machine.inPlace,x86_format,Format.relocation] using checked seven
        subst seven
        cases a4 : Mapping.mapRange ss b.size p n with
        | none => rw [a4] at parsed; cases parsed
        | some off =>
          rw [a4] at parsed
          obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
          dsimp only at parsed
          obtain ⟨_,x,parsed⟩ := bind_ok.mp parsed; cases x
          versions_tail (Jumps.some a1 a2 a3 a4)
      · cases parsed
    · cases parsed
  · rename_i no; cases no
  · cases parsed

/-! ## Tags -/

variable {b : ByteArray} {v : View}

theorem linked_reads (ok : View.read b .x86 none = .ok v) : Reads b v := (view_steps ok).1

theorem linked_tags (ok : View.read b .x86 none = .ok v) : v.tags = tags b ∧ ∃ h, (headers b).filter (·.kind == 2) = [h] := by
  obtain ⟨r,dyn,s⟩ := view_steps ok
  have one := s.one
  rw [r.segments,List.filter_map] at one
  obtain ⟨h,only,rfl⟩ := List.map_eq_singleton_iff.mp one
  refine ⟨?_,h,only⟩
  rw [(section_tags s.tags).1]
  unfold tags
  have first : (headers b).find? (·.kind == 2) = some h := by
    rw [← List.head?_filter]
    have : (headers b).filter (·.kind == 2) = [h] := only
    rw [this]; rfl
  rw [first]
  rfl

/-- Only the names of libraries and of filters repeat. -/
theorem linked_single (ok : View.read b .x86 none = .ok v) : (((tags b).filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)).eraseDups.length =
    (((tags b).filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)).length := by
  obtain ⟨r,dyn,s⟩ := view_steps ok
  have := (section_tags s.tags).2
  rwa [(linked_tags ok).1] at this

theorem linked_tag (ok : View.read b .x86 none = .ok v) (t : Nat) : v.tags.lookup t = tag b t := by rw [(linked_tags ok).1]; rfl

/-! ## Words in memory -/

/-- Only one segment has an address. -/
theorem covers_only {moves : Bool} (k : Mappable moves b) {h : Header} (mem : h ∈ loads b) {a : Nat} (here : h.covers a = true) :
    (loads b).find? (·.covers a) = some h := by
  have only : ∀ {hs : List Header}, hs.Pairwise (fun g h => up page (g.address+g.size) ≤ h.address/page*page ∨
      up page (h.address+h.size) ≤ g.address/page*page) → h ∈ hs → hs.find? (·.covers a) = some h := by
    intro hs apart mem
    induction hs with
    | nil => cases mem
    | cons g hs ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [here]
      · have no : g.covers a = false := by
          rw [Bool.eq_false_iff]
          intro yes
          have := first h mem
          rw [covers_iff] at yes here
          omega
        rw [List.find?_cons,no]
        exact ih rest mem
  exact only k.apart mem

/-- A range that the reader finds in the file is in memory there. -/
theorem range_mapped {moves : Bool} (k : Mappable moves b) (r : Reads b v) {a n p : Nat} (at_ : Mapping.mapRange v.segments b.size a n = some p) {i : Nat} (lt : i < n) :
    mapped b (a+i) = some (byte b (p+i)) := by
  obtain ⟨h,mem,low,some_,high,le,rfl⟩ := offset_header r at_
  unfold mapped
  rw [covers_only k mem (covers_inside (by omega) (by omega)),Option.map_some,ite_eq_left (by omega)]
  congr 2
  omega

theorem range_word {moves : Bool} (k : Mappable moves b) (r : Reads b v) {a n p : Nat} (at_ : Mapping.mapRange v.segments b.size a n = some p) {i : Nat} (le : i+8 ≤ n) :
    wordAt b (a+i) = num b (p+i) 8 := by
  unfold wordAt num
  have all : ∀ j ∈ List.range 8, (mapped b (a+i+j)).getD 0 = byte b (p+i+j) := by
    intro j mem
    have := List.mem_range.mp mem
    rw [Nat.add_assoc,range_mapped k r at_ (i := i+j) (by omega),Option.getD_some,Nat.add_assoc]
  generalize List.range 8 = js at all
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons,List.foldr_cons,all j (List.mem_cons_self ..),ih fun j mem => all j (List.mem_cons_of_mem _ mem)]

/-! ## Entries -/

/-- An entry of the detailed description in the words of the short one. -/
def asFixup (e : SystemLink.Entry) : Fixup := ⟨e.site,e.code,e.row,e.addend⟩

private theorem filterMap_same {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons,List.filterMap_cons,h a (List.mem_cons_self ..),filterMap_same fun b mem => h b (List.mem_cons_of_mem _ mem)]

private theorem rows_records {moves : Bool} (k : Mappable moves b) (r : Reads b v) {a n p : Nat} (at_ : Mapping.mapRange v.segments b.size a n = some p) :
    (rows_ .x86 b (some ⟨a,p,n⟩)).map asFixup = (records b a n).filter (·.kind != 0) := by
  unfold rows_ records
  show List.map asFixup ((List.range (n/24)).filterMap _) = _
  rw [List.map_filterMap,List.filter_map,← List.filterMap_eq_filter,List.map_filterMap]
  apply filterMap_same
  intro i mem
  have lt := List.mem_range.mp mem
  have w0 := range_word k r at_ (i := 24*i) (by omega)
  have w1 := range_word k r at_ (i := 24*i+8) (by omega)
  have w2 := range_word k r at_ (i := 24*i+16) (by omega)
  simp only [← Nat.add_assoc] at w1 w2
  have addr : ∀ q, SystemLink.Machine.x86.format.address b q = num b q 8 := usual_address b
  simp only [addr]
  show Option.map asFixup (if (num b (p+24*i+8) 8 % 2^32 == 0) = true then none else
    some ⟨num b (p+24*i) 8,num b (p+24*i+8) 8 % 2^32,num b (p+24*i+8) 8 / 2^32,num b (p+24*i+16) 8⟩) = _
  by_cases zero : num b (p+24*i+8) 8 % 2^32 = 0
  · simp [Function.comp,Option.guard,w1,zero]
  · simp [Function.comp,Option.guard,w0,w1,w2,zero,asFixup]

private theorem expand_filter (c : Nat) : ∀ (n bits : Nat), expand 8 n c bits = ((List.range n).filter fun i => bits / 2^i % 2 = 1).map fun i => c+8*i := by
  intro n
  induction n generalizing c with
  | zero => intro _; rfl
  | succ n ih =>
    intro bits
    rw [expand,ih,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    have same : (fun i => decide (bits / 2^i % 2 = 1)) ∘ Nat.succ = fun i => decide (bits/2 / 2^i % 2 = 1) := by
      funext i
      simp only [Function.comp,Nat.succ_eq_add_one,Nat.pow_succ']
      rw [Nat.div_div_eq_div_mul]
    rw [same]
    have move : ∀ l : List Nat, l.map (fun i => c+8+8*i) = (l.map Nat.succ).map fun i => c+8*i := by
      intro l
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp,Nat.succ_eq_add_one]; omega
    rw [move]
    by_cases odd : bits % 2 = 1
    · simp [odd]
    · simp [odd]

/-- The places of the packed relocations are those that the reader of the detailed description finds. -/
private theorem packed_sites : ∀ (n : Nat) (cur : Option Nat) (sites : List Nat) (a : Nat),
    Relr.checked cur ((List.range n).map fun i => wordAt b (a+8*i)) = some sites → packed b a n (cur.getD 0) = sites.map fun p => ⟨p,8,0,wordAt b p⟩
  | 0, _, _, _, ok => by
    simp only [List.range_zero,List.map_nil,Relr.checked,Option.some.injEq] at ok
    subst ok; rfl
  | n+1, cur, sites, a, ok => by
    have rest : ((List.range n).map Nat.succ).map (fun i => wordAt b (a+8*i)) = (List.range n).map fun i => wordAt b (a+8+8*i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp,Nat.succ_eq_add_one]
      congr 1; omega
    rw [List.range_succ_eq_map,List.map_cons,rest,Relr.checked.eq_def] at ok
    dsimp only at ok
    rw [packed]
    simp only [Nat.mul_zero,Nat.add_zero] at ok
    by_cases even : wordAt b a % 2 = 0
    · simp only [even,ite_true] at ok ⊢
      split at ok
      · obtain ⟨l,made,rfl⟩ := Option.map_eq_some_iff.1 ok
        have := packed_sites n _ l (a+8) made
        simp only [Option.getD_some] at this
        rw [this,List.map_cons]
      · cases ok
    · simp only [even,ite_false] at ok ⊢
      cases cur with
      | none => cases ok
      | some c =>
        dsimp only at ok
        split at ok
        · obtain ⟨l,made,rfl⟩ := Option.map_eq_some_iff.1 ok
          have next := packed_sites n _ l (a+8) made
          rw [Option.getD_some] at next ⊢
          rw [show c+8*63 = c+504 from rfl,next,List.map_append,expand_filter,List.map_map]
          have same : ((List.range 63).filter fun i => decide (wordAt b a / 2^(i+1) % 2 = 1)) = (List.range 63).filter fun i => decide (wordAt b a / 2 / 2^i % 2 = 1) := by
            apply List.filter_congr
            intro i _
            rw [Nat.pow_succ',Nat.div_div_eq_div_mul]
          rw [same]
          rfl
        · cases ok

private theorem words_read (b : ByteArray) : ∀ (n p : Nat), Relr.readWords 8 false n (Relr.Store.read (Elf.bytes b) p (8*n)) = (List.range n).map fun i => num b (p+8*i) 8
  | 0, _ => rfl
  | n+1, p => by
    have split : Relr.Store.read (Elf.bytes b) p (8*(n+1)) = Relr.Store.read (Elf.bytes b) p 8 ++ Relr.Store.read (Elf.bytes b) (p+8) (8*n) := by
      unfold Relr.Store.read
      rw [show 8*(n+1) = 8+8*n by omega,List.range_add,List.map_append,List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp,Nat.add_assoc]
    have eight : (Relr.Store.read (Elf.bytes b) p 8).length = 8 := by simp [Relr.Store.read]
    rw [split,Relr.readWords,List.take_left' eight,List.drop_left' eight,words_read b n (p+8),List.range_succ_eq_map,List.map_cons,List.map_map]
    have head : Relr.value (Relr.order false (Relr.Store.read (Elf.bytes b) p 8)) = num b (p+8*0) 8 := num_eq b p 8
    rw [head]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    show num b (p+8+8*i) 8 = num b (p+8*(i+1)) 8
    rw [show p+8+8*i = p+8*(i+1) by omega]

attribute [local irreducible] wordAt num records packed in
/-- The two readers find the same entries for the loader, those of DT_RELR in another order. -/
theorem linked_entries {moves : Bool} (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) : (v.entries.map asFixup).Perm (entries b) := by
  obtain ⟨r,dyn,s⟩ := view_steps ok
  have look := linked_tag ok
  obtain ⟨packed_,sites,firsts,main,jumps,p1,p2,p3,p4,m1,j1,all⟩ := s.entries
  have table : ∀ {a n c u t}, Elf.table b v.segments v.tags a n c u = .ok t → t = none ∧ tag b a = none ∨
      ∃ p size off, t = some ⟨p,off,size⟩ ∧ tag b a = some p ∧ tag b n = some size ∧ size % u = 0 ∧ Mapping.mapRange v.segments b.size p size = some off := by
    intro a n c u t made
    unfold Elf.table at made
    simp only [look] at made
    split at made
    · rename_i x _ _; cases made; exact .inl ⟨rfl,x⟩
    · rename_i p size stride x y z
      obtain ⟨_,fits,made⟩ := bind_ok.mp made
      split at made
      · rename_i off at_
        cases made
        have fits := checked (reason := "bad dynamic entry size or length") fits
        simp only [Bool.and_eq_true,beq_iff_eq] at fits
        exact .inr ⟨p,size,off,rfl,x,y,fits.2,at_⟩
      · cases made
    · cases made
  unfold entries
  rw [all,List.map_append,List.map_append]
  refine List.Perm.append (List.Perm.append ?_ ?_) ?_
  · have addends : firsts.map asFixup = (sites.map fun p => (⟨p,8,0,wordAt b p⟩ : Fixup)).reverse := by
      rw [p4,List.map_reverse,List.map_map]
      refine congrArg _ (List.map_congr_left fun p mem => ?_)
      obtain ⟨off,at_⟩ := Option.isSome_iff_exists.mp (p3 p mem)
      have := range_word k r at_ (i := 0) (by omega)
      simp only [Nat.add_zero] at this
      simp only [Function.comp,asFixup,at_,Option.getD_some,this]
    rw [addends]
    refine (List.reverse_perm _).trans (.of_eq ?_)
    rcases table p1 with ⟨rfl,x⟩ | ⟨p,size,off,rfl,x,y,whole,at_⟩
    · have : sites = [] := by
        have : Relr.readIncremental [] = some sites := p2
        simpa [Relr.readIncremental,Relr.readWords,Relr.checked] using this
      simp [this,x]
    · simp only [x,y,Option.elim,Option.getD_some]
      have eight : size = 8*(size/8) := by omega
      have length : (Relr.Store.read (Elf.bytes b) off size).length = size := by simp [Relr.Store.read]
      have p2 : Relr.readIncremental (Relr.Store.read (Elf.bytes b) off size) = some sites := p2
      rw [Relr.readIncremental,length,ite_eq_left whole] at p2
      have words : Relr.readWords 8 false (size/8) (Relr.Store.read (Elf.bytes b) off size) = (List.range (size/8)).map fun i => wordAt b (p+8*i) := by
        rw [show Relr.Store.read (Elf.bytes b) off size = Relr.Store.read (Elf.bytes b) off (8*(size/8)) from congrArg _ eight,words_read]
        apply List.map_congr_left
        intro i mem
        have := List.mem_range.mp mem
        exact (range_word k r at_ (by omega)).symm
      rw [words] at p2
      exact (packed_sites _ none _ _ p2).symm
  · rcases table m1 with ⟨rfl,x⟩ | ⟨p,size,off,rfl,x,y,_,at_⟩
    · simp [x,rows_]
    · simp only [x,y,Option.elim,Option.getD_some]
      rw [rows_records k r at_]
  · cases j1 with
    | none x y _ => rw [look] at x; simp [x,rows_]
    | empty _ x _ =>
      rw [look] at x
      have nothing : ∀ a, records b a 0 = [] := fun a => by unfold records; rfl
      simp only [x,rows_,nothing,Option.getD_some,List.map_nil,List.filter_nil]
      cases tag b 23 <;> exact .refl _
    | some x y _ at_ =>
      rw [look] at x y
      simp only [x,y,Option.elim,Option.getD_some]
      rw [rows_records k r at_]

/-! ## Names and symbols -/

private theorem text_loop (b : ByteArray) : ∀ (n p : Nat) (out : List Nat),
    (forIn (m := Id) (List.range' p n) out fun i out => if (Elf.bytes b i == 0) = true then .done out else .yield (Elf.bytes b i :: out)) = (textIn b n p).reverse ++ out
  | 0, p, out => rfl
  | n+1, p, out => by
    rw [List.range'_succ,List.forIn_cons,textIn]
    have same := byte_eq b p
    by_cases zero : byte b p = 0
    · simp only [same,zero,beq_self_eq_true,ite_true]; rfl
    · have rest := text_loop b n (p+1) (byte b p :: out)
      have no : (byte b p == 0) = false := by simpa using zero
      simp only [same,no,Bool.false_eq_true,zero,ite_false,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact rest

/-- Both readers find the same text at a place in the file. -/
theorem view_text (b : ByteArray) (p : Nat) : View.text b p = text b p := by
  unfold View.text text
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  have loop := text_loop b (b.size-p) p []
  rw [List.append_nil] at loop
  have back := congrArg List.reverse loop
  rw [List.reverse_reverse] at back
  rw [← back,show (b.size-p+1-1)/1 = b.size-p by omega]
  rfl

/-- Where the reader finds a range is where `stored` says. -/
theorem range_stored {moves : Bool} (k : Mappable moves b) (r : Reads b v) {a n p : Nat} (at_ : Mapping.mapRange v.segments b.size a n = some p) {i : Nat}
    (lt : i < n ∨ i = 0) : stored b (a+i) = p+i := by
  obtain ⟨h,mem,low,some_,high,le,rfl⟩ := offset_header r at_
  have here : a+i < h.address+h.stored := by omega
  have one := covers_only k mem (covers_inside (h := h) (a := a+i) (by omega) (by omega))
  unfold stored
  cases found : (loads b).find? fun h => decide (h.address ≤ a+i) && decide (a+i < h.address+h.stored) with
  | none =>
    have := List.find?_eq_none.mp found h mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at this
    omega
  | some g =>
    have at_g := List.find?_some found
    simp only [Bool.and_eq_true,decide_eq_true_eq] at at_g
    have g_mem := List.mem_of_find?_eq_some found
    have := covers_only k g_mem (covers_inside (h := g) (a := a+i) (by omega) (by have := (k.fits g g_mem).2.1; omega))
    rw [one] at this
    obtain rfl := Option.some.inj this
    show h.offset+(a+i)-h.address = _
    omega

theorem linked_string {moves : Bool} (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) {i : Nat} {n : List Nat} (at_ : v.string b i = some n) : n = string b i := by
  have r := (view_steps ok).1
  unfold View.string at at_
  simp only [linked_tag ok,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at at_
  obtain ⟨a,tag5,base,off,rfl⟩ := at_
  have := range_stored k r off (i := 0) (.inr rfl)
  simp only [Nat.add_zero] at this
  rw [view_text]
  unfold string
  rw [tag5,Option.getD_some,this]

/-- A row of the table of names, as both read it. `w` is the word of DT_VERSYM for it. -/
structure ReadRow (b : ByteArray) (v : View) (s : View.Symbol) (n : NameRow) (w : Nat) : Prop where
  name : s.name = n.name
  defined : s.defined = true ↔ n.place ≠ 0
  value : s.value = n.value
  number : n.number = w % 2^15
  hidden : n.hidden = decide (2^15 ≤ w)
  version : s.version = v.versions.lookup w
  tag : s.tag = if w = 0x8001 then some ([],true) else (v.own.lookup (w % 2^15)).map (·,decide (2^15 ≤ w))

theorem linked_symbol {moves : Bool} (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) {i : Nat} {s : View.Symbol} (at_ : v.symbol b i = some s) :
    ((tag b 0x6ffffff0).isSome = true → ∃ w, ReadRow b v s (nameRow b i) w) ∧
    (tag b 0x6ffffff0 = none → s.name = (nameRow b i).name ∧ (s.defined = true ↔ (nameRow b i).place ≠ 0) ∧ s.value = (nameRow b i).value ∧ (nameRow b i).number = 1 ∧
      (nameRow b i).hidden = false ∧ s.version = v.versions.lookup 0) := by
  have r := (view_steps ok).1
  unfold View.symbol at at_
  simp only [r.machine,linked_tag ok,Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
  obtain ⟨t,tag6,p,off,name,named,at_⟩ := at_
  have off : Mapping.mapRange v.segments b.size (t+24*i) 24 = some p := off
  have there := range_stored k r off (i := 0) (.inr rfl)
  simp only [Nat.add_zero] at there
  have fields : SystemLink.Machine.x86.format.readSymbol b p = (num b p 4,num b (p+4) 1,num b (p+5) 1,num b (p+6) 2,num b (p+8) 8,num b (p+16) 8) := readSymbol_parts b p
  rw [fields] at named at_
  dsimp only at named at_
  have name_ := linked_string k ok named
  have same : (nameRow b i).name = name ∧ (nameRow b i).place = num b (p+6) 2 ∧ (nameRow b i).value = num b (p+8) 8 := by
    unfold nameRow
    simp only [tag6,Option.getD_some,there]
    exact ⟨name_.symm,trivial,trivial⟩
  constructor
  · intro versioned
    obtain ⟨u,at_u⟩ := Option.isSome_iff_exists.mp versioned
    simp only [at_u,Option.bind_eq_some_iff,Option.map_eq_some_iff,Option.pure_def,Option.some.injEq] at at_
    obtain ⟨w,⟨q,off2,rfl⟩,rfl⟩ := at_
    have off2 : Mapping.mapRange v.segments b.size (u+2*i) 2 = some q := off2
    have there2 := range_stored k r off2 (i := 0) (.inr rfl)
    simp only [Nat.add_zero] at there2
    refine ⟨num b q 2,same.1.symm,by simp [same.2.1],same.2.2.symm,?_,?_,by simp only [machine_read],?_⟩
    · unfold nameRow numberAt; simp only [at_u,Option.elim,there2]
    · unfold nameRow numberAt; simp only [at_u,Option.elim,there2]
    · simp only [machine_read,beq_iff_eq]
  · intro none_
    simp only [none_,Option.pure_def,Option.bind_some,Option.some.injEq] at at_
    subst at_
    refine ⟨same.1.symm,by simp [same.2.1],same.2.2.symm,?_,?_,rfl⟩
    · unfold nameRow; simp [none_]
    · unfold nameRow; simp [none_]

/-- The sizes of the tables of entries, and where they are. The reader doesn't look at the kind of an empty DT_JMPREL. -/
theorem linked_tables (ok : View.read b .x86 none = .ok v) :
    (∀ t ∈ [(9,24),(37,8)], ∀ n ∈ tag b t.1, n = t.2) ∧ ((tag b 23).isSome = true → (tag b 20).isSome = true) ∧ (∀ n ∈ tag b 20, n = 7 ∨ tag b 2 = some 0) ∧
    ∀ t ∈ [(7,8),(23,2),(36,35)], ∀ a ∈ tag b t.1, ∃ n ∈ tag b t.2, Present b a n := by
  obtain ⟨r,dyn,s⟩ := view_steps ok
  have look := linked_tag ok
  obtain ⟨packed_,sites,firsts,main,jumps,p1,_,_,_,m1,j1,_⟩ := s.entries
  have inside : ∀ {a n off}, Mapping.mapRange v.segments b.size a n = some off → Present b a n := fun at_ => by
    obtain ⟨h,mem,low,_,high,_,_⟩ := offset_header r at_
    exact .inr ⟨h,mem,low,high⟩
  have table : ∀ {a n c u t}, Elf.table b v.segments v.tags a n c u = .ok t → (∀ x ∈ tag b c, x = u) ∧ ∀ p ∈ tag b a, ∃ size ∈ tag b n, Present b p size := by
    intro a n c u t made
    unfold Elf.table at made
    simp only [look] at made
    split at made
    · rename_i x _ z
      rw [x,z]
      exact ⟨fun _ no => by simp at no,fun _ no => by simp at no⟩
    · rename_i p size stride x y z
      obtain ⟨_,fits,made⟩ := bind_ok.mp made
      split at made
      · rename_i off at_
        have fits := checked (reason := "bad dynamic entry size or length") fits
        simp only [Bool.and_eq_true,beq_iff_eq] at fits
        rw [x,y,z]
        refine ⟨fun x mem => ?_,fun q mem => ?_⟩
        · cases mem; exact fits.1
        · cases mem; exact ⟨size,rfl,inside at_⟩
      · cases made
    · cases made
  obtain ⟨main_size,main_in⟩ := table m1
  obtain ⟨packed_size,packed_in⟩ := table p1
  have rest : ((tag b 23).isSome = true → (tag b 20).isSome = true) ∧ (∀ n ∈ tag b 20, n = 7 ∨ tag b 2 = some 0) ∧ ∀ a ∈ tag b 23, ∃ n ∈ tag b 2, Present b a n := by
    cases j1 with
    | none x _ z =>
      rw [look] at x z
      rw [x,z]
      exact ⟨fun no => (by cases no),fun _ no => by simp at no,fun _ no => by simp at no⟩
    | empty _ y z =>
      rw [look] at y z
      rw [y,z]
      exact ⟨fun _ => rfl,fun _ _ => .inr rfl,fun _ _ => ⟨0,rfl,.inl rfl⟩⟩
    | some x y z at_ =>
      rw [look] at x y z
      rw [x,y,z]
      exact ⟨fun _ => rfl,fun n mem => .inl (by cases mem; rfl),fun a mem => by cases mem; exact ⟨_,rfl,inside at_⟩⟩
  refine ⟨?_,rest.1,rest.2.1,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨main_size,packed_size⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨main_in,rest.2.2,packed_in⟩

end Short
