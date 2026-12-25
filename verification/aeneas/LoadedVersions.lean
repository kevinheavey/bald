import DefinedVersions
import MarkedVersions
import SymbolVersions
import SysvHash
import SystemLinkVersionBytes

/-! What a loader finds under the number of a dynamic symbol: in `.gnu.version_r` the library and the version that Bald chose for it, and in
`.gnu.version_d` the file's own version. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open bald_layout_types (VerDef)
open LoaderNames (closed)
open NumberedVersions (Says)
open OwnVersions (Belongs Reads)
open DefinedVersions (Defined Named)
open MarkedVersions (Marked)
open SymbolVersions (Finds Versioned Asks Bare marks)
open SystemLink (View)
open SystemLink.VersionBytes (Has Good Numbered entries needs_read defs_read owned)
open Relr Relr.Mapping
open Relr.Dynamic (Writer.Aux Writer.VerNeed Writer.VerDef Writer.needs Writer.defs)
namespace LoadedVersions
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev letters (s : Slice Std.U8) : List Nat := s.val.map UScalar.val

/-- No NUL ends the name early. -/
abbrev Solid (s : Slice Std.U8) : Prop := 0#u8 ∉ s.val

theorem text_loop (b : ByteArray) : ∀ (w : List Nat) (n p : Nat) (out : List Nat), Has b p (w ++ [0]) → 0 ∉ w → p + n = max p b.size →
    (forIn (m := Id) (List.range' p n) out fun i out => if (Elf.bytes b i == 0) = true then .done out else .yield (Elf.bytes b i :: out)) = w.reverse ++ out
  | w, 0, p, out, has, solid, size => by
    cases w with
    | nil => rfl
    | cons c w =>
      have c_ : Elf.bytes b p = c := has 0 c rfl
      rw [Elf.bytes,dite_eq_right (by omega)] at c_
      exact absurd (List.mem_cons.2 (.inl c_)) solid
  | [], n+1, p, out, has, _, _ => by
    have zero : Elf.bytes b p = 0 := has 0 0 rfl
    rw [List.range'_succ,List.forIn_cons]
    simp only [zero,beq_self_eq_true,ite_true]; rfl
  | c :: w, n+1, p, out, has, solid, size => by
    have c_ : Elf.bytes b p = c := has 0 c rfl
    have no : (c == 0) = false := by simpa using fun h : c = 0 => solid (by simp [h])
    have rest := text_loop b w n (p+1) (c :: out) (fun i v h => by rw [show p+1+i = p+(i+1) by omega]; exact has (i+1) v h)
      (fun h => solid (List.mem_cons_of_mem _ h)) (by omega)
    rw [List.range'_succ,List.forIn_cons]
    simp only [c_,no,Bool.false_eq_true,ite_false,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact rest

/-- The claim's reader gets a text up to its NUL. -/
theorem text_here {b : ByteArray} {p : Nat} {w : List Nat} (has : Has b p (w ++ [0])) (solid : 0 ∉ w) : View.text b p = w := by
  have loop := text_loop b w (b.size-p) p [] has solid (by omega)
  have back := congrArg List.reverse loop
  rw [List.append_nil,List.reverse_reverse] at back
  unfold View.text
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  rw [show (b.size-p+1-1)/1 = b.size-p by omega]
  exact back

/-- A string of the table that stands in the file at `strings`. -/
theorem said {b : ByteArray} {strings off : Nat} {table : List Std.U8} {s : Slice Std.U8} (placed : Has b strings (table.map UScalar.val))
    (here : closed s <+: table.drop off) (solid : Solid s) : View.text b (strings+off) = letters s := by
  refine text_here (fun i v h => ?_) fun h => ?_
  · obtain ⟨more,eq⟩ := here
    have : (table.map UScalar.val)[off+i]? = some v := by
      rw [← List.getElem?_drop,← List.map_drop,← eq,List.map_append,List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.1 h).1
        simpa [closed] using this)]
      simpa [closed] using h
    rw [Nat.add_assoc]
    exact placed _ _ this
  · obtain ⟨c,mem,zero⟩ := List.mem_map.1 h
    exact solid (by rwa [show c = 0#u8 from UScalar.eq_of_val_eq zero] at mem)

def aux (v : bald_layout_types.VersionRequirement) : Writer.Aux := ⟨v.hash.val,v.flags.val,v.index.val,v.name.val⟩
/-- The record in terms of the bytes that `VersionTables.needs_written` is about. -/
def need (v : bald_layout_types.VerNeed) : Writer.VerNeed := ⟨v.soname_off.val,v.auxes.val.map aux⟩

theorem hash_right {s : Slice Std.U8} {h : Std.U32} (is : bald_elf_hash.elf_hash s = ok h) : h.val = Relr.Dynamic.HashIndex.sysvHash (letters s) := by
  obtain ⟨h',ran,eq⟩ := SysvHash.whole s
  obtain rfl : h = h' := by
    have : (ok h : Result Std.U32) = ok h' := is.symm.trans ran
    simpa using this
  exact eq

theorem lookup_all {α : Type} {l : List (Nat × α)} {n : Nat} {x : α} (mem : (n,x) ∈ l) (all : ∀ y, (n,y) ∈ l → y = x) : l.lookup n = some x := by
  induction l with
  | nil => cases mem
  | cons p l ih =>
    obtain ⟨m,y⟩ := p
    rw [List.lookup_cons]
    by_cases h : n = m
    · subst h; simp [all y (by simp)]
    · rw [show (n == m) = false by simpa using h]
      refine ih ?_ fun y' h' => all y' (List.mem_cons_of_mem _ h')
      rcases List.mem_cons.1 mem with h' | h'
      · exact absurd (Prod.mk.inj h').1 h
      · exact h'

theorem lookup_none {α : Type} {l : List (Nat × α)} {n : Nat} (no : ∀ y, (n,y) ∉ l) : l.lookup n = none := by
  rw [List.lookup_eq_none_iff]
  rintro ⟨m,y⟩ mem
  simp only [ne_eq,bne_iff_ne]
  intro h
  exact no y (h ▸ mem)

/-- Under the number of a version the reader finds its library and name, and under those of the file's own versions it finds nothing. -/
theorem needs_loaded {b : ByteArray} {ss : List Mapping.Segment} {strings first off : Nat} {table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))}
    {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs} {out : versions.Requirements} (is : Versioned table dsos s inputs out)
    (placed : Has b strings (table.map UScalar.val)) (libraries : ∀ library ∈ dsos.val, Solid library.soname.slice)
    (solid : ∀ a, Asks dsos.val s inputs a → Solid a.2) (count : ∀ v ∈ out.needed.val, v.auxes.val.length < 2^16) (layout : layoutOk ss b.size = true)
    (mapped : mapRange ss b.size first (Writer.needs (out.needed.val.map need)).length = some off) (has : Has b off (Writer.needs (out.needed.val.map need))) :
    ∃ versions optional, View.needs Elf.number b ss strings first out.needed.val.length = .ok (versions,optional) ∧
      (∀ n d v library, Solid v → Finds table dsos.val out.needed.val n d v → dsos.val[d.val]? = some library →
        versions.lookup n.val = some (letters library.soname.slice,letters v)) ∧
      (∀ n, n ≤ inputs.verdefs.val.length ∨ 2^15 ≤ n → versions.lookup n = none) ∧
      (∀ p ∈ versions, ∃ (n : Std.U16) (d : DsoId) (v : Slice Std.U8) (library : bald_dynamic.SharedObject (σ := σ)), p = (n.val,letters library.soname.slice,letters v) ∧
        Finds table dsos.val out.needed.val n d v ∧ dsos.val[d.val]? = some library ∧
        (Asks dsos.val s inputs (d,v) ∨ v.val.map (·.val) ∈ marks inputs ∧ ∃ w, Asks dsos.val s inputs (d,w) ∧ GlibcFeatures.Glibc id dsos.val (d,w))) ∧
      ∀ n : Std.U16, n.val ∈ optional → ¬SymbolVersions.Strict out.needed.val n := by
  have solid_ : ∀ v : Slice Std.U8, v.val.map (·.val) ∈ marks inputs → Solid v := by
    intro v mem zero
    have : 0 ∈ v.val.map (·.val) := List.mem_map.2 ⟨_,zero,rfl⟩
    unfold marks at mem
    rcases List.mem_append.1 mem with mem | mem <;> split at mem <;> simp only [List.mem_singleton,List.not_mem_nil] at mem <;>
      (rw [mem] at this; revert this; decide)
  have known : ∀ v ∈ out.needed.val, ∀ r ∈ v.auxes.val, ∃ text : Slice Std.U8, Says table r text ∧ View.text b (strings+r.name.val) = letters text := by
    intro v hv r hr
    obtain ⟨d,text,tells,-,why⟩ := (is.only_ v hv).2 r hr
    refine ⟨text,tells,said placed tells.2 ?_⟩
    rcases why with h | ⟨h,-⟩
    · exact solid _ h
    · exact solid_ _ h
  have good : ∀ v ∈ out.needed.val.map need, Good b strings v := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hw
    refine ⟨by simpa [need] using count v hv,by change v.soname_off.val < _; scalar_tac,fun a ha => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 ha
    obtain ⟨text,tells,is_⟩ := known v hv r hr
    refine ⟨?_,by change r.hash.val < _; scalar_tac,by change r.flags.val < _; scalar_tac,by change r.index.val < _; scalar_tac,by change r.name.val < _; scalar_tac⟩
    change r.hash.val = Relr.Dynamic.HashIndex.sysvHash (View.text b (strings+r.name.val))
    rw [is_]; exact hash_right tells.1
  have run := needs_read b strings layout mapped has good
  rw [List.length_map] at run
  refine ⟨_,_,run,?_,?_,?_,?_⟩
  rotate_right
  · intro n mem strict
    obtain ⟨w,hw,mem⟩ := List.mem_flatMap.1 (List.mem_reverse.1 mem)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hw
    obtain ⟨a,ha,eq⟩ := List.mem_map.1 mem
    obtain ⟨ha,weak⟩ := List.mem_filter.1 ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 ha
    have zero := strict v hv r hr (UScalar.eq_of_val_eq eq)
    simp [aux,zero] at weak
  all_goals
    have member : ∀ n x, (n,x) ∈ (((out.needed.val.map need).flatMap fun v => entries b strings v v.auxes).reverse) →
        ∃ v ∈ out.needed.val, ∃ r ∈ v.auxes.val, r.index.val = n ∧ x = (View.text b (strings+v.soname_off.val),View.text b (strings+r.name.val)) := by
      intro n x mem
      obtain ⟨w,hw,mem⟩ := List.mem_flatMap.1 (List.mem_reverse.1 mem)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hw
      obtain ⟨a,ha,eq⟩ := List.mem_map.1 mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.1 ha
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨v,hv,r,hr,rfl,rfl⟩
  · rintro n d v library plain ⟨v0,hv,r,hr,rfl,tells,library',at_',name_⟩ at_
    obtain rfl := Option.some.inj (at_.symm.trans at_')
    have here : View.text b (strings+v0.soname_off.val) = letters library.soname.slice := said placed name_ (libraries _ (List.mem_of_getElem? at_))
    have text_ : View.text b (strings+r.name.val) = letters v := said placed tells.2 plain
    refine lookup_all ?_ fun y mem => ?_
    · refine List.mem_reverse.2 (List.mem_flatMap.2 ⟨need v0,List.mem_map_of_mem hv,List.mem_map.2 ⟨aux r,List.mem_map_of_mem hr,?_⟩⟩)
      change (r.index.val,View.text b (strings+v0.soname_off.val),View.text b (strings+r.name.val)) = _
      rw [here,text_]
    · obtain ⟨v1,hv1,r1,hr1,same,rfl⟩ := member _ _ mem
      obtain ⟨rfl,library1,mem1,one,two⟩ := (is.single v0 hv r hr).2.2 v1 hv1 r1 hr1 (UScalar.eq_of_val_eq same)
      rw [text_,said placed two (libraries _ mem1),← said placed one (libraries _ mem1),here]
  · intro n outside
    refine lookup_none fun y mem => ?_
    obtain ⟨v,hv,r,hr,rfl,-⟩ := member _ _ mem
    have := is.single v hv r hr
    omega
  · rintro ⟨n,x⟩ mem
    obtain ⟨v,hv,r,hr,rfl,rfl⟩ := member _ _ mem
    obtain ⟨d,text,tells,⟨library,at_,name_⟩,why⟩ := (is.only_ v hv).2 r hr
    have plain : Solid text := by
      rcases why with h | ⟨h,-⟩
      · exact solid _ h
      · exact solid_ _ h
    refine ⟨r.index,d,text,library,?_,⟨v,hv,r,hr,rfl,tells,library,at_,name_⟩,at_,why⟩
    rw [said placed name_ (libraries _ (List.mem_of_getElem? at_)),said placed tells.2 plain]

def definition (v : VerDef) : Writer.VerDef := ⟨v.ndx.val,v.flags.val,v.hash.val,v.name_off.val,v.parent_name_offsets.val.map (·.val)⟩

omit [Calls σ] in
/-- Under the number of a version of the file the reader finds its name, and nothing under any other number. -/
theorem own_loaded {b : ByteArray} {ss : List Mapping.Segment} {strings first off : Nat} {table : List Std.U8}
    {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool}
    {out : versions.Definitions} (is : Defined script base explicit undeclared table out) {records : List VerDef} (marked : Marked out.records.val records)
    (placed : Has b strings (table.map UScalar.val)) (plain : Solid base) (solid : ∀ text, Named script explicit undeclared text → Solid text)
    (count : ∀ v ∈ out.records.val, v.parent_name_offsets.val.length + 1 < 2^16) (layout : layoutOk ss b.size = true)
    (mapped : mapRange ss b.size first (Writer.defs (records.map definition)).length = some off) (has : Has b off (Writer.defs (records.map definition))) :
    ∃ own, View.defs Elf.number b ss strings first records.length = .ok own ∧
      (∀ v text, Solid text → Belongs out.records.val table v text → own.lookup v.val = some (letters text)) ∧
      (∀ n, n ≤ 1 ∨ out.records.val.length < n → own.lookup n = none) ∧ ∀ p ∈ own, ∃ text, Named script explicit undeclared text ∧ p.2 = letters text := by
  have long := marked.length_eq
  have back : ∀ (i : Nat) e, records[i]? = some e → ∃ d, out.records.val[i]? = some d ∧ e.ndx = d.ndx ∧ e.hash = d.hash ∧ e.name_off = d.name_off ∧
      e.parent_name_offsets = d.parent_name_offsets ∧ e.flags.val % 2 = d.flags.val % 2 := by
    intro i e at_
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    obtain ⟨e',at_',good⟩ := SymbolVersions.partner marked (List.getElem?_eq_getElem (show i < out.records.val.length by omega))
    obtain rfl := Option.some.inj (at_.symm.trans at_')
    exact ⟨_,List.getElem?_eq_getElem _,good⟩
  have known : ∀ (i : Nat) d, out.records.val[i]? = some d → ∃ text, Reads table d text ∧ View.text b (strings+d.name_off.val) = letters text ∧
      (d.flags.val % 2 = 1 ↔ i = 0) ∧ (0 < i → Named script explicit undeclared text) := by
    intro i d at_
    cases i with
    | zero =>
      obtain ⟨d',at_',reads,flags_⟩ := is.file fun h => by rw [h] at at_; cases at_
      obtain rfl : d' = d := by rw [List.head?_eq_getElem?] at at_'; exact Option.some.inj (at_'.symm.trans at_)
      exact ⟨base,reads,said placed reads.2 plain,by simp [flags_],fun h => absurd h (by omega)⟩
    | succ i =>
      obtain ⟨flags_,text,reads,named⟩ := is.others i d at_
      exact ⟨text,reads,said placed reads.2 (solid _ named),by simp [flags_],fun _ => named⟩
  have good : ∀ j v, (records.map definition)[j]? = some v → Numbered b strings j v := by
    intro j v at_
    rw [List.getElem?_map] at at_
    obtain ⟨e,at_e,rfl⟩ := Option.map_eq_some_iff.1 at_
    obtain ⟨d,at_d,ndx_,hash_,name_,parents_,flags_⟩ := back j e at_e
    obtain ⟨text,reads,text_,first_,-⟩ := known j d at_d
    refine ⟨?_,?_,?_,by change e.ndx.val < _; scalar_tac,by change e.flags.val < _; scalar_tac,by change e.hash.val < _; scalar_tac,
      by change e.name_off.val < _; scalar_tac,by simpa [definition,parents_] using count d (List.mem_of_getElem? at_d)⟩
    · change e.ndx.val = _
      rw [ndx_]; exact is.numbered j d at_d
    · change e.flags.val % 2 = 1 ↔ _
      rw [flags_]; exact first_
    · change e.hash.val = Relr.Dynamic.HashIndex.sysvHash (View.text b (strings+e.name_off.val))
      rw [hash_,name_,text_]; exact hash_right reads.1
  have run := defs_read b strings layout mapped has good
  rw [List.length_map] at run
  have member : ∀ n x, (n,x) ∈ (owned b strings (records.map definition)).reverse ↔
      ∃ i d, out.records.val[i+1]? = some d ∧ n = i+2 ∧ x = View.text b (strings+d.name_off.val) := by
    intro n x
    rw [List.mem_reverse,owned,← List.map_drop,List.map_map,List.mem_map]
    constructor
    · rintro ⟨e,mem,eq⟩
      obtain ⟨i,at_⟩ := List.mem_iff_getElem?.1 mem
      rw [List.getElem?_drop,Nat.add_comm 1] at at_
      obtain ⟨d,at_d,ndx_,-,name_,-⟩ := back _ e at_
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨i,d,at_d,by change e.ndx.val = _; rw [ndx_,is.numbered _ d at_d],by change View.text b (strings+e.name_off.val) = _; rw [name_]⟩
    · rintro ⟨i,d,at_d,rfl,rfl⟩
      obtain ⟨e,at_e,ndx_,-,name_,-⟩ := SymbolVersions.partner marked at_d
      refine ⟨e,List.mem_iff_getElem?.2 ⟨i,by rw [List.getElem?_drop,Nat.add_comm 1]; exact at_e⟩,?_⟩
      change (e.ndx.val,View.text b (strings+e.name_off.val)) = _
      rw [ndx_,name_,is.numbered _ d at_d]
  refine ⟨_,run,?_,?_,?_⟩
  · rintro v text plain ⟨i,d,at_d,pos,num,-,reads⟩
    obtain ⟨i,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    refine lookup_all ((member _ _).2 ⟨i,d,at_d,num,(said placed reads.2 plain).symm⟩) fun y mem => ?_
    obtain ⟨j,d',at_d',same,rfl⟩ := (member _ _).1 mem
    obtain rfl : i = j := by omega
    obtain rfl := Option.some.inj (at_d.symm.trans at_d')
    exact said placed reads.2 plain
  · intro n outside
    refine lookup_none fun y mem => ?_
    obtain ⟨i,d,at_d,rfl,-⟩ := (member _ _).1 mem
    have := (List.getElem?_eq_some_iff.1 at_d).1
    omega
  · rintro ⟨n,x⟩ mem
    obtain ⟨i,d,at_d,-,rfl⟩ := (member _ _).1 mem
    obtain ⟨text,-,text_,-,named⟩ := known _ d at_d
    exact ⟨text,named (by omega),text_⟩

/-- What the claim's reader makes of a symbol's number: its own version, and whether a reference has to name it. -/
def tag (own : List (Nat × List Nat)) (n : Nat) : Option (List Nat × Bool) :=
  if n == 0x8001 then some ([],true) else (own.lookup (n%0x8000)).map (·,n ≥ 0x8000)

/-- The part of `own_loaded` about the numbers. -/
def Owned (own : List (Nat × List Nat)) (records : List VerDef) (table : List Std.U8) : Prop :=
  (∀ v text, Solid text → Belongs records table v text → own.lookup v.val = some (letters text)) ∧ ∀ n, n ≤ 1 ∨ records.length < n → own.lookup n = none

theorem hidden_val (v : Std.U16) (small : v.val < 2^15) : (v ||| 32768#u16).val = v.val + 2^15 := by
  rw [UScalar.val_or,show (32768#u16 : Std.U16).val = 2^15 from rfl,Nat.or_comm,← Nat.mul_one (2^15),← Nat.two_pow_add_eq_or_of_lt small]
  omega

/-- Numbers without a version, and those of libraries. -/
theorem tag_none {own : List (Nat × List Nat)} {records : List VerDef} {table : List Std.U8} (loaded : Owned own records table) {n : Nat} (small : n < 2^15)
    (outside : n ≤ 1 ∨ records.length < n) : tag own n = none := by
  unfold tag
  rw [show (n == 0x8001) = false by simp; omega,show n%0x8000 = n by omega,loaded.2 n outside]
  rfl

theorem tag_some {own : List (Nat × List Nat)} {records : List VerDef} {table : List Std.U8} (loaded : Owned own records table) (few : records.length < 2^15)
    {v : Std.U16} {text : Slice Std.U8} (plain : Solid text) (here : Belongs records table v text) (default : Bool) :
    tag own (if default then v else v ||| 32768#u16).val = some (letters text,!default) := by
  have found := loaded.1 v text plain here
  obtain ⟨i,d,at_,pos,num,-⟩ := here
  have lt := (List.getElem?_eq_some_iff.1 at_).1
  have small : v.val < 2^15 := by omega
  unfold tag
  cases default with
  | true =>
    simp only [ite_true]
    rw [show (v.val == 0x8001) = false by simp; omega,show v.val%0x8000 = v.val by omega,found]
    simp; omega
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [hidden_val v small,show (v.val+2^15 == 0x8001) = false by simp; omega,show (v.val+2^15)%0x8000 = v.val by omega,found]
    simp

section
variable {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool}
  {table : List Std.U8} {out : versions.Definitions} {own : List (Nat × List Nat)}

omit [Calls σ] in
/-- A symbol that `.symver` binds has the version that this gives it: `foo@V` only for references that name it. -/
theorem explicit_tag (is : Defined script base explicit undeclared table out) (loaded : Owned own out.records.val table) (solid : ∀ p ∈ explicit.entries, 0#u8 ∉ p.2.1.val)
    {g : bald_input_types.GlobalId} {v : Std.U16} (here : MapLooks.look out.explicit_versions g = some v) :
    ∃ text default, (g,(text,default)) ∈ explicit.entries ∧ tag own v.val = some (text.val.map (·.val),!default) := by
  obtain ⟨text,default,mem,bound_⟩ := is.explicit_ g v here
  have same : (alloc.vec.Vec.deref text).val = text.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  refine ⟨text,default,mem,?_⟩
  unfold DefinedVersions.Bound at bound_
  split at bound_
  · rename_i none_
    obtain ⟨rfl,rfl⟩ := bound_
    rw [none_]; rfl
  · obtain ⟨n,belongs,rfl⟩ := bound_
    have := tag_some loaded is.few (by rw [Solid,same]; exact solid _ mem) belongs default
    rwa [letters,same] at this

omit [Calls σ] in
/-- A symbol of a named node of the script has the version with that name, also for references without one. -/
theorem node_tag (is : Defined script base explicit undeclared table out) (loaded : Owned own out.records.val table) {s : bald_version_script.VersionScript (σ := σ)}
    (some_ : script = some s) {i : Nat} {n : bald_version_script.VersionNode (σ := σ)} {v : Std.U16} {text : Slice Std.U8} (at_n : s.nodes.val[i]? = some n)
    (at_v : out.node_versions.val[i]? = some v) (named : DefinedVersions.nameOf n = some text) (plain : Solid text) : tag own v.val = some (letters text,false) := by
  have stands := (is.nodes s some_).2 i n v at_n at_v
  rw [named] at stands
  exact tag_some loaded is.few plain stands true
end

#print axioms needs_loaded
#print axioms own_loaded
#print axioms explicit_tag
#print axioms node_tag
end LoadedVersions
