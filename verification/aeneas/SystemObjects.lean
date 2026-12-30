import SystemNames
import SystemLinkAccepted

/-! What `SystemNames` assumes of an object follows from what the two readers make of its bytes. This is for names without a symbol version, and for links without --wrap. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open SystemLink (Entered Location)
open bald_input_types (ObjectFile)
open Relr.Elf.Objects (FileInfo)
open LinkObjects (key)
variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]

/-- One object that Bald parsed as `u` and walks over as `v`, and that the Lean linker reads as `o`. The tables of the file are `f`. -/
structure ReadBoth (v : ObjectFile (σ := σ)) (u : BaldStage.Parsed τ) (b : ByteArray) (f : FileInfo) (o : SystemLink.ObjectFile) (mask : Option (Slice Bool)) (leaves : Bool)
    (lost : Std.HashSet Nat) : Prop where
  carried : Carried v u.file
  flags : v.sections.val.map (·.sh_flags) = u.file.sections.val.map (·.sh_flags)
  reads : BaldStage.ReadsTables u b f
  read : ∃ path, SystemLink.ObjectFile.read path b = .ok o
  x86 : o.machine = .x86
  few : f.symbols.size ≤ 2^32 ∧ f.sections.size ≤ 2^32
  /-- Local symbols come first, and the first one is empty. -/
  ordered : LinkObjects.orderedBindings f = true
  /-- No global name has a symbol version, which starts with `@`. -/
  unversioned : ∀ i, i < o.symbols.size → o.symbols[i]!.binding ≠ 0 → o.symbols[i]!.name.splitOn "@" = [o.symbols[i]!.name]
  /-- A long section number is not zero. -/
  long : ∀ (i : Nat) x (k : Std.U32), v.symbols.val[i]? = some x → x.st_shndx.val = 0xffff → v.shndx_ext.val[i]? = some k → k.val ≠ 0
  /-- Bald notes if a file has a section with SHF_EXCLUDE, but not for the sections of split debug information. No global name may be in one of those. -/
  excluded : leaves = false → ∀ (i : Nat) s, f.symbols[i]? = some s → s.binding ≠ 0 → ∀ c, f.sections[s.sect]? = some c → c.flags &&& 0x80000000 = 0
  /-- Both linkers dropped the same sections. -/
  masked : ∀ sec < f.sections.size, lost.contains sec = mask.any (·.val.getD sec false)

variable {v : ObjectFile (σ := σ)} {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo} {o : SystemLink.ObjectFile} {mask : Option (Slice Bool)} {leaves : Bool}
  {lost : Std.HashSet Nat}

private theorem bit31 (n : Nat) : (n &&& 0x80000000 != 0) = n.testBit 31 := by
  rw [show (0x80000000:Nat) = 2^31 from rfl,Nat.and_two_pow]
  cases n.testBit 31 <;> rfl

private theorem placed_undefined (n : Nat) : Short.placed n = .undefined ↔ n = 0 := by
  unfold Short.placed
  by_cases h : n = 0
  · simp [h]
  · rw [ite_eq_right (by simpa using h)]
    repeat' split
    all_goals simp [h]

private theorem placed_common (n : Nat) : Short.placed n = .common ↔ n = 0x10000fff2 ∨ n = 0x10000ff02 := by
  unfold Short.placed
  by_cases h : n = 0
  · simp [h]
  by_cases a : n = 0x10000fff1
  · simp [a]
  by_cases c : n = 0x10000fff2 ∨ n = 0x10000ff02
  · rw [ite_eq_right (by simpa using h),ite_eq_right (by simpa using a),ite_eq_left (by simpa using c)]; simp [c]
  · rw [ite_eq_right (by simpa using h),ite_eq_right (by simpa using a),ite_eq_right (by simpa using c)]; simp [c]

private theorem placed_low {n : Nat} (lt : n < 0x100000000) : Short.placed n = .undefined ∨ Short.placed n = .inside n := by
  unfold Short.placed
  by_cases h : n = 0
  · exact .inl (by simp [h])
  · refine .inr ?_
    rw [ite_eq_right (by simpa using h),ite_eq_right (by simp; omega),ite_eq_right (by simp; omega)]

theorem ReadBoth.retained (h : ReadBoth v u b f o mask leaves lost) : SystemLink.Reader.Retained o.path b o f := by
  obtain ⟨path,read⟩ := h.read
  have r := SystemLink.Reader.retained read h.x86 h.reads.read
  exact r.reads.path ▸ r

theorem ReadBoth.names (h : ReadBoth v u b f o mask leaves lost) : SystemLink.Accepted.Names b o f := by
  obtain ⟨_,read⟩ := h.read
  exact SystemLink.Accepted.names read h.x86 h.reads.read

/-- **Both linkers have the same symbols of this object**, and leave out the same definitions. -/
theorem ReadBoth.same (h : ReadBoth v u b f o mask leaves lost) : SameObject v mask leaves o lost := by
  have r := h.retained
  have count : f.symbols.size = v.symbols.val.length := by
    have := h.reads.symbols.1
    rw [h.carried.symbols,List.length_map] at this
    exact this.symm
  refine ⟨r.decoded.count.trans count,fun i x at_ pos bound => ?_⟩
  have lt : i < f.symbols.size := count ▸ (List.getElem?_eq_some_iff.mp at_).1
  have here : f.symbols[i]? = some f.symbols[i] := Array.getElem?_eq_getElem lt
  generalize f.symbols[i] = s at here
  obtain ⟨x',there,same⟩ := reading h.reads h.carried here
  cases Option.some.inj (there.symm.trans at_)
  obtain ⟨_,bind,_,loc,value,size⟩ := r.decoded.symbols i s here pos
  have glob : s.binding ≠ 0 := bind ▸ bound
  have info : s.binding = x.st_info.val / 16 := by rw [show x.st_info.val = s.info from same.info]; rfl
  have where_ := placed h.carried at_ same
  -- A number of a section is less than 2^32, and the reserved ones are above.
  have none_ : s.sect = 0 ↔ x.st_shndx.val = 0 := by
    rcases where_ with ⟨wide,k,ext,sect⟩ | ⟨high,_,_,sect⟩ | ⟨low,sect⟩
    · have := h.long i x k at_ wide ext; omega
    · unfold LinkIndex.inputLargeCommon at sect; omega
    · omega
  have shared : (s.sect = 0x10000fff2 ∨ s.sect = 0x10000ff02) ↔ x.st_shndx.val = 0xfff2 := by
    rcases where_ with ⟨wide,k,ext,sect⟩ | ⟨high,_,no,sect⟩ | ⟨low,sect⟩
    · have := k.hBounds; have : k.val < 2^32 := by scalar_tac
      omega
    · unfold LinkIndex.inputLargeCommon at sect; omega
    · omega
  refine ⟨bind.trans info,size.trans same.size.symm,value.trans same.value.symm,by rw [loc,placed_undefined]; exact none_,by rw [loc,placed_common]; exact shared,fun defined => ?_⟩
  have flag {sec : Nat} (inside : sec < f.sections.size) : ∃ c, f.sections[sec]? = some c ∧ (o.sections[sec]!.flags &&& 0x80000000 != 0) = c.flags.testBit 31 ∧
      ((v.sections.val[sec]?).any fun h => h.sh_flags.val.testBit 31) = c.flags.testBit 31 := by
    refine ⟨_,Array.getElem?_eq_getElem inside,by rw [h.names.marks sec _ (Array.getElem?_eq_getElem inside),bit31],?_⟩
    have row := h.reads.sections
    have len : u.file.sections.val.length = f.sections.toList.length := row.length_eq
    have ulen : sec < u.file.sections.val.length := by rw [len]; simpa using inside
    have one := (List.forall₂_iff_get.mp row).2 sec ulen (by simpa using inside)
    have eq := congrArg (·[sec]?) h.flags
    simp only [List.getElem?_map,List.getElem?_eq_getElem ulen,Option.map_some,Option.map_eq_some_iff] at eq
    obtain ⟨x,hx,ex⟩ := eq
    rw [hx,Option.any_some,ex,show (u.file.sections.val[sec]).sh_flags.val = f.sections[sec].flags from one.flags]
  -- The section of a symbol in one, for both.
  have there {sec : Nat} (inside : sec < f.sections.size) (sect : s.sect = sec) (mine : sectionOf v i = some sec) :
      (lost.contains sec || o.sections[sec]!.flags &&& 0x80000000 != 0) = bald_resolve_walk.lost v mask leaves i := by
    obtain ⟨c,at_c,sys,bald⟩ := flag inside
    unfold bald_resolve_walk.lost
    rw [mine,Option.any_some,bald,sys,h.masked sec inside]
    cases l : leaves with
    | true => simp [Bool.or_comm]
    | false =>
      have := h.excluded l i s here glob c (sect ▸ at_c)
      have clear : c.flags.testBit 31 = false := by rw [← bit31]; simp [this]
      simp [clear]
  unfold SystemLink.ObjectFile.loses
  cases at_loc : o.symbols[i]!.location with
  | undefined => exact absurd at_loc defined
  | inside k =>
    dsimp only
    have inside := h.names.inside i k (by rw [r.decoded.count]; exact lt) at_loc
    obtain ⟨rfl,_⟩ := SystemLink.Accepted.placed_inside (loc.symm.trans at_loc)
    refine there inside rfl ?_
    unfold sectionOf
    simp only [at_,Option.bind_eq_bind,Option.bind_some]
    have := h.few.2
    rcases where_ with ⟨wide,k,ext,sect⟩ | ⟨high,_,no,sect⟩ | ⟨low,sect⟩
    · rw [ite_eq_left wide,ext,sect]; rfl
    · unfold LinkIndex.inputLargeCommon at sect; omega
    · have : s.sect ≠ 0 := by assumption
      rw [ite_eq_right (by omega),ite_eq_right (by omega),sect]
  | common | absolute =>
    dsimp only
    have big : 0x100000000 ≤ s.sect := by
      by_contra small
      rcases placed_low (Nat.lt_of_not_le small) with e | e <;> rw [loc,e] at at_loc <;> cases at_loc
    have : sectionOf v i = none := by
      unfold sectionOf
      simp only [at_,Option.bind_eq_bind,Option.bind_some]
      rcases where_ with ⟨wide,k,ext,sect⟩ | ⟨high,narrow,no,sect⟩ | ⟨low,sect⟩
      · have := k.hBounds; have : k.val < 2^32 := by scalar_tac
        omega
      · rw [ite_eq_right narrow,ite_eq_left (.inr high)]
      · omega
    simp [bald_resolve_walk.lost,this]

/-! ## All objects -/

variable {inputs : Inputs (σ := σ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat} {es : List Entered} {entry : Nat → Nat}

/-- **The objects of a link.** File `a` of Bald is the file `entry a` of those that the Lean linker loaded, and `infos a` has its tables. -/
structure ReadAll (τ : Type) [bald_output_apply_types.Foreign τ] (inputs : Inputs (σ := σ)) (on : Contents) (infos : Nat → FileInfo) (es : List Entered) (entry : Nat → Nat) : Prop where
  few : inputs.files.val.length ≤ 2^32
  object : ∀ (a : Nat) v, inputs.files.val[a]? = some v → ∃ (u : BaldStage.Parsed τ) (b : ByteArray) (o tidy : SystemLink.ObjectFile) (lost : Std.HashSet Nat),
    es[entry a]? = some (.object o tidy lost) ∧ ReadBoth v u b (infos a) o (maskOf inputs a) (on.leaves a) lost
  once : ∀ a b, a < inputs.files.val.length → b < inputs.files.val.length → entry a = entry b → a = b
  every : ∀ p f tidy lost, es[p]? = some (.object f tidy lost) → ∃ a < inputs.files.val.length, entry a = p

private theorem spelled {n : List Nat} (small : ∀ x ∈ n, x < 256) {m : List Nat} (small' : ∀ x ∈ m, x < 256) : CoreLink.ofLetters n = CoreLink.ofLetters m ↔ n = m :=
  ⟨fun e => by have := congrArg CoreLink.letters e; rwa [CoreLink.letters_exact small,CoreLink.letters_exact small'] at this,fun e => e ▸ rfl⟩

private theorem numbered {A : Type} {q : A → Bool} {g : Nat → Bool} : ∀ {l : List A} {k : Nat}, (∀ (i : Nat) s, l[i]? = some s → q s = g (i+k)) →
    ((l.zipIdx k).filter fun x => q x.1).map (·.2) = (List.range' k l.length).filter g
  | [], _, _ => rfl
  | s::l, k, same => by
    have here := same 0 s rfl
    rw [Nat.zero_add] at here
    have rest := numbered (q := q) (g := g) (l := l) (k := k+1) fun i s at_ => (same (i+1) s at_).trans (congrArg g (by omega))
    rw [List.zipIdx_cons,List.length_cons,List.range'_succ,List.filter_cons,List.filter_cons,here]
    split
    · rw [List.map_cons,rest]
    · exact rest

/-- **So the walk visits the symbols that define or ask for the name in the Lean linker**, and `system_names` holds for every name of the shard. -/
theorem ReadAll.files (h : ReadAll τ inputs on infos es entry) (occurs : Occurs inputs on infos route sh) {p : Place} (here : p ∈ places on inputs.files.val.length) :
    SameFiles inputs on (nameAt on p) (CoreLink.ofLetters (spelling infos on p)) es entry := by
  refine ⟨h.few,fun a v file => ?_,h.once,h.every⟩
  obtain ⟨u,b,o,tidy,lost,at_,both⟩ := h.object a v file
  have r := both.retained
  have count := r.decoded.count
  refine ⟨o,tidy,lost,at_,count ▸ both.few.1,both.same,?_⟩
  have lt := (List.getElem?_eq_some_iff.mp file).1
  rw [occurs.visits here file]
  -- The name at this place.
  have small : ∀ x ∈ spelling infos on p, x < 256 := by
    unfold spelling
    cases s : (infos p.1).symbols[(on.at_ p.1 p.2).symbol.val]? with
    | none => simp
    | some s_ =>
      obtain ⟨c,mc,mine⟩ := List.mem_flatMap.mp here
      have file_ : p.1 = c := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp mine; rfl
      exact occurs.bytes p.1 _ s_ (file_ ▸ List.mem_range.mp mc) s
  generalize spelling infos on p = n at small
  have first : ∀ s, (infos a).symbols[0]? = some s → s.binding = 0 := by
    intro s zero
    have ord := both.ordered
    simp only [LinkObjects.orderedBindings,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ord
    have := ord.2 (0,s) (List.mk_mem_indexed_iff_getElem?.mpr (by simpa using zero))
    have pos := ord.1.1
    simpa [pos] using this
  -- Which symbols have the name, for both.
  have same : ∀ i s, (infos a).symbols[i]? = some s → i ≠ 0 → (s.binding != 0 && key s.name == key n) = o.speaks (CoreLink.ofLetters n) i := by
    intro i s at_ pos
    have li : i < o.symbols.size := count ▸ (Array.getElem?_eq_some_iff.mp at_).1
    obtain ⟨spelt,bind,_⟩ := r.decoded.symbols i s at_ pos
    unfold SystemLink.ObjectFile.speaks
    dsimp only
    rw [bind]
    cases z : s.binding != 0 with
    | false => rfl
    | true =>
      have plain := both.unversioned i li (by rw [bind]; exact bne_iff_ne.mp z)
      have one : SystemLink.definedNames o.symbols[i]!.name = [o.symbols[i]!.name] := by rw [SystemLink.definedNames,plain]
      have two : SystemLink.referenceName o.symbols[i]!.name = o.symbols[i]!.name := by rw [SystemLink.referenceName,SystemLink.splitVersion,plain]
      rw [one,two,Bool.true_and,Bool.true_and]
      have sm := occurs.bytes a i s lt at_
      have keys : (key s.name == key n) = (o.symbols[i]!.name == CoreLink.ofLetters n) := by
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,spelt,spelled sm small]
        exact ⟨LinkObjects.key_unique sm small,fun e => e ▸ rfl⟩
      rw [keys]
      split
      · rfl
      · rw [List.contains_cons,List.contains_nil,Bool.or_false,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact eq_comm
  have split : (List.range' 1 (o.symbols.size-1)).filter (o.speaks (CoreLink.ofLetters n)) = (called (infos a) (key n)).map (·.1) := by
    have swap : (called (infos a) (key n)).map (·.1) = (((infos a).symbols.toList.zipIdx 0).filter fun x => x.1.binding != 0 && key x.1.name == key n).map (·.2) := by
      unfold called List.indexed List.indexedFrom
      rw [List.filter_map,List.map_map]; rfl
    rw [swap,numbered (q := fun s : Relr.Elf.Objects.Symbol => s.binding != 0 && key s.name == key n) (g := fun i => i != 0 && o.speaks (CoreLink.ofLetters n) i) fun i s at_ => ?_,count,Array.length_toList]
    · cases (infos a).symbols.size with
      | zero => rfl
      | succ m =>
        rw [List.range'_succ,List.filter_cons_of_neg (by simp),Nat.add_sub_cancel,Nat.zero_add]
        exact List.filter_congr fun i m => by simp only [List.mem_range'_1] at m; simp [show i ≠ 0 by omega]
    · rw [Array.getElem?_toList] at at_
      by_cases zero : i = 0
      · subst zero; simp [first s at_]
      · rw [Nat.add_zero,same i s at_ zero]; simp [zero]
  rw [split,List.map_map]; rfl

/-- The Lean linker accepts tentative storage only with a power of two as its alignment. -/
theorem ReadAll.powers (h : ReadAll τ inputs on infos es entry) (occurs : Occurs inputs on infos route sh) {p : Place} (here : p ∈ places on inputs.files.val.length) :
    ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k := by
  intro x mem tentative
  have files := h.files occurs here
  rw [by_file] at mem
  obtain ⟨a,ma,mem⟩ := List.mem_flatMap.mp mem
  have lt := List.mem_range.mp ma
  have file := List.getElem?_eq_getElem lt
  obtain ⟨u,b,o,tidy,lost,at_,both⟩ := h.object a _ file
  obtain ⟨o',tidy',lost',at',few,same,seen⟩ := files.object a _ file
  cases Option.some.inj (at_.symm.trans at')
  rw [seen] at mem
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mem
  obtain ⟨mi,speaks⟩ := List.mem_filter.mp mi
  simp only [List.mem_range'_1] at mi
  have li : i < o.symbols.size := by omega
  have bound : o.symbols[i]!.binding ≠ 0 := by
    simp only [SystemLink.ObjectFile.speaks,Bool.and_eq_true,bne_iff_ne] at speaks; exact speaks.1
  obtain ⟨y,at_y⟩ : ∃ y, inputs.files.val[a].symbols.val[i]? = some y := ⟨_,List.getElem?_eq_getElem (same.count ▸ li)⟩
  obtain ⟨_,_,value,_,common,_⟩ := same.symbol i y at_y (by omega) bound
  have sym : (look inputs.files.val[a] (maskOf inputs a) (on.leaves a) a i).sym = y := by simp [look,at_y]
  rw [Visit.tentative,sym] at tentative
  rw [sym]
  have loc := common.mpr (beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ tentative).2)
  obtain ⟨k,eq⟩ := both.names.power i li loc
  refine ⟨k,?_,by rw [← value,eq]⟩
  have := y.st_value.hBounds
  have big : 2^k < 2^64 := by rw [← eq,value]; scalar_tac
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp big

/-- **Every name of a shard has the definition that the Lean linker picks from the same objects**, for every kind of output, in GNU and LLD mode and with --allow-multiple-definition.
Without that option Bald reports a name exactly if two objects define it, or one object twice, which the Lean linker refuses, too. -/
theorem ReadAll.winners (h : ReadAll τ inputs on infos es entry) (occurs : Occurs inputs on infos route sh) (ranked : ∀ nm, Ranked inputs on nm entry)
    {T R : Type} {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {shows : T → Nat → Option (bald_resolve_types.Global (σ := σ))}
    {Inv : T → Option Nat → List Place → Prop} {Does : Place → bald_resolve_types.Global (σ := σ) → bald_resolve_types.Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) {base : CoreLink.Summary SystemLink.Claim} (sorted : SystemLink.Sorted base es) :
    ∃ ids, Heard hears r ids out.2.2.2 ∧ ∀ p ∈ places on inputs.files.val.length, let n := CoreLink.ofLetters (spelling infos on p)
      (nameAt on p ∈ ids ↔ inputs.policy.allow_multiple_def = false ∧ 2 ≤ ((SystemLink.definitions base es n).filter (·.2.claim == .regular false)).length) ∧
      ∀ (c : SystemLink.Choosing) needs, c.History base needs es → c.multiple = inputs.policy.allow_multiple_def →
        (SystemLink.Quiet (SystemLink.definitions base es n) ∨ ∃ f i, c.owner n = (.regular f i,false)) →
        ∃ g ch, shows out.1 (nameAt on p) = some g ∧ Holds g ch ∧ WalkLeaves c entry (c.owner n) ch := by
  obtain ⟨ids,heard,all⟩ := system_names laws steady plain inv empty ran sorted h.few
  exact ⟨ids,heard,fun p here => all p here _ entry (h.files occurs here) (ranked _) (h.powers occurs here)⟩

#print axioms ReadAll.winners
#print axioms ReadBoth.same
#print axioms ReadAll.files
end bald_resolve_walk
