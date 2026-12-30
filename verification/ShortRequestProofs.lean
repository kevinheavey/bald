import ShortRequestAgree
import ShortLoaderAgreeProofs

/-! All of `Requests`: what the file asks the loader for is what the command asks for. -/
namespace Short
open SystemLink (View)
open SystemLink.Meaning
open CoreLink (letters ofLetters)
open Relr

variable {x : Inputs} {r : Request} {c : Case} {moves : Bool}

/-- What `settings` tests, apart from the parts that nothing else has to be added to. -/
structure SameSettings (r : Request) (c : Case) : Prop where
  loader : r.shared = true ∨ ∃ s, c.options.interp = some s ∧ r.loader = some (letters s) ∧ (s.toUTF8.push 0).toList.map UInt8.toNat = letters s ++ [0] ∧ 0 ∉ letters s ∧ s ≠ SystemLink.nominalLoader
  soname : c.options.soname.map letters = r.soname
  paths : (if c.options.runpaths.isEmpty || c.options.newTags != true then none else some (letters (":".intercalate c.options.runpaths))) =
      (if r.oldPaths then none else if r.paths = [] then none else some ([58].intercalate r.paths)) ∧
    (if c.options.runpaths.isEmpty || c.options.newTags != false then none else some (letters (":".intercalate c.options.runpaths))) =
      (if r.oldPaths then if r.paths = [] then none else some ([58].intercalate r.paths) else none)
  known : ∀ s ∈ r.settings, s ∈ settings ∨ s.startsWith "max-page-size=" = true ∨ s.startsWith "common-page-size=" = true
  /-- With a dynamic list, the Lean linker binds names as with `-Bsymbolic`, but doesn't tell the loader. -/
  symbolic : (r.shared = true → c.options.symbolic = .all → c.options.exportData = false → c.options.patterns = [] → r.symbolic = true) ∧ (r.shared = false → itselfFirst c.bytes = true → r.symbolic = true)
  now : c.options.now = Agree.last r "now" "lazy"
  lone : c.options.lone = (r.lld != some true && Agree.last r "unique" "nounique")
  flags : r.shared = true → (∀ f ∈ loaderFlags, (c.options.flags1 &&& f.2 == f.2) = r.settings.contains f.1) ∧ (tag c.bytes 0x6ffffffb).getD 0 &&& 0x08000000 = 0
  scripts : (readRules r.script.toList).isSome = true ∧ (readRules r.lists).isSome = true ∧ ¬(r.shared = true ∧ (r.lists ≠ [] ∨ r.shown ≠ []) ∧ r.symbolic = true)

theorem Agree.dynamicSettings_sound (ok : ∀ t ∈ Agree.dynamicSettings r c, t.2 = true) : SameSettings r c := by
  unfold Agree.dynamicSettings at ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ok
  obtain ⟨loader,soname,paths,known,symbolic,now,lone,flags,scripts⟩ := ok
  refine ⟨?_,beq_iff_eq.mp soname,?_,fun s ms => ?_,?_,beq_iff_eq.mp now,beq_iff_eq.mp lone,fun yes => ?_,?_⟩
  · refine (Bool.or_eq_true_iff.mp loader).imp id fun h => ?_
    obtain ⟨s,at_,h⟩ := any_some h
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at h
    exact ⟨s,at_,h.1.1.1,h.1.1.2,fun mem => by rw [List.contains_iff_mem.mpr mem] at h; exact absurd h.1.2 (by simp),h.2⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp paths
    exact ⟨beq_iff_eq.mp a,beq_iff_eq.mp b⟩
  · have := List.all_eq_true.mp known s ms
    simpa [or_assoc] using this
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp symbolic
    refine ⟨fun lib e plain none_ => ?_,fun no first => ?_⟩
    · rw [lib,e,plain,none_] at a; simpa using a
    · rw [no,first] at b; simpa using b
  · rw [yes] at flags
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at flags
    exact flags
  · simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff] at scripts
    refine ⟨scripts.1.1,scripts.1.2,fun ⟨a,b,d⟩ => ?_⟩
    rcases scripts.2 with (no | no) | no
    · rw [a] at no; cases no
    · rw [Bool.or_eq_false_iff] at no
      rcases b with b | b <;> simp_all
    · rw [d] at no; cases no

/-! ## The names of the libraries -/

/-- A name that is left out of a list can be left out before or after its repetitions are. -/
theorem dups_filter {p : Name → Bool} : ∀ (n : Nat) (l : List Name), l.length ≤ n → (l.filter p).eraseDups = l.eraseDups.filter p
  | _, [], _ => by simp
  | 0, _ :: _, le => by simp at le
  | n+1, a :: l, le => by
    have small : (l.filter fun b => !b == a).length ≤ n := Nat.le_trans (List.length_filter_le ..) (by simpa using le)
    have ih := dups_filter (p := p) n _ small
    rw [List.eraseDups_cons,List.filter_cons]
    split
    · rename_i yes
      rw [List.eraseDups_cons,List.filter_cons,ite_eq_left yes,← ih]
      congr 2
      rw [List.filter_filter,List.filter_filter]
      exact List.filter_congr fun b _ => Bool.and_comm ..
    · rename_i no
      rw [List.filter_cons,ite_eq_right no,← ih,List.filter_filter]
      congr 1
      refine List.filter_congr fun b _ => ?_
      by_cases e : b = a
      · subst e; simp [no]
      · simp [e]

theorem once_names : ∀ os : List Object, (os.map (·.needed)).eraseDups = (Agree.once os).map (·.needed)
  | [] => by simp [Agree.once]
  | o :: os => by
    rw [List.map_cons,List.eraseDups_cons,dups_filter _ _ (Nat.le_refl _),once_names os]
    show _ = o.needed :: (((Agree.once os).filter (·.needed != o.needed)).map (·.needed))
    rw [List.filter_map]
    rfl

theorem once_apart : ∀ os : List Object, ((Agree.once os).map (·.needed)).Nodup
  | [] => by simp [Agree.once]
  | o :: os => by
    show (o.needed :: (((Agree.once os).filter (·.needed != o.needed)).map (·.needed))).Nodup
    refine List.nodup_cons.mpr ⟨fun mem => ?_,(once_apart os).sublist (List.filter_sublist.map _)⟩
    obtain ⟨u,mu,same⟩ := List.mem_map.mp mem
    have := (List.mem_filter.mp mu).2
    simp [same] at this

/-- A part of a list that has all of its members is the list, if nothing is there twice. -/
theorem whole_sublist {α : Type} : ∀ {as bs : List α}, as.Sublist bs → bs.Nodup → (∀ b ∈ bs, b ∈ as) → as = bs
  | _, _, .slnil, _, _ => rfl
  | _, _, .cons b sub, apart, all => absurd (sub.subset (all b (List.mem_cons_self ..))) (List.nodup_cons.mp apart).1
  | _, _, .cons_cons a sub, apart, all => by
    obtain ⟨no,apart⟩ := List.nodup_cons.mp apart
    rw [whole_sublist sub apart fun b mb => (List.mem_cons.mp (all b (List.mem_cons_of_mem _ mb))).resolve_left fun e => no (e ▸ mb)]

/-- What `Agree.sameVersions` tests. -/
theorem named_sound (ok : Agree.sameVersions x c = true) : Agree (fun o l => o.needed = letters l.soname ∧ (o.member = false → l.optional = false) ∧
    ∀ n ∈ l.versions, ∃ w ∈ versions o.bytes, w.library = none ∧ w.version = (sysvHash (letters n),letters n)) (Agree.once (libraries x)) c.link.source.libraries.toList := by
  unfold Agree.sameVersions at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  refine Agree.zip_agree (fun o l yes => ?_) (by simpa using ok.1) ok.2
  dsimp only at yes
  unfold Agree.versioned at yes
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at yes
  refine ⟨yes.1.1,fun no => yes.1.2.resolve_left (by simp [no]),fun n mn => ?_⟩
  obtain ⟨w,mw,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes.2 n mn)
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at same
  exact ⟨w,mw,same⟩

theorem Agree.names_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (same : ∀ a b, R a b → f a = g b) : ∀ {as : List α} {bs : List β}, Agree R as bs → as.map f = bs.map g
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons,List.map_cons,same _ _ h,Agree.names_map same t]

/-- The conditions of the detailed description that `Requests` needs besides those of `OrderedCase`. -/
structure DirectedCase (c : Case) : Prop where
  directory : c.directory = true
  manners : c.manners = true
  understood : c.understood = true
  anchored : c.anchored = true

namespace Loaded

theorem bit_of {n k : Nat} : n &&& 2^k ≠ 0 ↔ n &&& 2^k = 2^k := by
  have all : n &&& 2^k = if n.testBit k then 2^k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases e : k = i
    · subst e; cases h : n.testBit k <;> simp
    · cases h : n.testBit k <;> simp [e]
  have pos : (2:Nat)^k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)
  rw [all]
  split
  · simp
  · simp [pos.symm]

/-- The flags for the file as a whole. -/
theorem flags_ (h : Loaded c moves) (manners : c.manners = true) (understood : c.understood = true) (anchored : c.anchored = true) (tagged : tags c.bytes ≠ [])
    (shared : c.shared = r.shared) (s : SameSettings r c) :
    (itselfFirst c.bytes = true → r.symbolic = true) ∧ (eager c.bytes = true ↔ (r.settings.filter fun s => s == "now" || s == "lazy").getLast? = some "now") ∧
    (tag c.bytes 0x6ffffdf4).getD 0 = (if r.lld ≠ some true ∧ (r.settings.filter fun s => s == "unique" || s == "nounique").getLast? = some "unique" then 1 else 0) ∧
    (r.shared = true → (∀ f ∈ loaderFlags, (tag c.bytes 0x6ffffffb).getD 0 &&& f.2 ≠ 0 ↔ f.1 ∈ r.settings) ∧ (tag c.bytes 0x6ffffffb).getD 0 &&& 0x08000000 = 0 ∧
      ((∃ e ∈ entries c.bytes, e.kind = 18) → (tag c.bytes 30).getD 0 &&& 16 = 16)) := by
  have some_ : c.view.tags.isEmpty = false := by rw [(linked_tags h.read).1]; simpa using tagged
  unfold Case.manners at manners
  simp only [some_,Bool.false_or,Bool.and_eq_true,linked_tag h.read] at manners
  obtain ⟨⟨⟨⟨now,_⟩,bits⟩,_⟩,first⟩ := manners
  refine ⟨fun yes => ?_,?_,?_,fun lib => ⟨fun f mf => ?_,(s.flags lib).2,fun ⟨e,me,kind⟩ => ?_⟩⟩
  · cases lib : r.shared with
    | false => exact s.symbolic.2 lib yes
    | true =>
      rw [shared,lib] at first
      unfold itselfFirst at yes
      simp only [Bool.not_true,Bool.false_or] at first
      rw [yes] at first
      simp only [Bool.true_eq,beq_iff_eq,Bool.and_eq_true] at first
      exact s.symbolic.1 lib first.1.1 (by simpa using first.1.2) (List.isEmpty_iff.mp first.2)
  · rw [← linked_eager h.read,← beq_iff_eq.mp now,s.now]
    unfold Agree.last
    exact beq_iff_eq
  · unfold Case.understood at understood
    simp only [some_,Bool.false_or,Bool.and_eq_true,linked_tag h.read,beq_iff_eq] at understood
    rw [understood.1,s.lone]
    unfold Agree.last
    by_cases a : r.lld = some true
    · simp [a]
    · simp [a]
  · have same := (s.flags lib).1 f mf
    rw [shared,lib] at bits
    have there := List.all_eq_true.mp bits f.2 (by
      simp only [loaderFlags,List.mem_cons,List.not_mem_nil,or_false] at mf
      rcases mf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have power : ∃ k, f.2 = 2^k := by
      simp only [loaderFlags,List.mem_cons,List.not_mem_nil,or_false] at mf
      refine ⟨f.2.log2,?_⟩
      rcases mf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨k,e⟩ := power
    have there := beq_iff_eq.mp there
    rw [e] at same there ⊢
    rw [bit_of,← beq_iff_eq,there,same,List.contains_iff_mem]
  · unfold Case.anchored at anchored
    rw [shared,lib] at anchored
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,bne_iff_ne,List.all_eq_true,linked_tag h.read] at anchored
    rcases anchored with flag | none_
    · exact (bit_of (k := 4)).mp flag
    · obtain ⟨u,mu,rfl⟩ := h.entry_of me
      refine absurd ?_ (none_ u mu)
      rw [(linked_reads h.read).machine,show u.code = 18 from kind]
      rfl

/-- The conditions on the dynamic section, without those for a program that has none. -/
theorem directed (h : Loaded c moves) (ok : c.directory = true) (tagged : tags c.bytes ≠ []) :
    c.link.source.loads (c.strings 1) = true ∧ c.strings 14 = (c.options.soname.map letters).toList.map some ∧
      c.strings 15 = (if c.options.runpaths.isEmpty || c.options.newTags != false then none else some (letters (":".intercalate c.options.runpaths))).toList.map some ∧
      c.strings 29 = (if c.options.runpaths.isEmpty || c.options.newTags != true then none else some (letters (":".intercalate c.options.runpaths))).toList.map some := by
  have some_ : c.view.tags.isEmpty = false := by rw [(linked_tags h.read).1]; simpa using tagged
  unfold Case.directory at ok
  simp only [Bool.and_eq_true] at ok
  have ok := ok.2
  rw [some_,Bool.and_false,Bool.false_or] at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨loads,name⟩,old⟩,new⟩,_⟩ := ok
  refine ⟨loads,?_,?_,?_⟩
  · rw [name]; cases c.options.soname <;> rfl
  · rw [old]; split <;> rfl
  · rw [new]; split <;> rfl

/-- DT_SONAME, DT_RUNPATH and DT_RPATH. -/
theorem named (h : Loaded c moves) (ok : c.directory = true) (tagged : tags c.bytes ≠ []) (s : SameSettings r c) :
    (tag c.bytes 14).map (string c.bytes) = r.soname ∧ let paths := if r.paths = [] then none else some ([58].intercalate r.paths)
      (tag c.bytes 29).map (string c.bytes) = (if r.oldPaths then none else paths) ∧ (tag c.bytes 15).map (string c.bytes) = if r.oldPaths then paths else none := by
  obtain ⟨_,name,old,new⟩ := h.directed ok tagged
  exact ⟨(h.string_read name).trans s.soname,(h.string_read new).trans s.paths.1,(h.string_read old).trans s.paths.2⟩

/-- The path of the loader, as the command has it. -/
theorem loader_ (h : Loaded c moves) (ok : c.directory = true) (headers_ : c.headers = true) (loaded : c.loaded = true) (shared : c.shared = r.shared) (s : SameSettings r c) :
    r.shared = true ∨ ∃ g ∈ (headers c.bytes).find? (·.kind == 3), some (text c.bytes g.offset) = r.loader ∧ g.stored = (text c.bytes g.offset).length+1 := by
  rcases s.loader with lib | ⟨p,interp,name,same,whole,real⟩
  · exact .inl lib
  cases lib : r.shared with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    have there : c.view.interp.isSome = true := by
      unfold Case.loaded at loaded
      rw [shared,lib] at loaded
      simpa using loaded
    unfold Case.directory at ok
    simp only [Bool.and_eq_true] at ok
    have ok := ok.1.1.2
    have none_ : c.view.interp.isNone = false := by simpa using there
    have other : (c.options.interp == some SystemLink.nominalLoader) = false := by rw [interp]; simpa using real
    rw [none_,other,interp] at ok
    simp only [Bool.false_and,Bool.or_false,beq_iff_eq,Option.map_some] at ok
    rw [same] at ok
    have heads : ∀ g ∈ headers c.bytes, g.kind = 3 → g.stored = 0 ∨ g.offset+g.stored ≤ c.bytes.size := by
      intro g mem kind
      unfold Case.headers at headers_
      simp only [Bool.and_eq_true] at headers_
      have r := linked_reads h.read
      have each := List.all_eq_true.mp headers_.2 (g.segment,g.flags,g.align) (by rw [r.access]; exact List.mem_map_of_mem mem)
      simp only [Header.segment,Bool.and_eq_true] at each
      have near := each.1.1.1.1.1.2
      by_cases zero : g.stored = 0
      · exact .inl zero
      · have near : c.view.offset c.bytes g.address g.stored = some g.offset := show c.near g.address g.stored = _ by simpa [kind,zero] using near
        obtain ⟨l,ml,_,_,high,_,at_⟩ := offset_header r near
        have fits := (h.mappable.fits l ml).2.2.1
        omega
    obtain ⟨g,found,read,size⟩ := h.loader heads whole ok
    exact ⟨g,found,by rw [read,name],by rw [read]; exact size⟩

/-- PT_PHDR says where the program headers are, and a program that moves has one. -/
theorem located_ (h : Loaded c moves) (headers_ : c.headers = true) (loaded : c.loaded = true) (shared : c.shared = r.shared) :
    r.shared = true ∨ (∀ g ∈ headers c.bytes, g.kind = 6 → stored c.bytes g.address = num c.bytes 32 8) ∧ (num c.bytes 16 2 = 3 → ∃ g ∈ headers c.bytes, g.kind = 6) := by
  cases lib : r.shared with
  | true => exact .inl rfl
  | false =>
    have ok := headers_
    have reads := linked_reads h.read
    unfold Case.headers at ok
    simp only [Bool.and_eq_true] at ok
    refine .inr ⟨fun g mem kind => h.located headers_ g mem kind fun zero => ?_,fun three => ?_⟩
    · have each := List.all_eq_true.mp ok.2 (g.segment,g.flags,g.align) (by rw [reads.access]; exact List.mem_map_of_mem mem)
      simp only [Header.segment,Bool.and_eq_true] at each
      have place := each.1.1.1.2
      simp only [kind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,zero,num_eq] at place
      have count : 0 < num c.bytes 56 2 := by
        unfold headers at mem
        obtain ⟨i,mi,_⟩ := List.mem_map.mp mem
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.mem_range.mp mi)
      omega
    · have phdr := ok.1.2
      have there : c.view.interp.isNone = false := by
        unfold Case.loaded at loaded
        rw [shared,lib] at loaded
        simpa using loaded
      rw [shared,lib,there,reads.kind,three] at phdr
      simp only [Bool.false_or,show ((3:Nat) == 2) = false by decide,List.any_eq_true,beq_iff_eq] at phdr
      obtain ⟨t,mt,kind⟩ := phdr
      rw [reads.segments] at mt
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp mt
      exact ⟨g,mg,kind⟩

/-- DT_NEEDED has the libraries of the link in the order of the command. `took` says that the inputs are those that the file asks for (`taken`). -/
theorem needed_ (h : Loaded c moves) (ok : c.directory = true) (tagged : tags c.bytes ≠ []) (same : Agree.sameVersions x c = true)
    (took : ∀ o ∈ libraries x, o.member = true → o.needed ∈ neededNames c.bytes) : neededNames c.bytes = ((libraries x).map (·.needed)).eraseDups := by
  have pairs := named_sound same
  obtain ⟨sub,all⟩ := h.needed (h.directed ok tagged).1
  dsimp only at sub all
  have names : (Agree.once (libraries x)).map (·.needed) = c.link.source.libraries.toList.map fun l => letters l.soname := Agree.names_map (fun _ _ h => h.1) pairs
  have listed : (List.range c.link.source.libraries.size).map (fun l => letters c.link.source.libraries[l]!.soname) = c.link.source.libraries.toList.map fun l => letters l.soname := by
    apply List.ext_getElem (by simp)
    intro i a b
    simp only [List.length_map,List.length_range] at a
    simp [getElem!_pos c.link.source.libraries i a]
  rw [once_names,names]
  rw [listed] at sub
  refine whole_sublist sub (names ▸ once_apart _) fun n mem => ?_
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp mem
  obtain ⟨o,mo,name,firm,_⟩ := pairs.mem_right ml
  cases optional : o.member with
  | true => rw [← name]; exact took o (Agree.once_sub mo) optional
  | false =>
    obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ml)
    have := all i lt (.inr (by rw [getElem!_pos _ i lt]; exact firm optional))
    rwa [getElem!_pos _ i lt] at this

/-- A hash table only leads to rows of the table of names. -/
theorem table_small (h : Loaded c moves) (ok : c.hashed = true) (tagged : tags c.bytes ≠ []) (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true) :
    ∀ t ∈ tables c.bytes, ∀ n, ∀ i ∈ t n, i < c.places.count := by
  have empty : tag c.bytes 4 = none → tag c.bytes 0x6ffffef5 = none → tables c.bytes = [] := fun a b => by unfold tables; rw [a,b]; rfl
  have some_ : c.view.tags.isEmpty = false := by rw [(linked_tags h.read).1]; simpa using tagged
  unfold Case.hashed at ok
  rw [some_,Bool.false_or] at ok
  rcases Bool.or_eq_true_iff.mp ok with none_ | ok
  · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,linked_tag h.read] at none_
    rw [empty none_.1.2 none_.2]
    intro t mem; cases mem
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with none_ | ok
  · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,linked_tag h.read] at none_
    rw [empty none_.1.2 none_.2]
    intro t mem; cases mem
  cases made : Dynamic.HashIndex.decodeCounted c.bytes c.view.segments c.view.tags c.places.count with
  | error e => rw [made] at ok; cases ok
  | ok all =>
    rw [made] at ok
    simp only [Bool.and_eq_true,List.all_eq_true] at ok
    have valid := ok.2
    obtain ⟨_,size,_,sysv,gnu⟩ := decoded made
    simp only [linked_tag h.read] at sysv gnu
    have named : ∀ i < c.places.count, (((List.range c.places.count).map (c.view.symbol c.bytes)).map fun s => (s.map View.Symbol.name).getD [])[i]? = some (nameRow c.bytes i).name := by
      intro i lt
      obtain ⟨s,at_⟩ := Option.isSome_iff_exists.mp (readable i lt)
      have := linked_symbol h.mappable h.read at_
      have name : s.name = (nameRow c.bytes i).name := by
        cases tag6 : tag c.bytes 0x6ffffff0 with
        | none => exact (this.2 tag6).1
        | some _ => obtain ⟨_,row⟩ := this.1 (by rw [tag6]; rfl); exact row.name
      simp [lt,at_,name]
    intro u mem n i there
    unfold tables at mem
    rcases List.mem_append.mp mem with mem | mem <;> simp only [Option.mem_toList,Option.map_eq_some_iff] at mem <;> obtain ⟨p,at_,rfl⟩ := mem
    · obtain ⟨t,mem,read⟩ := gnu p at_
      have g := gnu_table h.mappable (linked_reads h.read) read
      have bound : t.limit ≤ c.places.count := by
        unfold Dynamic.HashIndex.Table.limit
        rcases g.chains with ⟨_,first,none_⟩ | ⟨_,le,all⟩
        · rw [first,none_]; simp
        · rw [all]; simp; omega
      have small : t.chains.size ≤ c.bytes.size := by unfold Dynamic.HashIndex.Table.limit at bound; omega
      exact Nat.lt_of_lt_of_le ((gnu_rows g (valid t mem) named small n i).mp there).2.1 bound
    · obtain ⟨t,mem,read,last⟩ := sysv p at_
      have g := sysv_table h.mappable (linked_reads h.read) read
      have count : numberAt c.bytes (p+4) 4 = c.places.count := by
        rw [← last]
        unfold Dynamic.HashIndex.Table.limit
        have := g.sizes.2
        rw [g.first,g.chains]; simp; omega
      have := ((sysv_rows g (valid t mem) (by rw [count]; exact named) n i).mp there).2.1
      omega

/-- Each number of a version stands for one. -/
theorem numbered_ (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) : ((versions c.bytes).map (·.number)).Nodup ∧
    ∀ i, (∃ e ∈ entries c.bytes, e.symbol = i) ∨ (∃ t ∈ tables c.bytes, ∃ n, i ∈ t n) → (nameRow c.bytes i).number < 2 ∨ (nameRow c.bytes i).version ≠ none := by
  refine ⟨t.once,fun i why => ?_⟩
  have small : i < c.places.count := by
    rcases why with ⟨e,me,rfl⟩ | ⟨u,mu,n,mem⟩
    · by_cases zero : e.symbol = 0
      · rw [zero]; exact Nat.pos_of_ne_zero t.count
      · exact h.rows_inside o.answerable e me zero
    · exact h.table_small o.hashed t.tagged (t.readable o.loaded o.requests) u mu n i mem
  cases tag6 : tag c.bytes 0x6ffffff0 with
  | none =>
    obtain ⟨s,at_⟩ := Option.isSome_iff_exists.mp (t.readable o.loaded o.requests i small)
    have := (linked_symbol h.mappable h.read at_).2 tag6
    exact .inl (by rw [this.2.2.2.1]; decide)
  | some a =>
    have ok := o.versioned
    unfold Case.versioned at ok
    simp only [Bool.and_eq_true,linked_tag h.read,tag6,Option.all_some] at ok
    obtain ⟨w,at_,row⟩ := any_some (List.all_eq_true.mp ok.1.1.1.2 i (List.mem_range.mpr small))
    have word := h.number_at at_
    have number : (nameRow c.bytes i).number = w % 2^15 := by
      unfold nameRow
      simp only [tag6,Option.elim,word]
    by_cases low : (nameRow c.bytes i).number < 2
    · exact .inl low
    refine .inr ?_
    have same := linked_versions h.mappable h.read t.close
    have found : ∃ v ∈ versions c.bytes, v.number = (nameRow c.bytes i).number := by
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at row
      rcases row with (row | ⟨row,_⟩) | ⟨row,_⟩
      · exact absurd (show (nameRow c.bytes i).number < 2 by rw [number]; omega) low
      · obtain ⟨⟨lib,name⟩,hit⟩ := Option.isSome_iff_exists.mp row
        have mem := lookup_mem hit
        obtain ⟨a,ma,q,mq,num_,_⟩ := (same.needed _ _ _).mp mem
        have tiny := t.low _ mem
        refine ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ma,List.mem_map.mpr ⟨q,mq,rfl⟩⟩),?_⟩
        dsimp only at tiny ⊢
        rw [number]; omega
      · obtain ⟨name,hit⟩ := Option.isSome_iff_exists.mp row
        obtain ⟨a,ma,_,num_,_⟩ := (same.own _ _).mp (lookup_mem hit)
        refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨a,ma,rfl⟩),?_⟩
        dsimp only
        rw [number]; omega
    obtain ⟨v,mv,eq⟩ := found
    rw [row_version t.once mv eq.symm (by omega)]
    simp

/-- A version that the file needs is one of a library of the command, unless the file can do without it. -/
theorem versions_ (h : Loaded c moves) (ok : c.versioned = true) (t : PlainTables c) (same : Agree.sameVersions x c = true) : ∀ v ∈ versions c.bytes, ∀ lib ∈ v.library,
    v.flags &&& 2 = 2 ∨ ∃ o ∈ libraries x, o.needed = lib ∧ ∃ w ∈ versions o.bytes, w.library = none ∧ w.version = v.version := by
  intro v mv lib from_
  have hashes := linked_versions h.mappable h.read t.close
  have hash : v.version.1 = sysvHash v.version.2 := by
    unfold versions at mv
    rcases List.mem_append.mp mv with mv | mv
    · obtain ⟨a,ma,mv⟩ := List.mem_flatMap.mp mv
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
      exact (hashes.hashed a ma).2 q mq
    · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mv
      cases from_
  rcases (h.version_libraries ok t.close v mv lib from_).2 with ⟨u,mu,_,number,flag⟩ | ⟨l,ml,name,n,mn,text⟩
  · have twin : u = v := by
      have a := find_number t.once mu
      have b := find_number t.once mv
      rw [number] at a
      exact Option.some.inj (a.symm.trans b)
    exact .inl (twin ▸ flag)
  · obtain ⟨o,mo,called,_,all⟩ := (named_sound same).mem_right (Array.mem_toList_iff.mpr ml)
    obtain ⟨w,mw,own,version⟩ := all n mn
    exact .inr ⟨o,Agree.once_sub mo,called.trans name,w,mw,own,by rw [version,text]; exact Prod.ext hash.symm rfl⟩

/-- **What the file asks for is what the command asks for**: all of `Requests`. The linker's decisions `w` about optional names are given, and `optional` and `cleared` say that they are allowed. -/
theorem requests_ (h : Loaded c moves) (o : OrderedCase c) (d : DirectedCase c) (t : PlainTables c) {o' : SystemLink.Options} (options : Completed c o')
    {inputs : List SystemLink.Input} {fate : SystemLink.Fate} {index : Std.HashMap String Nat} (settled : SystemLink.settleNames o' inputs = .ok (fate,index))
    (source : c.link.source = fate.link.source) (strict : c.options.tolerant = false ∧ c.options.ignored = []) (apart : c.separated x (lookups x r) = true)
    {first : SystemLink.Resolved} {script : Option SystemLink.Scripted.Source} (resolved : SystemLink.resolve o' (SystemLink.supplied o' inputs) = .ok (first,script))
    (same : SameLink x r c first.files) (s : SameSettings r c) (libraries_ : Agree.sameVersions x c = true)
    (took : ∀ o ∈ libraries x, o.member = true → o.needed ∈ neededNames c.bytes) {w : Decisions}
    (optional : ∀ n ∈ w.unasked, (ownDefinition x n).isSome = true ∨ Optional x r n)
    (cleared : ∀ s ∈ w.cleared, ∃ q ∈ (objects x)[s.1]!.relocs[s.2.1]![s.2.2]?, Optional x r (objects x)[s.1]!.symbols[q.symbol]!.name ∧ ∃ f ∈ formula q.kind, f.1 = .plain ∨ f.1 = .relative) :
    Requests x r c.bytes w where
  loader := h.loader_ d.directory o.headers o.loaded same.shared s
  located := h.located_ o.headers o.loaded same.shared
  needed := h.needed_ d.directory t.tagged libraries_ took
  named := h.named d.directory t.tagged s
  names := h.names_settled o t options settled source strict apart resolved same
  records := h.records o.versioned t.close
  numbered := h.numbered_ o t
  packed := h.packed o.versioned t.close
  versions := h.versions_ o.versioned t libraries_
  optional := optional
  cleared := cleared
  flags := ⟨s.known,h.flags_ d.manners d.understood d.anchored t.tagged same.shared s⟩
  understood := s.scripts

end Loaded
end Short
