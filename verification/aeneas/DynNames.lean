import DynTables

/-! What the steps of `configure_dynamic_sections` do to the sections: each one keeps the sections from before with their names, and the few that it adds have the names of its
tables. A section whose name isn't one of these stays as it was. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DynNames
open bald_layout_dyn AllPaths
open PayloadSections GotSizes LayoutSeats
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- This section stays as it was. -/
def Still (s t : OutputSection) : Prop := Alike s t ∧ t.sh_type = s.sh_type

theorem Still.same (s : OutputSection) : Still s s := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Still.trans {s t u : OutputSection} (h : Still s t) (g : Still t u) : Still s u :=
  ⟨⟨g.1.1.trans h.1.1,g.1.2.1.trans h.1.2.1,g.1.2.2.1.trans h.1.2.2.1,g.1.2.2.2.trans h.1.2.2.2⟩,g.2.trans h.2⟩

/-- Sections keep their places and names, and at most `n` new ones have names in `l`. Those with other names stay as they were. -/
structure Goes (a b : OutSecs) (n : Nat) (l : List (List Std.U8)) : Prop where
  mode : b.append_descriptions = a.append_descriptions
  names : Names b
  grows : b.secs.val.length ≤ a.secs.val.length + n
  kept : ∀ (k : Nat) s, a.secs.val[k]? = some s → ∃ t, b.secs.val[k]? = some t ∧ t.name = s.name ∧ (s.name.val ∉ l → Still s t)
  new : ∀ (k : Nat) t, a.secs.val.length ≤ k → b.secs.val[k]? = some t → t.name.val ∈ l

theorem Goes.same {a : OutSecs} (names : Names a) (n : Nat) (l) : Goes a a n l :=
  ⟨rfl,names,by omega,fun _ s h => ⟨s,h,rfl,fun _ => .same s⟩,fun k _ h g => absurd (List.getElem?_eq_some_iff.mp g).1 (by omega)⟩

theorem Goes.trans {a b c : OutSecs} {n m : Nat} {l k} (h : Goes a b n l) (g : Goes b c m k) : Goes a c (n+m) (l++k) where
  mode := g.mode.trans h.mode
  names := g.names
  grows := by have := h.grows; have := g.grows; omega
  kept := fun j s f => by
    obtain ⟨t,f',e,x⟩ := h.kept j s f
    obtain ⟨u,f'',e',y⟩ := g.kept j t f'
    exact ⟨u,f'',e'.trans e,fun out => (x fun m => out (List.mem_append_left _ m)).trans (y fun m => out (List.mem_append_right _ (e ▸ m)))⟩
  new := fun j t out f => by
    by_cases i : j < b.secs.val.length
    · have was := List.getElem?_eq_getElem i
      obtain ⟨u,f',e,-⟩ := g.kept j _ was
      obtain rfl : u = t := Option.some.inj (f'.symm.trans f)
      rw [e]; exact List.mem_append_left _ (h.new j _ out was)
    · exact List.mem_append_right _ (g.new j t (by omega) f)

theorem Goes.wide {a b : OutSecs} {n m : Nat} {l k} (h : Goes a b n l) (le : n ≤ m) (sub : ∀ x ∈ l, x ∈ k) : Goes a b m k :=
  ⟨h.mode,h.names,by have := h.grows; omega,fun j s f => (h.kept j s f).imp fun _ x => ⟨x.1,x.2.1,fun out => x.2.2 fun m => out (sub _ m)⟩,fun j t o f => sub _ (h.new j t o f)⟩

/-- A name that no section has stays free, unless it is one of the new ones. -/
theorem Goes.fresh {a b : OutSecs} {n l} (h : Goes a b n l) {m : List Std.U8} (free : Fresh a m) (other : m ∉ l) : Fresh b m := by
  intro k t f e
  by_cases i : k < a.secs.val.length
  · have was := List.getElem?_eq_getElem i
    obtain ⟨u,f',e',-⟩ := h.kept k _ was
    obtain rfl : u = t := Option.some.inj (f'.symm.trans f)
    exact free k _ was (by rw [← e',e])
  · exact other (e ▸ h.new k t (by omega) f)

theorem _root_.PayloadSections.Found.goes {a b : OutSecs} {n f ty k} (h : Found a b n f ty k) : Goes a b 1 [n.val] where
  mode := h.mode
  names := h.names
  grows := h.grows
  kept := fun j s f => by
    obtain ⟨t,f',al⟩ := h.kept j s f
    refine ⟨t,f',al.2.2.1,fun out => ⟨al,(h.types j s t f f').resolve_right fun x => out ?_⟩⟩
    obtain ⟨u,g,e,-⟩ := h.here
    obtain rfl : u = t := Option.some.inj (g.symm.trans (x.1 ▸ f'))
    rw [← al.2.2.1,e]; simp
  new := fun j t out f => by
    have e := h.sole j out (List.getElem?_eq_some_iff.mp f).1
    subst e
    obtain ⟨u,f',e,-⟩ := h.here
    obtain rfl : u = t := Option.some.inj (f'.symm.trans f)
    simp [e]

/-- The section that was found has the name. -/
theorem _root_.PayloadSections.Found.own {a b : OutSecs} {n f ty k} (h : Found a b n f ty k) {x put}
    (run : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut b.secs k = ok (x,put)) {m : List Std.U8} (is : n.val = m) : x.name.val ∈ [m] := by
  obtain ⟨t,f,e,-⟩ := h.here
  obtain rfl := Option.some.inj (f.symm.trans (changed _ _ run).1)
  rw [e,is]; simp

/-- Writing fields other than the name into the section of a table. -/
theorem Goes.write {a b : OutSecs} {n l} (h : Goes a b n l) {k : OutputSectionId} {x put}
    (run : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut b.secs k = ok (x,put)) {y : OutputSection} (same : y.name = x.name) (mine : x.name.val ∈ l) :
    Goes a {b with secs := put y} n l := by
  obtain ⟨there,set_⟩ := changed _ _ run
  have set_ := set_ y
  have at_ (j : Nat) t (f : b.secs.val[j]? = some t) : ∃ u, (put y).val[j]? = some u ∧ u.name = t.name ∧ (t.name.val ∉ l → Still t u) := by
    rw [set_,List.getElem?_set]
    split
    · rename_i e
      subst e
      obtain rfl := Option.some.inj (there.symm.trans f)
      have := (List.getElem?_eq_some_iff.mp f).1
      exact ⟨y,by simp [this],same,fun out => absurd mine out⟩
    · exact ⟨t,f,rfl,fun _ => .same t⟩
  have len : (put y).val.length = b.secs.val.length := by rw [set_,List.length_set]
  refine ⟨h.mode,fun m i b_ => ?_,by show (put y).val.length ≤ _; rw [len]; exact h.grows,fun j s f => ?_,fun j t out f => ?_⟩
  · obtain ⟨s,f,e⟩ := h.names m i b_
    obtain ⟨u,g,e',-⟩ := at_ _ s f
    exact ⟨u,g,e'.trans e⟩
  · obtain ⟨t,f',e,x⟩ := h.kept j s f
    obtain ⟨u,g,e',y'⟩ := at_ _ t f'
    exact ⟨u,g,e'.trans e,fun out => (x out).trans (y' (by rw [e]; exact out))⟩
  · have f : (put y).val[j]? = some t := f
    have i : j < b.secs.val.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp f).1
    obtain ⟨u,g,e,-⟩ := at_ j _ (List.getElem?_eq_getElem i)
    obtain rfl : u = t := Option.some.inj (g.symm.trans f)
    rw [e]; exact h.new j _ out (List.getElem?_eq_getElem i)

theorem _root_.LayoutSeats.Chain.goes {a b : OutSecs} {rows : List Row} (h : Chain a rows b) (names : Names a) : Goes a b rows.length (rows.map (·.called)) := by
  induction h with
  | nil => exact .same names _ _
  | @cons a mid b r rest label named table more ih =>
    have one : Goes a mid 1 [r.called] := {
      mode := table.mode, names := table.names, grows := table.grows
      kept := fun j s f => by
        by_cases e : j = r.id.val
        · subst e
          obtain ⟨t,g,n,-,-,old⟩ := table.here
          exact ⟨t,g,n.trans (old s f).2.2.symm,fun out => absurd (by rw [(old s f).2.2,named]; simp) out⟩
        · obtain ⟨u,g,al,ty⟩ := table.others j s e f
          exact ⟨u,g,al.2.2.1,fun _ => ⟨al,ty⟩⟩
      new := fun j t out f => by
        have e := table.sole j out (List.getElem?_eq_some_iff.mp f).1
        subst e
        obtain ⟨u,g,n,-⟩ := table.here
        obtain rfl : u = t := Option.some.inj (g.symm.trans f)
        simp [n,named] }
    exact (one.trans (ih table.names)).wide (by simp; omega) (by simp)

theorem _root_.LayoutSeats.Makes.goes {a b : OutSecs} {told ids} (h : Makes a b told ids) (names : Names a) : Goes a b told.length (told.map (·.2.1)) := by
  obtain ⟨rows,rfl,-,chain,-⟩ := h
  exact (chain.goes names).wide (by simp) (by intro x m; simpa [Row.told] using m)

/-- What is known of the first step holds in the rest. -/
theorem through {α β : Type} {P : β → Prop} {Q : α → Prop} {m : Result β} {k : β → Result α} (first : Every m P) (rest : ∀ x, P x → Every (k x) Q) : Every (Bind.bind m k) Q :=
  Every.step fun x run => rest x (first x run)

/-- Section `k` has this name. -/
def Named (a : OutSecs) (k : OutputSectionId) (n : List Std.U8) : Prop := ∃ t, a.secs.val[k.val]? = some t ∧ t.name.val = n

theorem Named.later {a b : OutSecs} {k m n l} (h : Named a k m) (g : Goes a b n l) : Named b k m := by
  obtain ⟨s,f,e⟩ := h
  obtain ⟨t,f',e',-⟩ := g.kept _ s f
  exact ⟨t,f',by rw [e',e]⟩

/-- A step that finds one section, or makes it, and then only writes its other fields. -/
theorem step {a mid b : OutSecs} {n f ty k} (h : Found a mid n f ty k) {m : List Std.U8} (g : Goes mid b 0 [m]) (is : n.val = m) : Goes a b 1 [m] ∧ Named b k m := by
  subst is
  exact ⟨(h.goes.trans g).wide (by omega) (by simp),Named.later ⟨_,h.here.choose_spec.1,by rw [h.here.choose_spec.2.1]⟩ g⟩

/-- Two writes of the same section, or of two. -/
theorem twice {a : OutSecs} (names : Names a) {k j : OutputSectionId} {x y z w : OutputSection} {put put2} {l : List (List Std.U8)}
    (one : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut a.secs k = ok (x,put)) (same : y.name = x.name) (mine : x.name.val ∈ l)
    (two : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut (put y) j = ok (z,put2)) (same2 : w.name = z.name) (mine2 : z.name.val ∈ l) :
    Goes a {a with secs := put2 w} 0 l :=
  ((Goes.same names 0 l).write one same mine).write (b := {a with secs := put y}) two same2 mine2

theorem interpreter_id {a : OutSecs} (mode : a.append_descriptions = false) (names : Names a) (room : a.secs.val.length < 2^32) (wanted : Bool) (interp : Str) :
    Every (bald_layout_dyn_init.configure_interpreter a wanted interp) fun out => Goes a out.2 1 [text ".interp"] ∧ ∀ k, out.1 = some k → Named out.2 k (text ".interp") := by
  unfold bald_layout_dyn_init.configure_interpreter
  simp only [allocated,bytes_,bind_ok,uncurry]
  have none_ : Goes a a 1 [text ".interp"] := .same names _ _
  refine Every.either (fun _ => Every.step fun b _ => Every.either (fun _ => Every.value ⟨none_,by simp⟩) fun _ => ?_) fun _ => Every.value ⟨none_,by simp⟩
  refine Every.step fun ⟨k,o⟩ get => ?_
  repeat (fail_if_success refine Every.step (m := alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine Every.step fun ⟨x,put⟩ one => ?_
  repeat (fail_if_success refine Every.step (m := alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine Every.step fun ⟨y,put2⟩ two => Every.step fun z made => Every.value ?_
  have found := plain mode names room _ _ _ (flat _ (by simp) (by simp)) _ get
  have mine := found.own one (m := text ".interp") (by rfl)
  have mine2 : y.name.val ∈ [text ".interp"] := by
    obtain ⟨there,set_⟩ := changed _ _ one
    have now := (changed _ _ two).1
    rw [set_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1] at now
    rw [← Option.some.inj now]; exact mine
  have g := twice found.names (two := two) (one := one) (same := by rfl) (same2 := (generated made).1) (mine := mine) (mine2 := mine2)
  obtain ⟨g,n⟩ := step found g (m := text ".interp") (by rfl)
  exact ⟨g,fun j e => by obtain rfl : k = j := by simpa using e
                         exact n⟩

theorem relative {a : OutSecs} (mode : a.append_descriptions = false) (names : Names a) (room : a.secs.val.length < 2^32) (plan : bald_layout_dyn_sections.DynamicRelocationPlan) :
    Every (bald_layout_dyn_sections.configure_relative_relocations a plan) fun out => Goes a out.2 1 [text ".relr.dyn"] := by
  unfold bald_layout_dyn_sections.configure_relative_relocations
  cases plan.relr_size with
  | none => exact Every.value (.same names _ _)
  | some size =>
    simp only [allocated,bytes_,bind_ok,uncurry]
    refine Every.step fun ty _ => Every.step fun _ _ => Every.step fun b _ => Every.step fun ⟨o,k⟩ get => Every.step fun ⟨x,put⟩ one => Every.step fun _ _ => Every.step fun z made => Every.value ?_
    have found : Found a o (Array.to_slice (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,114#u8,46#u8,100#u8,121#u8,110#u8])) 2#u64 ty k := by
      cases b
      · obtain ⟨⟨k',o'⟩,run,e⟩ := ParseRun.bind_ok.1 get
        cases ParseRun.same e
        exact payload mode names room _ _ _ (flat _ (by simp) (by simp)) _ run
      · obtain ⟨⟨k',o'⟩,run,e⟩ := ParseRun.bind_ok.1 get
        cases ParseRun.same e
        exact unique names room _ _ _ _ run
    exact (step found ((Goes.same found.names 0 _).write one (generated made).1 (found.own one (by rfl))) (m := text ".relr.dyn") (by rfl)).1

theorem relocations {a : OutSecs} (mode : a.append_descriptions = false) (names : Names a) (room : a.secs.val.length + 1 < 2^32) (plan : bald_layout_dyn_sections.DynamicRelocationPlan) :
    Every (bald_layout_dyn_sections.configure_dynamic_relocations a plan) fun out => Goes a out.2 2 [text ".rela.dyn",text ".rel.dyn",text ".relr.dyn"] := by
  unfold bald_layout_dyn_sections.configure_dynamic_relocations
  simp only [allocated,bytes_,bind_ok,uncurry]
  refine through (P := fun p => Goes a p.1 1 [text ".rela.dyn",text ".rel.dyn"]) ?_ fun ⟨o,k⟩ g => ?_
  · refine Every.either (fun _ => ?_) (fun _ => Every.value (.same names _ _))
    refine Every.step fun rela _ => Every.step fun ⟨n,ty⟩ which => Every.step fun _ _ => Every.step fun ty' _ => Every.step fun ⟨i,m⟩ get => Every.step fun ⟨x,put⟩ one => Every.step fun _ _ => Every.step fun size _ =>
      Every.step fun z made => Every.value ?_
    have n_ : n.val = text ".rela.dyn" ∨ n.val = text ".rel.dyn" := by
      cases rela
      · cases ParseRun.same which; exact .inr rfl
      · cases ParseRun.same which; exact .inl rfl
    have short : n.val.length ≠ 11 ∧ n.val.length ≠ 14 := by rcases n_ with e | e <;> rw [e] <;> decide
    have found := payload mode names (by omega) _ _ _ (flat _ short.1 short.2) _ get
    have := (step found ((Goes.same found.names 0 _).write one (generated made).1 (found.own one rfl)) rfl).1
    exact this.wide (by omega) (by simpa using n_)
  refine Every.step fun ⟨j,p⟩ second => Every.value ?_
  have := relative (g.mode.trans mode) g.names (by have := g.grows; omega) plan _ second
  exact (g.trans this).wide (by omega) (by simp)

/-- The lazy path of a descriptor is behind the PLT, and its words are in `.got.plt`. -/
theorem descriptors {a : OutSecs} (names : Names a) (got : bald_got_types.GotTable) (binding : bald_tlsdesc.Binding) (arch : bald_elf_types.Arch) {l : List (List Std.U8)}
    (own : ∀ n plt, binding = .Lazy n plt → (∃ m ∈ l, Named a (plt.lazy.getD plt.code) m) ∧ ∃ m ∈ l, Named a plt.got m) :
    Every (bald_tlsdesc.configure got a binding arch) fun out => Goes a out.2.2 0 l := by
  unfold bald_tlsdesc.configure
  simp only [uncurry]
  cases binding with
  | Absent => exact Every.value (.same names _ _)
  | Eager n => exact Every.step fun _ _ => Every.value (.same names _ _)
  | Lazy n plt =>
    obtain ⟨⟨m1,in1,t1,f1,e1⟩,m2,in2,named2⟩ := own n plt rfl
    refine Every.step fun _ _ => Every.step fun code code_ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun ⟨x,put⟩ one =>
      Every.step fun size _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun ⟨y,put2⟩ two => Every.step fun size2 _ => Every.step fun _ _ => Every.value ?_
    have code_ : code = plt.lazy.getD plt.code := by
      cases h : plt.lazy <;> (rw [h] at code_; exact (ParseRun.same code_).symm)
    subst code_
    have mine : x.name.val ∈ l := by rw [← Option.some.inj (f1.symm.trans (changed _ _ one).1),e1]; exact in1
    have first := (Goes.same names 0 l).write one (y := {x with size := size}) rfl mine
    obtain ⟨t2,f2,e2⟩ := named2.later first
    exact first.write (b := {a with secs := put {x with size := size}}) two (y := {y with size := size2}) rfl
      (by rw [← Option.some.inj (f2.symm.trans (changed _ _ two).1),e2]; exact in2)

theorem reserved {a : OutSecs} (mode : a.append_descriptions = false) (names : Names a) (room : a.secs.val.length < 2^32) (gnu fills : Bool) (script) :
    Every (bald_layout_dyn_plt.configure_reserved_got_plt a .X86_64 gnu fills script) fun out => Goes a out.2 1 [text ".got.plt"] := by
  have x86 : bald_elf_types.Arch.is_x86_family .X86_64 = ok true := by
    simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  unfold bald_layout_dyn_plt.configure_reserved_got_plt
  simp only [x86,bytes_,bind_ok,uncurry,ite_true]
  refine Every.step fun _ _ => Every.either (fun _ => Every.value (.same names _ _)) fun _ => ?_
  refine Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun ⟨k,o⟩ get => Every.step fun ⟨x,put⟩ one => Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ =>
    Every.step fun _ _ => Every.step fun _ _ => Every.step fun z made => Every.value ?_
  have found := payload mode names room _ _ _ (flat _ (by simp) (by simp)) _ get
  exact (step found ((Goes.same found.names 0 _).write one (generated made).1 (found.own one (by rfl))) (m := text ".got.plt") (by rfl)).1

omit [Calls σ] in
/-- The dynamic section is loaded, also if inputs have one. -/
theorem dynamic_id {a : OutSecs} (mode : a.append_descriptions = false) (names : Names a) (room : a.secs.val.length < 2^32)
    (metadata : bald_layout_types.DynamicMetadata) (symbols_ : Option OutputSectionId × Option OutputSectionId) (versions_ : Option OutputSectionId × Option OutputSectionId × Option OutputSectionId)
    (plt : Bool) (count : Std.U64) (relr : Bool) (tags relacount : Std.U64) (flags_ : Std.U64 × Bool) (flags_1 : Std.U64) (arch) (shared rodynamic : Bool) (spare : Std.U64) :
    Every (bald_layout_dyn_init.table.configure_dynamic_table metadata a symbols_ versions_ plt count relr tags relacount flags_ flags_1 arch shared rodynamic spare) fun out =>
      Goes a out.2 1 [text ".dynamic"] ∧ ∃ t, out.2.secs.val[out.1.1.val]? = some t ∧ t.name.val = text ".dynamic" ∧ t.flags.val.testBit 1 := by
  obtain ⟨x1,x2⟩ := symbols_
  obtain ⟨x3,x4,x5⟩ := versions_
  obtain ⟨x6,x7⟩ := flags_
  unfold bald_layout_dyn_init.table.configure_dynamic_table
  simp only [bytes_,bind_ok,uncurry]
  -- The sum of the tags is not of interest here.
  repeat (fail_if_success refine Every.step (m := bald_layout_script_types.OutSecs.get_payload_sec _ _ _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  rename_i f1 hf found_ seen v hv
  simp only [allocated,writable,bind_ok] at hf
  have f_ : f1 = 2#u64 ∨ f1 = 3#u64 := by
    split at hf <;> have := ParseRun.same hf
    · exact .inl this.symm
    · exact .inr this.symm
  -- An input's section without bytes changes its type first.
  have g : Goes a {a with secs := v} 0 [text ".dynamic"] := by
    cases found_ with
    | none => cases ParseRun.same hv; exact .same names _ _
    | some held =>
      obtain ⟨⟨x,put⟩,one,hv⟩ := ParseRun.bind_ok.1 hv
      obtain ⟨b,_,hv⟩ := ParseRun.bind_ok.1 hv
      have mine : x.name.val ∈ [text ".dynamic"] := by
        rw [DynTables.looked] at seen
        obtain ⟨t,f,e⟩ := names _ _ (ParseRun.same seen)
        rw [← Option.some.inj (f.symm.trans (changed _ _ one).1),e]
        exact List.mem_singleton.mpr rfl
      have plain_ := (Goes.same names 0 _).write one (y := x) rfl mine
      cases b
      · cases ParseRun.same hv; exact plain_
      · obtain ⟨o6,_,hv⟩ := ParseRun.bind_ok.1 hv
        cases o6
        · cases ParseRun.same hv; exact (Goes.same names 0 _).write one rfl mine
        · cases ParseRun.same hv; exact plain_
  refine Every.step fun ⟨k,o⟩ get => Every.step fun ⟨x,put⟩ one => Every.step fun fl hfl => Every.step fun _ _ => Every.step fun _ _ => Every.step fun size _ => Every.step fun z made => Every.value ?_
  have found := payload (n := Array.to_slice (Array.make 8#usize [46#u8,100#u8,121#u8,110#u8,97#u8,109#u8,105#u8,99#u8])) (g.mode.trans mode) g.names (by have := g.grows; omega)
    f1 bald_elf_types.SHT_DYNAMIC (flat _ (by simp) (by simp)) _ get
  have write := (Goes.same found.names 0 [text ".dynamic"]).write one (generated made).1 (found.own one (by rfl))
  obtain ⟨g',n⟩ := step found write (m := text ".dynamic") (by rfl)
  refine ⟨(g.trans g').wide (by omega) (by simp),?_⟩
  obtain ⟨t,f,e⟩ := n
  refine ⟨t,f,e,?_⟩
  obtain ⟨there,set_⟩ := changed _ _ one
  have f : (put z).val[k.val]? = some t := f
  rw [set_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1] at f
  obtain rfl := Option.some.inj f
  rw [(generated made).2.2.2.1]
  obtain rfl : x.flags ||| f1 = fl := ParseRun.same hfl
  show (x.flags ||| f1).val.testBit 1
  rw [UScalar.val_or,Nat.testBit_or]
  rcases f_ with rfl | rfl <;> simp [Nat.testBit]

#print axioms interpreter_id
#print axioms relative
#print axioms descriptors
#print axioms dynamic_id
#print axioms relocations
#print axioms reserved
end DynNames
