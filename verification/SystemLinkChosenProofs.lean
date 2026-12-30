import SystemLinkPrepareProofs
import SystemLinkLibraryProofs
import SystemLinkMemoryProofs
import SystemLinkFrameProofs

/-! What the choice of inputs means for a finished file: the libraries that it
needs, the sections that it holds, storage for tentative definitions, weak
imports and the definitions that it publishes. -/
namespace SystemLink
open Std Relr Relr.Elf
open Relr.Dynamic.Runtime (Call)
open Choosing (Pairs)

variable {o : Options} {inputs : List Input} {x : Image} {b : ByteArray} {v : View} {l : View.Loader}

/-! ## Libraries -/

/-- The names in DT_NEEDED are those of the libraries that the search kept, in the order of the command, without
the ones that go away after section collection. Only LLD's order drops any: those that the command names
only with --as-needed, and whose names no section that stays needs. No two names are the same, and each
library had a reason when it was read. -/
theorem needed_chosen (ok : prepare o inputs = .ok x) (h : Facts x b v) :
    ∃ m files c es fate index first stays, Searched o inputs files ∧ (asking o m).Chooses files c es ∧
      settleNames o inputs = .ok (fate,index) ∧ gather fate index = .ok first ∧
      (v.tags.filter (·.1 == 1)).map (fun t => v.string b t.2) =
        ((List.range c.libraries.size).filter stays).map (fun n => some (letters c.libraries[n]!.soname)) ∧
      (∀ n < c.libraries.size, stays n = true ↔ (x.plan.options.gc = true → x.plan.options.lazy = true → Remains inputs fate first n)) ∧
      ((v.tags.filter (·.1 == 1)).map fun t => v.string b t.2).Nodup ∧
      ∀ before lib s after, es = before ++ Entered.shared lib s::after → ∃ i ∈ files, ∃ asNeeded,
        i.Has (request o).supplied (.shared lib (!asNeeded) s) ∧
        Choosing.Serves m (request o).base (request o).needs before (.shared lib (!asNeeded) s) := by
  obtain ⟨fate,index,last,_,stays,one,trimmed,_,options,link,_⟩ := prepare_steps ok
  obtain ⟨m,files,c,es,_,searched,chosen,⟨libs,_⟩,_⟩ := settleNames_exact one
  obtain ⟨first,two,rule⟩ := trimmed.exact_
  have eq : (v.tags.filter (·.1 == 1)).map (fun t => v.string b t.2) =
      ((List.range c.libraries.size).filter stays).map (fun n => some (letters c.libraries[n]!.soname)) := by
    rw [h.needed,link,trimmed.libraries,libs,List.map_map]
    rfl
  have whole : (List.range c.libraries.size).map (fun n => some (letters c.libraries[n]!.soname)) = c.sonames.map (some ∘ letters) := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < c.libraries.size <;> simp [Choosing.sonames,lt]
  refine ⟨m,files,c,es,fate,index,first,stays,searched,chosen,one,two,eq,?_,?_,fun before lib s after at_ => ?_⟩
  · rw [options,trimmed.options,← libs]; exact rule
  · rw [eq]
    refine List.Pairwise.sublist (List.filter_sublist.map _) ?_
    rw [whole]
    exact List.Pairwise.map _ (fun a b ne e => ne (letters_injective (Option.some.inj e))) chosen.unique
  · obtain ⟨i,hi,n,has,_,why⟩ := chosen.reason_shared at_
    exact ⟨i,hi,n,has,why⟩

/-! ## Storage for tentative definitions -/

theorem zeros_loaded (r : v.Read b) (usual : v.Usual) (headers : v.segments = v.access.map (·.1))
    {a n j : Nat} (h : v.zeros b a n = true) (lt : j < n)
    (away : ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1) (history : List Call) : v.memory b l history (l.bias+a+j) = 0 := by
  rw [Nat.add_assoc,View.untouched usual (fun w hw => by have := away w hw; omega)]
  unfold View.zeros at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨⟨s,_,_⟩,mem,c⟩ := List.any_eq_true.mp h
    have hs : s ∈ v.segments := by rw [headers]; exact List.mem_map.mpr ⟨_,mem,rfl⟩
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
    unfold View.mapped
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,
      (Mapping.bss r.layout hs c.1.1 (p := a+j) (by omega) (by omega) (bytes b)).2]
    rfl
  · split at h
    · rename_i p at_
      rw [View.mapped_byte r.layout at_ _ lt]
      have fits := (Mapping.mapRange_sound at_).2
      have size : j < (b.extract p (p+n)).data.size := by
        rw [ByteArray.data_extract,Array.size_extract]
        change j < min (p+n) b.size - p
        omega
      have zero := Array.all_eq_true'.mp h _ (Array.getElem_mem size)
      have whole : b.data.size = b.size := rfl
      have at2 : b.data[p+j]? = some (b.extract p (p+n)).data[j] := by
        rw [← Array.getElem?_eq_getElem size,ByteArray.data_extract,Array.getElem?_extract,ite_eq_left (by omega)]
      rw [bytes_get at2]
      simp only [beq_iff_eq] at zero
      rw [zero]; rfl
    · simp only [beq_iff_eq] at h; omega

/-- Zero-filled storage is aligned and holds zeros when the program starts, at any
load address and whichever functions are bound. -/
theorem zero_section_loaded (r : v.Read b) (usual : v.Usual) (h : Facts x b v) {i j : Nat} (hi : i < x.plan.atoms.size)
    (zero : (x.plan.atoms[i]!).data.zero = true) (plain : (x.plan.atoms[i]!).data.tls = false) (lt : j < (x.plan.atoms[i]!).data.size)
    (history : List Call) :
    x.layout.atoms[i]! % (x.plan.atoms[i]!).data.align = 0 ∧ v.memory b l history (l.bias+x.layout.atoms[i]!+j) = 0 := by
  refine ⟨(h.access i (List.mem_range.mpr hi)).1,zeros_loaded r usual h.headers ?_ lt (h.cleared (x.layout.atoms[i]!,(x.plan.atoms[i]!).data.size) ?_) history⟩
  · have := h.copied i (List.mem_range.mpr hi)
    simpa [zero,plain] using this
  · refine List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩
    have : (x.plan.atoms[i]!).data.size ≠ 0 := by omega
    simp [zero,plain,this]

private theorem _root_.SystemLink.Choosing.Pairs.at_ {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β} (h : Pairs r as bs) {a : α} (mem : a ∈ as) :
    ∃ (i : Nat) (b : β), bs[i]? = some b ∧ r a b := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨0,_,rfl,first⟩
    · obtain ⟨i,b,x,y⟩ := ih mem; exact ⟨i+1,b,by simpa using x,y⟩

/-- A name with only tentative definitions has storage of the greatest size and
alignment that they ask for, if no library changes it, unless the layout or an option gives it a value. (A name
like `__start_x` can stand for the limits of sections that went away.) A weak variable of an earlier library can take its place after all (`Fate.Lends`). Else it
is in the file exactly if collection keeps it. Its bytes are zero when the
program starts, at any load address and whichever functions are bound. -/
theorem common_loaded (ok : prepare o inputs = .ok x) (h : Facts x b v) (r : v.Read b) (usual : v.Usual) :
    ∃ m files c es kept pinned, Searched o inputs files ∧ (asking o m).Chooses files c es ∧
      ∀ (k : Nat) (g : Global) (n a : Nat), x.plan.link.source.globals[k]? = some g → (c.owner g.name).1 = .common n a →
        (∀ moves, g.owner ≠ .layout moves) → (g.owner = .undefined → Live.Graph.bounds g.name = none) → g.name ∉ o.definitions.map (·.name) →
        ((∀ e ∈ definitions (request o).base es g.name, e.2.claim ≠ .regular false ∧ e.2.claim ≠ .assigned) ∧
          (Quiet (definitions (request o).base es g.name) →
            Greatest (sizes (definitions (request o).base es g.name)) n ∧ Greatest (aligns (definitions (request o).base es g.name)) a)) ∧
        ((∃ fate index first l i, settleNames o inputs = .ok (fate,index) ∧ gather fate index = .ok first ∧ fate.Lends first k l i ∧ x.plan.place k = .shared l i) ∨
        ∃ f i, x.plan.place k = .inside f i 0 ∧ (0 < n → x.plan.link.source.dropped[f]!.contains i = false →
          (x.plan.options.gc = true → Live.Kept x.plan.link true kept pinned f i) →
            ∃ p, x.defined k = p % x.machine.space ∧ p % a = 0 ∧ ∀ j < n, ∀ history, v.memory b l history (l.bias+p+j) = 0)) := by
  obtain ⟨fate,index,last,_,stays,one,trimmed,_,_,link,_⟩ := prepare_steps ok
  obtain ⟨m,files,c,es,_,searched,chosen,_,_,names⟩ := settleNames_exact one
  obtain ⟨kept,pinned,out,pairs,sel,_⟩ := prepare_sections ok
  refine ⟨m,files,c,es,kept,pinned,searched,chosen,fun k g n a hg own free there none_ => ?_⟩
  have own' : c.owner g.name = (.common n a,(c.owner g.name).2) := Prod.ext own rfl
  refine ⟨chosen.history.common_exact chosen.sorted own',?_⟩
  rw [link] at hg
  obtain ⟨p,hp,eq,moved⟩ := trimmed.globals hg
  have name : p.name = g.name := by rw [eq]
  have before := (names k p hp).owner
  rw [name] at before
  by_cases lent : ∃ first l i, gather fate index = .ok first ∧ fate.Lends first k l i ∧ g.owner = .shared l i
  · obtain ⟨first,l,i,gathered,lends,shared⟩ := lent
    rw [← link] at hg
    have glob : x.plan.link.isGlobal k = true := by simpa [Linkage.isGlobal] using (Array.getElem?_eq_some_iff.mp hg).1
    exact .inl ⟨fate,index,first,l,i,one,gathered,lends,by simp [Plan.place,Linkage.place,glob,getElem!_def,hg,shared]⟩
  refine .inr ?_
  -- No library had it, so it is as it was.
  have same : g.owner = p.owner := moved.elim (·.elim id (absurd · lent)) fun h => h.elim (fun ⟨_,_,un,limit⟩ => by rw [name,there un] at limit; cases limit) fun ⟨l,s,shared,_⟩ => by
    rcases before with ⟨e,_⟩ | ⟨_,_,_,_,_,e,_⟩ | ⟨m,e⟩ | e | ⟨_,_,e,_⟩
    · have := congrArg Prod.fst e
      rw [own,shared] at this; cases this
    · rw [shared] at e; cases e
    · rw [shared] at e; cases e
    · exact absurd e none_
    · rw [shared] at e; cases e
  have back : g = p := by rw [eq,same]
  subst back
  rw [← trimmed.files] at before
  rcases before with ⟨eq,no⟩ | ⟨n',a',f,i,own2,at_,row,first,sect⟩ | ⟨m,e⟩ | e | ⟨_,_,_,_,_,e⟩
  · exact absurd (by rw [← own,← eq]) (no n a)
  · rw [own] at own2; cases own2
    rw [← link] at row sect hg
    have lt := (Array.getElem?_eq_some_iff.mp hg).1
    have glob : x.plan.link.isGlobal k = true := by simpa [Linkage.isGlobal] using lt
    have here : x.plan.link.source.globals[k]! = g := by simp [getElem!_def,hg]
    have place : x.plan.place k = .inside f i 0 := by
      simp only [Plan.place,Linkage.place,Linkage.definition,glob,here,at_,ite_true,row]
      rfl
    refine ⟨f,i,place,fun pos stay needed => ?_⟩
    have data : Live.at' x.plan.link.source f i = ⟨i,".bss",8,3,a,n,0,first,.empty,#[]⟩ := by
      simp only [Live.at',getElem!_def] at sect ⊢
      simp only [sect]
    have cand : Live.candidate x.plan.link.source f i = true := by
      unfold Live.candidate
      rw [show x.plan.link.source.files[f]!.sections[i]! = _ from data]
      simp [stay,Contribution.alloc,Live.consumed,Traces.named]
    have there : Live.Ordinary x.plan.link.source f i := ⟨Live.candidate_place cand,cand,by rw [data]; rfl⟩
    have mem := (sel.sections f i there).mpr needed
    obtain ⟨j,b',hb,fit⟩ := pairs.at_ (List.mem_map_of_mem (f := (·.2)) mem)
    have hj : j < x.plan.atoms.size := by simpa using (List.getElem?_eq_some_iff.mp hb).1
    have atom : x.plan.atoms[j]! = b' := by simp [getElem!_def,← Array.getElem?_toList,hb]
    have size : b'.data.size = n := by rw [fit.size,data]
    have zero : b'.data.zero = true := fit.zero (by rw [data]; rfl)
    have plain : b'.data.tls = false := by unfold Contribution.tls; rw [fit.flags,data]; simp
    have all := fun q (lt : q < n) history => zero_section_loaded (l := l) r usual h hj (j := q) (by rw [atom]; exact zero) (by rw [atom]; exact plain)
      (by rw [atom,size]; exact lt) history
    refine ⟨x.layout.atoms[j]!,?_,?_,fun q lt history => (all q lt history).2⟩
    · have := h.located j (List.mem_range.mpr hj)
      simp only [atom,fit.file,fit.index,data] at this
      simp only [Image.defined,place,this,Option.getD_some,Nat.add_zero]
    · have := (all 0 pos []).1
      rwa [atom,fit.align,data] at this
  · exact absurd e (free m)
  · exact absurd e none_
  · rw [own] at e; cases e

/-! ## Weak references -/

/-- An import is weak in the file exactly if no object needs the name, whatever
the binding of the definition in the library, or whether an option lets the link do without one (`Global.firm`). It has default visibility. -/
theorem import_binding (h : Facts x b v) {k : Key} {row : Nat} (at_ : x.tables.rowOf[k]? = some row) (out : (x.wantedSymbol k).defined = false) :
    ∃ kind size, v.attributes b row = some (16*(if x.plan.link.source.globals[k]!.firm then 1 else 2)+kind,0,size) := by
  have mem : (k,row) ∈ x.tables.rowOf.toList := by simpa using at_
  obtain ⟨bind,vis⟩ := h.imports _ mem out
  have := h.attributes _ mem
  simp only at bind vis this
  rw [bind,vis] at this
  exact ⟨_,_,this⟩

/-! ## What other modules can see -/

theorem mentioned_iff (lld : Bool) (r : Resolved) (n : String) : n ∈ mentioned lld r ↔ r.Known lld n := by
  unfold mentioned Resolved.Known
  rw [HashSet.mem_ofList]
  simp [or_and_right,exists_or]

theorem suited_iff (r : Resolved) (kind : Nat) (n : String) : n ∈ suited r kind ↔ r.Shares kind n := by
  unfold suited Resolved.Shares
  rw [HashSet.mem_ofList]
  simp only [List.contains_iff_mem,List.mem_flatMap,List.mem_append,Array.mem_toList_iff]
  refine exists_congr fun l => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => ?_
  cases s.defined <;> cases otherKind s.kind kind <;> simp

/-- Only a variable and a function stand in each other's way. -/
theorem shares_alike (r : Resolved) {a b : Nat} (same : ∀ k, otherKind k a = otherKind k b) (n : String) : r.Shares a n ↔ r.Shares b n := by
  unfold Resolved.Shares
  simp only [same]

theorem shares_known {r : Resolved} {kind : Nat} {n : String} (h : r.Shares kind n) : r.Known false n := by
  obtain ⟨l,ml,s,ms,name,_⟩ := h
  exact ⟨l,ml,s,ms,name⟩

theorem used_iff (r : Resolved) (kind : Nat) (n : String) :
    n ∈ (if kind == 0 then mentioned false r else if kind == 2 || kind == 10 then suited r 2 else suited r 1) ↔ r.Shares kind n := by
  split
  · rename_i zero
    rw [mentioned_iff,beq_iff_eq.mp zero]
    refine ⟨fun ⟨l,ml,s,ms,name⟩ => ⟨l,ml,s,ms,name,fun _ => by simp [otherKind]⟩,shares_known⟩
  · rename_i zero
    split
    · rename_i two
      rw [suited_iff]
      refine shares_alike r (fun k => ?_) n
      rcases (by simpa using two : kind = 2 ∨ kind = 10) with rfl | rfl <;> simp [otherKind]
    · rename_i two
      rw [suited_iff]
      refine shares_alike r (fun k => ?_) n
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at zero two
      have a : (kind != 0) = true := by simpa using zero
      have b : (kind == 2 || kind == 10) = false := by simpa using two
      simp [otherKind,a,b]

theorem exported_for (o : Options) (link : Linkage) : ∃ used, exported o link = exportedFor o link used ∧
    ∀ kind n, n ∈ used kind ↔ if o.lazy = true then link.source.Known true n else link.source.Shares kind n := by
  unfold exported exportable
  split
  · rename_i lld
    exact ⟨_,rfl,fun _ n => by rw [lld]; exact mentioned_iff ..⟩
  · rename_i lld
    exact ⟨_,rfl,fun kind n => used_iff ..⟩

/-- A program may export all that it has to. -/
theorem exported_exportable {link : Linkage} {k : Key} (h : k ∈ exported o link) : k ∈ exportable o link := by
  obtain ⟨used,same,known⟩ := exported_for o link
  rw [same] at h
  unfold exportable
  unfold exportedFor at h ⊢
  by_cases loader : o.static = true
  · rw [ite_eq_left loader] at h; cases h
  rw [ite_eq_right loader] at h ⊢
  rw [List.mem_filter] at h ⊢
  refine ⟨h.1,?_⟩
  have h := h.2
  dsimp only at h ⊢
  generalize ((link.definition k).map (·.2.kind)).getD 0 = kind at h
  have more : ∀ n : String, (used kind).contains n = true → (mentioned o.lazy link.source).contains n = true := by
    intro n mem
    have mem := (known kind n).mp (HashSet.contains_iff_mem.mp mem)
    rw [HashSet.contains_iff_mem,mentioned_iff]
    split at mem
    · rename_i lld; rw [lld]; exact mem
    · rename_i lld; rw [show o.lazy = false by simpa using lld]; exact shares_known mem
  simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  rcases h.2 with ((((a | a) | a) | a) | a) | a
  · exact .inl (.inl (.inl (.inl (.inl a))))
  · exact .inl (.inl (.inl (.inl (.inr a))))
  · exact .inl (.inl (.inl (.inr (more _ a))))
  · refine .inl (.inl (.inr ⟨a.1,?_⟩))
    obtain ⟨d,at_,some_⟩ := (Option.any_eq_true ..).mp a.2
    refine (Option.any_eq_true ..).mpr ⟨d,at_,?_⟩
    obtain ⟨n,mem,yes⟩ := List.any_eq_true.mp some_
    exact List.any_eq_true.mpr ⟨n,mem,more _ yes⟩
  · exact .inl (.inr a)
  · exact .inr a

/-- An executable publishes exactly the definitions of its own that a library knows by a name to which they answer, or
that an option names. Except for LLD, the library has to know it as something that can be of the same kind, function or data. `program_around` says which libraries count besides those of the link. Hidden and internal definitions stay private
in any case, and `x@@V` is published under its plain name. For LLD it does not answer to `x@V`. -/
theorem exported_program (program : o.kind ≠ .shared) (quiet : o.exportDynamic = false) (functions : o.exportData = false)
    (loader : o.static = false) {link : Linkage} {k : Key} :
    let g := link.source.globals[k]!
    k ∈ exported o link ↔ k < link.source.globals.size ∧ (g.visibility = 0 ∨ g.visibility = 3) ∧
      ((∃ f n v, link.place k = .inside f n v ∧ (link.source.files[f]!.sections[n]!).alloc = true) ∨ (∃ v, link.place k = .absolute v) ∨ ∃ moves, link.place k = .layout moves) ∧
      (g.name.contains '@' = true → ∀ d, link.definition k = some d → d.2.name = g.name) ∧
      ((∃ n, (n = g.name ∨ o.lazy = false ∧ ∃ d, link.definition k = some d ∧ n ∈ definedNames d.2.name) ∧
          if o.lazy = true then link.source.Known true n else link.source.Shares (((link.definition k).map (·.2.kind)).getD 0) n) ∨
        listed o (written link k) = true) := by
  intro g
  have kind : (o.kind == .shared) = false := by simpa using program
  obtain ⟨used,same,known⟩ := exported_for o link
  rw [same]
  unfold exportedFor
  rw [ite_eq_right (by simp [loader]),List.mem_filter,List.mem_range]
  simp only [kind,quiet,functions,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.false_or,Bool.false_and,Bool.or_false,
    HashSet.contains_iff_mem,known,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ (or_congr_left ?_))
  · cases link.place k with
    | inside f n v => simp only [Place.inside.injEq]; grind
    | _ => simp
  · change ((!g.name.contains '@') = true ∨ _) ↔ _
    cases g.name.contains '@' <;> cases link.definition k <;> simp <;> rfl
  · generalize ((link.definition k).map (·.2.kind)).getD 0 = kind
    cases link.definition k with
    | none => cases o.lazy <;> simp [g]
    | some d => cases mode : o.lazy <;> simp [Option.any_some,List.any_eq_true,HashSet.contains_iff_mem,known,mode,or_and_right,exists_or,g]

/-- The file defines exactly its exports, the copies of library data and, in GNU mode, the names of versions. -/
theorem published_exact (h : Facts x b v) :
    (∀ k ∈ exported x.plan.options x.plan.link, ∃ row, x.tables.rowOf[k]? = some row ∧ v.symbol b row = some (x.wantedSymbol k)) ∧
    ∀ row ∈ x.tables.rows.toList, row.defined = true →
      (∃ k ∈ exported x.plan.options x.plan.link, row.source = .key k) ∨ (∃ i, i < x.plan.copies.size ∧ row.source = .copy i) ∨
        x.plan.options.lazy = false ∧ row.source = .version := by
  refine ⟨fun k hk => ?_,fun row hr d => ?_⟩
  · obtain ⟨row,at_⟩ := Option.isSome_iff_exists.mp (h.exports.1 k hk)
    exact ⟨row,at_,h.symbols (k,row) (by simpa using at_)⟩
  · have := h.exports.2 row hr d
    unfold Image.publishes at this
    split at this
    · rename_i k e
      exact .inl ⟨k,by simpa [Image.exports] using this,e⟩
    · rename_i i e; exact .inr (.inl ⟨i,by simpa using this,e⟩)
    · rename_i e; exact .inr (.inr ⟨by simpa using this,e⟩)
    · cases this

end SystemLink
