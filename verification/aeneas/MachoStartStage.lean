import MachoStartWrite
import LinkFields
import MachoLinkStarted

/-! The initializers of the claim about Mach-O links, for Bald. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_macho_init_offsets
open MachoStartRead MachoStartOrder MachoStartWrite
open LinkBytes (bytes)
open MachoLink (View Referent Piece Fixup)
open MachoLink.Meaning (Link Seen Image seen)
open MachoLink.Bald (Bare slots)
namespace MachoStartStage
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false

/-- All functions of the plan, each with its table. -/
def functionsOf (ss : List bald_macho_init_offsets.Section) : List (bald_macho_init_offsets.Section × Info) := ss.flatMap fun s => s.relocations.val.map (s,·)

/-- The tables follow each other in the file, from `start` on. -/
def Contiguous (context : Context) : Nat → List bald_macho_init_offsets.Section → Prop
  | _,[] => True
  | start,s :: ss => Placed context s start ∧ Contiguous context (start+4*s.relocations.val.length) ss

theorem Contiguous.later {context : Context} : ∀ {ss : List bald_macho_init_offsets.Section} {start}, Contiguous context start ss →
    ∀ s ∈ ss, ∃ d, start ≤ d ∧ Placed context s d
  | _ :: _,start,h,s,m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨start,Nat.le_refl _,h.1⟩
    · obtain ⟨d,le,p⟩ := h.2.later s m
      exact ⟨d,by omega,p⟩

theorem Contiguous.room {context : Context} : ∀ {ss : List bald_macho_init_offsets.Section} {start}, Contiguous context start ss →
    start+4*(functionsOf ss).length ≤ Std.Usize.max → Room context ss
  | [],_,_,_ => ⟨by simp,.nil⟩
  | s :: ss,start,h,fits => by
    have len : (functionsOf (s :: ss)).length = s.relocations.val.length+(functionsOf ss).length := by simp [functionsOf]
    rw [len] at fits
    have rest := h.2.room (by omega)
    refine ⟨fun t m d p => ?_,List.pairwise_cons.mpr ⟨fun t m d e p q => ?_,rest.apart⟩⟩
    · rcases List.mem_cons.mp m with rfl | m
      · rw [p.one h.1]; omega
      · exact rest.fits t m d p
    · obtain ⟨e',le,q'⟩ := h.2.later t m
      rw [p.one h.1,q.one q']
      exact .inl le

/-- Where each function is. -/
theorem Contiguous.at_ {context : Context} : ∀ {ss : List bald_macho_init_offsets.Section} {start}, Contiguous context start ss → ∀ (n : Nat) p, (functionsOf ss)[n]? = some p →
    p.1 ∈ ss ∧ ∃ d i, Placed context p.1 d ∧ p.1.relocations.val[i]? = some p.2 ∧ d+4*i = start+4*n
  | s :: ss,start,h,n,p,at_ => by
    simp only [functionsOf,List.flatMap_cons] at at_
    by_cases lt : n < s.relocations.val.length
    · rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map] at at_
      obtain ⟨r,rel,rfl⟩ := Option.map_eq_some_iff.mp at_
      exact ⟨List.mem_cons_self,start,n,h.1,rel,rfl⟩
    · rw [List.getElem?_append_right (by simpa using lt),List.length_map] at at_
      obtain ⟨m,d,i,p',rel,place⟩ := h.2.at_ _ p at_
      exact ⟨List.mem_cons_of_mem _ m,d,i,p',rel,by omega⟩

/-- What reading and the places of functions say of the claim's initializers: those of the table in section `p.2` of object `p.1` are the functions of its records,
and an address that Bald takes for one leads there. -/
def Reads (objects : List bald_macho_input.MachoObject) (context : Context) (imports : bald_macho_core.Imports) (l : Link) (x : Seen) (im : Image)
    (tables : List (Nat × Nat)) : Prop :=
  ∃ chunks : List (List (Piece × Nat × Fixup)), l.runs 9 = chunks.flatten ∧ List.Forall₂ (fun p c => ∀ s, Taken objects p.1 p.2 s →
    c.length = s.relocations.val.length ∧ ∀ (i : Nat) f r, c[i]? = some f → s.relocations.val[i]? = some r → ∃ aim, Bare l f aim ∧
      ∀ o t, bald_macho_ids.AtomId.impl.object s.atom = ok o → target context imports o r = ok (.Ok t) → l.Leads x im aim 3 t.val) tables chunks

private theorem zipped {P : Piece × Nat × Fixup → bald_macho_init_offsets.Section × Info → Prop} : ∀ {ss : List bald_macho_init_offsets.Section}
    {chunks : List (List (Piece × Nat × Fixup))}, List.Forall₂ (fun s c => c.length = s.relocations.val.length ∧
      ∀ (i : Nat) f r, c[i]? = some f → s.relocations.val[i]? = some r → P f (s,r)) ss chunks →
    chunks.flatten.length = (functionsOf ss).length ∧ ∀ (n : Nat) f p, chunks.flatten[n]? = some f → (functionsOf ss)[n]? = some p → P f p := by
  intro ss chunks h
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | @cons s c ss cs one _ ih =>
    obtain ⟨len,each⟩ := one
    obtain ⟨size,all⟩ := ih
    refine ⟨by simp [functionsOf,len] at size ⊢; omega,fun n f p hf hp => ?_⟩
    simp only [functionsOf,List.flatMap_cons,List.flatten_cons] at hf hp
    by_cases lt : n < s.relocations.val.length
    · rw [List.getElem?_append_left (by omega)] at hf
      rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map] at hp
      obtain ⟨r,rel,rfl⟩ := Option.map_eq_some_iff.mp hp
      exact each n f r hf rel
    · rw [List.getElem?_append_right (by omega),len] at hf
      rw [List.getElem?_append_right (by simpa using lt),List.length_map] at hp
      exact all _ f p hf hp

/-- **With `-init_offsets`, dyld runs the initializers of the inputs in their order, each once.** -/
theorem initializers_right {dyld} {par : bald_par.Par} {objects objects' : Slice bald_macho_input.MachoObject} {live arch plan} (short : Short objects.val)
    (wide : arch ≠ .Arm) (convert_ : convert dyld par objects live arch = ok (.Ok plan,objects'))
    {out out' : Slice Std.U8} {context : Context} {imports base} (write_ : Plan.write plan out context imports base = ok (.Ok (),out'))
    {l : Link} {x : Seen} {im : Image} {b : ByteArray} {s : MachoLink.OutputSection}
    (reads : Reads objects.val context imports l x im (order live (objects.val.map tablesOf) 0))
    -- The layout puts the tables into one section, one after the other.
    (one : x.view.sections.toList.filter (·.type == 0x16) = [s]) (none_ : slots x 9 = []) (size : s.size = 4*(functionsOf plan.sections.val).length)
    (contiguous : Contiguous context s.offset plan.sections.val) (small : s.offset+s.size ≤ Std.Usize.max) (header : base.val = x.view.base)
    -- The file has that section as it was written.
    (inside : s.offset+s.size ≤ b.size) (same_ : ∀ p, s.offset ≤ p → p+4 ≤ s.offset+s.size → CoreLink.field b p 4 = CoreLink.field (bytes out'.val) p 4)
    (length : b.size ≤ out'.val.length) (found : MachoLink.Image.offsets b x.view = .ok x.view.initializers.toList) :
    Link.Along (fun f ws => ws ∈ l.starts x im f ∨ l.Through x im f ws) (l.runs 9) (Link.called x 9) := by
  obtain ⟨_,stored,_⟩ := write_is (contiguous.room (by omega)) write_
  have taken := convert_is short wide convert_
  obtain ⟨chunks,runs,each⟩ := reads
  -- The functions of the claim are those of the plan.
  have both : List.Forall₂ (fun t c => c.length = t.relocations.val.length ∧ ∀ (i : Nat) f r, c[i]? = some f → t.relocations.val[i]? = some r →
      ∃ aim, Bare l f aim ∧ ∀ o a, bald_macho_ids.AtomId.impl.object t.atom = ok o → target context imports o r = ok (.Ok a) → l.Leads x im aim 3 a.val)
      plan.sections.val chunks := by
    generalize order live (objects.val.map tablesOf) 0 = ps at taken each
    generalize plan.sections.val = ss at taken
    clear * - taken each
    induction taken generalizing chunks with
    | nil => cases each; exact .nil
    | cons h _ ih => cases each with | cons h' rest => exact .cons (h' _ h) (ih _ rest)
  obtain ⟨count,agree⟩ := zipped (P := fun f p => ∃ aim, Bare l f aim ∧ ∀ o a, bald_macho_ids.AtomId.impl.object p.1.atom = ok o →
    target context imports o p.2 = ok (.Ok a) → l.Leads x im aim 3 a.val) both
  -- What the file holds for each.
  have entry (n : Fin (functionsOf plan.sections.val).length) : ∃ aim : Referent × Nat, (∀ f, (l.runs 9)[n.val]? = some f → Bare l f aim.1) ∧ l.Leads x im aim.1 3 aim.2 ∧
      x.view.base ≤ aim.2 ∧ CoreLink.field b (s.offset+4*n.val) 4 = .ok (aim.2-x.view.base) := by
    have hp := List.getElem?_eq_getElem n.isLt
    obtain ⟨m,d,i,placed,rel,place⟩ := contiguous.at_ n.val _ hp
    obtain ⟨o,t,w,object,aims,le,value,holds⟩ := stored _ m d placed i _ rel
    have lt : n.val < chunks.flatten.length := by rw [count]; exact n.isLt
    obtain ⟨aim,bare,leads⟩ := agree n.val _ _ (List.getElem?_eq_getElem lt) hp
    refine ⟨(aim,t.val),fun f hf => ?_,leads o t object aims,by rw [← header]; exact le,?_⟩
    · rw [runs,List.getElem?_eq_getElem lt] at hf
      cases hf; exact bare
    · have n4 := n.isLt
      rw [same_ _ (by omega) (by omega),LinkFields.field_unsigned _ _ _ (by omega),← place]
      rw [show Stub.field out'.val (d+4*i) 4 = word w from holds]
      rw [show Stub.unsigned (word w) = w.val from LeFields.bytes_value w,value,header]
  choose aim bare leads le holds using entry
  have fs : ∀ (n : Nat) r, (List.ofFn aim)[n]? = some r → ∃ h : n < (functionsOf plan.sections.val).length, r = aim ⟨n,h⟩ := by
    intro n r h
    rw [List.getElem?_ofFn] at h
    split at h
    · rename_i lt; exact ⟨lt,(Option.some.inj h).symm⟩
    · cases h
  refine MachoLink.Bald.offsets_right none_ (fs := List.ofFn aim) (by rw [runs,count,List.length_ofFn]) ?_ ?_
  · have := MachoLink.Bald.offsets_read (v := x.view) (fs := (List.ofFn aim).map (·.2)) one (by simpa using size) inside fun n a h => by
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans h)
      obtain ⟨lt,rfl⟩ := fs n r hr
      exact ⟨le ⟨n,lt⟩,holds ⟨n,lt⟩⟩
    rw [found] at this
    exact Except.ok.inj this
  · intro n f r hf hr
    obtain ⟨lt,rfl⟩ := fs n r hr
    exact ⟨bare ⟨n,lt⟩ f hf,leads ⟨n,lt⟩⟩
#print axioms initializers_right
end MachoStartStage
