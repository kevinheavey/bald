import MachoLiveRooted
import MachoLinkRooted

/-! What the roots of all objects say about the walk (`Walked.Rooted`). -/
open MachoLink MachoLink.Bald
open bald_macho_live_roots Aeneas.Std.Result
open MachoLiveRooted (Object Symbol Atom entry Is Has Here Losing Noted Only Rooted)
namespace MachoLiveStarted
variable {σ : Type} [Foreign σ] [Calls σ] {A L : Type}

/-- **How the objects, the table of names and the command stand for the walk.** `id` numbers the names. -/
structure Stands (w : Walked) (a : Wishes) (objects : List (Object (σ := σ))) (N : Names A L) (id : String → Nat) (called : Nat → Nat → Nat)
    (asked label : Nat → Nat → Bool) : Prop where
  some_ : ∀ (o : Nat) q, w.parts o = some q → ∃ x, objects[o]? = some x
  rows : ∀ (o : Nat) q x, w.parts o = some q → objects[o]? = some x → ∀ (r : Nat) y, q.held.rows[r]? = some y →
    ∃ z, x.symbols.val[r]? = some z ∧ y.type = z.n_type.val ∧ y.desc = z.n_desc.val ∧ called o r = id y.name ∧ asked o r = a.shows y.name
  /-- And each symbol has a row. -/
  others : ∀ (o : Nat) q x, w.parts o = some q → objects[o]? = some x → ∀ (r : Nat) z, x.symbols.val[r]? = some z → ∃ y, q.held.rows[r]? = some y
  homes : ∀ (o : Nat) q x, w.parts o = some q → objects[o]? = some x → ∀ r n : Nat, q.home[r]? = some n ↔ ∃ t, x.sym_sect.val[r]? = some t ∧ Aeneas.Std.UScalar.val t = n
  sections : ∀ (o : Nat) q x, w.parts o = some q → objects[o]? = some x → q.held.sections.length = x.sections.val.length ∧
    ∀ (n : Nat) s p, q.held.sections[n]? = some s → x.sections.val[n]? = some p → s.flags = p.flags.val ∧
      (splitNames s.segment s.name = false → ∀ b, cut_by_structure p = ok b → b = false)
  /-- MH_SUBSECTIONS_VIA_SYMBOLS. -/
  cut : ∀ (o : Nat) q x, w.parts o = some q → objects[o]? = some x → q.held.atoms = (x.flags.val &&& 0x2000 != 0)
  labels : ∀ o r, label o r = a.label o r
  auto : N.auto_hidden = a.auto
  /-- The table has each name of a definition. -/
  known : ∀ o r n y, w.Home o r n y → (entry N (id y.name)).isSome = true
  leads : ∀ s z, w.leads s = some z ↔ ∃ c b, entry N (id s) = some (some (c,b)) ∧ Is c z.1 z.2
  /-- A chosen definition that is weak is marked so. -/
  weak : ∀ o r n y, w.Home o r n y → y.weak = true → w.leads y.name = some (o,n) → ∀ c b, entry N (id y.name) = some (some (c,b)) → b = true

/-- **The walk's roots are what `roots_exact` proves of each object**, if the walk marks all of them. -/
theorem started {w : Walked} {a : Wishes} {objects : List (Object (σ := σ))} {N : Names A L} {id : String → Nat} {called : Nat → Nat → Nat}
    {asked label : Nat → Nat → Bool} (stands : Stands w a objects N id called asked label)
    (roots : ∀ (o : Nat) x, objects[o]? = some x → ∃ f, Rooted x o N called (asked o) (label o) f ∧
      ∀ c ∈ f.atoms.val, w.live (Aeneas.Std.UScalar.val c.object) (Aeneas.Std.UScalar.val c.section)) : w.Rooted a := by
  -- A definition, as the code sees it.
  have here : ∀ {o r n y}, w.Home o r n y → ∃ x z, objects[o]? = some x ∧ Here x r z n ∧ called o r = id y.name ∧ asked o r = a.shows y.name ∧
      MachoLiveRooted.external z = y.external ∧ MachoLiveRooted.weak z = y.weak ∧ MachoLiveRooted.pin z = y.pinned ∧
      MachoLiveRooted.shown N (asked o) r z = a.finds y := by
    rintro o r n y ⟨q,parts,row,stab,kind,home,lt⟩
    obtain ⟨x,hx⟩ := stands.some_ o q parts
    obtain ⟨z,hz,type,desc,call,ask⟩ := stands.rows o q x parts hx r y row
    have hk : MachoLiveRooted.inside z = true := by
      unfold MachoLiveRooted.inside; rw [← type]; unfold Read.Row.kind at kind; rw [kind]; rfl
    have ext : MachoLiveRooted.external z = y.external := by unfold MachoLiveRooted.external Read.Row.external; rw [← type]
    have weak : MachoLiveRooted.weak z = y.weak := by
      unfold MachoLiveRooted.weak Read.Row.weak; rw [hk,← desc,kind]; rfl
    refine ⟨x,z,hx,⟨hz,?_,hk,?_⟩,call,ask,ext,weak,?_,?_⟩
    · unfold MachoLiveRooted.stab; rw [← type]; exact stab
    · obtain ⟨t,ht,e⟩ := (stands.homes o q x parts hx r n).mp home
      exact ⟨t,ht,e,by rw [← (stands.sections o q x parts hx).1]; exact lt⟩
    · unfold MachoLiveRooted.pin Read.Row.pinned; rw [← desc]
    · unfold MachoLiveRooted.shown Wishes.finds MachoLiveRooted.auto Read.Row.automatic
      rw [ext,weak,← desc,ask,stands.auto,show MachoLiveRooted.hidden z = y.hidden by unfold MachoLiveRooted.hidden Read.Row.hidden; rw [← type]]
  -- And back.
  have back : ∀ {o q x r z n}, w.parts o = some q → objects[o]? = some x → Here x r z n → ∃ y, w.Home o r n y := by
    rintro o q x r z n parts hx ⟨hz,stab,ins,t,ht,e,lt⟩
    obtain ⟨y,hy⟩ := stands.others o q x parts hx r z hz
    obtain ⟨z',hz',type,_⟩ := stands.rows o q x parts hx r y hy
    cases hz.symm.trans hz'
    refine ⟨y,q,parts,hy,?_,?_,(stands.homes o q x parts hx r n).mpr ⟨t,ht,e⟩,by rw [(stands.sections o q x parts hx).1]; exact lt⟩
    · unfold Read.Row.stab; rw [type]; exact stab
    · unfold MachoLiveRooted.inside at ins; unfold Read.Row.kind; rw [type]; exact beq_iff_eq.mp ins
  have loses : ∀ {o r n y x z}, w.Home o r n y → Here x r z n → called o r = id y.name → MachoLiveRooted.external z = y.external → MachoLiveRooted.weak z = y.weak →
      (Losing x o N called r z n ↔ w.Loses o r n y) := by
    intro o r n y x z home h call ext weak
    unfold Losing Walked.Loses MachoLiveRooted.Loses
    rw [ext,weak,call]
    constructor
    · rintro ⟨_,h1,h2,e,he,no⟩
      refine ⟨home,h1,h2,fun to_ => ?_⟩
      obtain ⟨c,b,hc,is⟩ := (stands.leads _ _).mp to_
      rw [he] at hc
      cases hc
      exact no c b rfl is
    · rintro ⟨_,h1,h2,no⟩
      obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp (stands.known o r n y home)
      exact ⟨h,h1,h2,e,he,fun c b eq is => no ((stands.leads _ _).mpr ⟨c,b,by rw [he,eq],is⟩)⟩
  have only_ : ∀ {o q x n}, w.parts o = some q → objects[o]? = some x → Only x o N called (label o) n → w.Only a o n := by
    rintro o q x n parts hx ⟨⟨r,z,lose⟩,all⟩
    have one : ∀ {r z}, Here x r z n → ∃ y, w.Home o r n y ∧ (Losing x o N called r z n ↔ w.Loses o r n y) := by
      intro r z h
      obtain ⟨y,home⟩ := back parts hx h
      obtain ⟨x',z',hx',h',call,_,ext,weak,_⟩ := here home
      cases hx.symm.trans hx'
      cases h.1.symm.trans h'.1
      exact ⟨y,home,loses home h call ext weak⟩
    obtain ⟨y,_,same⟩ := one lose.1
    refine ⟨⟨r,y,same.mp lose⟩,fun r' y' home' why => ?_⟩
    obtain ⟨x',z',hx',h',call,_,ext,weak,_⟩ := here home'
    cases hx.symm.trans hx'
    refine (loses home' h' call ext weak).mp (all r' z' ⟨h',?_⟩)
    rw [ext,stands.labels]
    exact why
  have lives : ∀ {o n f}, (∀ c ∈ f.atoms.val, w.live (Aeneas.Std.UScalar.val c.object) (Aeneas.Std.UScalar.val c.section)) → Has f o n → w.live o n := by
    rintro o n f all ⟨c,mem,h1,h2⟩
    have := all c mem
    rw [h1,h2] at this
    exact this
  constructor
  · intro o r n y home plain why
    obtain ⟨x,z,hx,h,_,_,ext,weak,pin,shown⟩ := here home
    obtain ⟨f,rooted,live⟩ := roots o x hx
    exact lives live ((rooted.rows r).own z n h (by rw [ext,weak]; exact plain) (by rw [pin,shown]; exact why))
  · intro o r n y home e k why z' to_
    obtain ⟨x,z,hx,h,call,_,ext,weak,_,shown⟩ := here home
    obtain ⟨f,rooted,live⟩ := roots o x hx
    obtain ⟨c,b,hc,is⟩ := (stands.leads _ _).mp to_
    have := live c ((rooted.rows r).chosen z n h (ext.trans e) (weak.trans k) (.inl (shown.trans why)) c b (by rw [call]; exact hc))
    rw [is.1,is.2] at this
    exact this
  · intro o r n y home e k why to_
    obtain ⟨x,z,hx,h,call,_,ext,weak,pin,_⟩ := here home
    obtain ⟨f,rooted,live⟩ := roots o x hx
    obtain ⟨c,b,hc,is⟩ := (stands.leads _ _).mp to_
    cases stands.weak o r n y home k to_ c b hc
    have := live c ((rooted.rows r).chosen z n h (ext.trans e) (weak.trans k) (.inr ⟨pin.trans why,c,by rw [call]; exact hc⟩) c true (by rw [call]; exact hc))
    rw [is.1,is.2] at this
    exact this
  · intro o r n y lose no why
    obtain ⟨x,z,hx,h,call,ask,ext,weak,pin,_⟩ := here lose.1
    obtain ⟨f,rooted,live⟩ := roots o x hx
    obtain ⟨q,parts,_⟩ := _root_.id lose.1
    exact lives live (rooted.lost r z n ((loses lose.1 h call ext weak).mpr lose) (fun h => no (only_ parts hx h)) (by rw [pin,ask]; exact why))
  · intro o n q s parts hs why no
    obtain ⟨x,hx⟩ := stands.some_ o q parts
    obtain ⟨f,rooted,live⟩ := roots o x hx
    obtain ⟨len,flags⟩ := stands.sections o q x parts hx
    obtain ⟨p,hp⟩ : ∃ p, x.sections.val[n]? = some p := ⟨_,List.getElem?_eq_getElem (by rw [← len]; exact (List.getElem?_eq_some_iff.mp hs).1)⟩
    refine lives live (rooted.sections n p hp (MachoLiveRooted.forced p ?_) fun h => no (only_ parts hx h))
    rw [(flags n s p hs hp).1,show p.flags.val % 256 = p.flags.val &&& 255 from (Nat.and_two_pow_sub_one_eq_mod _ 8).symm] at why
    exact why
  · intro o n q s parts hs uncut type code no_ no
    obtain ⟨x,hx⟩ := stands.some_ o q parts
    obtain ⟨f,rooted,live⟩ := roots o x hx
    obtain ⟨len,flags⟩ := stands.sections o q x parts hx
    obtain ⟨p,hp⟩ : ∃ p, x.sections.val[n]? = some p := ⟨_,List.getElem?_eq_getElem (by rw [← len]; exact (List.getElem?_eq_some_iff.mp hs).1)⟩
    obtain ⟨same,cut⟩ := flags n s p hs hp
    rw [same] at type code
    rw [show p.flags.val % 256 = p.flags.val &&& 255 from (Nat.and_two_pow_sub_one_eq_mod _ 8).symm] at type
    refine lives live (rooted.sections n p hp (MachoLiveRooted.whole ?_ type code (cut no_)) fun h => no (only_ parts hx h))
    simpa [stands.cut o q x parts hx] using uncut

#print axioms started
end MachoLiveStarted
