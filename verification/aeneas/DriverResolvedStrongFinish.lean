import DriverResolvedStrongVisits

/-! Transport the provider through GNU settlement, even when the
provider's name is overwritten by an image boundary. -/
namespace DriverResolvedStrong
open Aeneas Aeneas.Std Result BindFinish
open bald_resolve_walk (Inputs Contents Occurs spelling nameAt places)
open bald_resolve_assign (Settled Tabled Three)
open Relr.Elf.Objects (FileInfo Symbol)
open BaldStage (Binding Parsed Match)
open bald_output_apply_types.bald_resolve_types (Definition)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {base : Nat → Nat} {m : Match} {us : List (Parsed α)} {raw : List ByteArray}
  {fs : Array SystemLink.ObjectFile} {b : Binding α}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}

/-- Recorded after a successful settle with GNU bounds and no --defsym.
The intermediate and final tables are related to the *same* shard bases. -/
def Finish (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat)
    (inputs : Inputs (σ := ρ)) (on : Nat → Contents) (read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat)
    (shown : Nat → Nat → Option (Walk.Global (σ := ρ))) (us : List (Parsed α)) (b : Binding α) : Prop :=
  ∃ look may must shards gs shards' gs' base, Tabled look spell shards gs ∧
    Joined spell read base shown gs ∧ Settled look spell may must true [] shards gs shards' gs' ∧
    Carried spell gs' inputs on base us b

theorem finish [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (handled : Handled inst inner rules marks spell)
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell read base shown gs.val)
    (bounds : plan.bounds = true) (free : plan.numbers.val = [])
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (carried : Carried spell r.2.2.1.val inputs on base us b) :
    Finish spell inputs on read shown us b := by
  have done_ := (bald_resolve_assign.settled finds idle (binds static_ handled) few tabled ran).1
  rw [bounds,free] at done_
  exact ⟨_,_,_,_,_,_,_,_,tabled,joined,done_,carried⟩

theorem Finish.single (fin : Finish spell inputs on read shown us b)
    {x y n} (mx : x ∈ b.globals) (my : y ∈ b.globals) (sx : Spells x n) (sy : Spells y n) :
    x = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,done_,carried⟩ := fin
  obtain ⟨j,hj⟩ := List.getElem?_of_mem mx
  obtain ⟨k,hk⟩ := List.getElem?_of_mem my
  obtain ⟨_,a,u⟩ := (carried.spells j n).mpr ⟨_,hj,sx⟩
  obtain ⟨_,c,v⟩ := (carried.spells k n).mpr ⟨_,hk,sy⟩
  obtain rfl := BindFinish.once done_.tabled a c (u.trans v.symm)
  exact Option.some.inj (hj.symm.trans hk)

/-- Exact provider or the GNU exception, with a rank in either case. -/
def AtSource (n : List Nat) (f j : Nat) (defn : Definition) : Prop :=
  (Three n ∧ defn = .LinkerDefined) ∨
  (¬Three n ∧ ∃ s, defn = .Section s ∧ (show Std.U32 from s.file).val = f ∧
    (show Std.U32 from s.sym).val = j)

theorem Finish.row (fin : Finish spell inputs on read shown us b)
    {sh} (small : sh < 16) (occ : Occurs inputs (on sh) infos route sh)
    (walk : Reached inputs (on sh) infos read (shown sh))
    {p} (place : p ∈ places (on sh) inputs.files.val.length)
    {u} (parsed : us[p.1]? = some u)
    {h s} (here : shown sh (nameAt (on sh) p) = some h)
    (rank : h.rank = 3#u8) (defn : h.def = .Section s) :
    ∃ x, b.of us p.1 ((on sh).at_ p.1 p.2).symbol.val = some x ∧ x ∈ b.globals ∧
      Spells x (spelling infos (on sh) p) ∧ x.rank = 3#u8 ∧
      AtSource (spelling infos (on sh) p) s.file.val s.sym.val x.def := by
  obtain ⟨_,_,_,_,_,_,_,_,tabled,joined,done_,carried⟩ := fin
  obtain ⟨⟨g,before,same,old,_⟩,y,atY,nm,after⟩ :=
    BindFinish.spelt joined occ tabled walk.called done_ place here
  obtain ⟨x,of_,atX,is,rx,_,bytes,read_,eq⟩ := carried.of small place parsed atY
  refine ⟨x,of_,List.mem_of_getElem? atX,⟨_,read_,eq.trans nm⟩,?_⟩
  rw [rx,is]
  by_cases three : Three (spelling infos (on sh) p)
  · obtain ⟨_,at_,linker,r⟩ := done_.own rfl _ three
    obtain rfl := Option.some.inj (after.symm.trans at_)
    exact ⟨r,.inl ⟨three,by rw [linker]; rfl⟩⟩
  · obtain ⟨_,at_,d,r⟩ := done_.object _ _ (fun _ => three) rfl before (by rw [old,rank]; decide)
    obtain rfl := Option.some.inj (after.symm.trans at_)
    refine ⟨r.trans (old.trans rank),.inr ⟨three,?_⟩⟩
    rw [d]
    rw [defn] at same
    generalize g.def = a at same ⊢
    cases same with
    | placed file sym => exact ⟨_,rfl,by rw [file],by rw [sym]⟩

/-- Direct input and shard contracts only, with no oracle or report. -/
structure Run (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat)
    (inputs : Inputs (σ := ρ)) (on : Nat → Contents) (infos : Nat → FileInfo) (route : List Nat → Nat)
    (read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat)
    (shown : Nat → Nat → Option (Walk.Global (σ := ρ))) (raw : List ByteArray)
    (us : List (Parsed α)) (m : Match) (b : Binding α) (fs : Array SystemLink.ObjectFile) : Prop where
  gnu : inputs.policy.lld_duplicates = false
  small : ∀ n, route n < 16
  direct : ∀ sh < 16, DirectRows inputs (on sh) infos us m raw fs
  occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh
  walks : ∀ sh < 16, Reached inputs (on sh) infos read (shown sh)
  finished : Finish spell inputs on read shown us b

/-- Coverage includes every nonlocal reference to the name. -/
theorem Run.cover (r : Run spell inputs on infos route read shown raw us m b fs)
    {f j : Nat} {z : Symbol} (lt : f < fs.size)
    (row : (infos f).symbols[j]? = some z) (one : z.binding = 1) (defn : z.sect ≠ 0)
    (sole : ∀ a i, DriverStrongHome.Strong fs (CoreLink.ofLetters z.name) a i → a = f ∧ i = j)
    {a i : Nat} {y : Symbol} (valid : a < fs.size) (use : (infos a).symbols[i]? = some y)
    (global : y.binding ≠ 0) (nm : y.name = z.name) :
    ∃ x, b.of us a i = some x ∧ x ∈ b.globals ∧ Spells x z.name ∧ x.rank = 3#u8 ∧ AtSource z.name f j x.def := by
  have small := r.small y.name
  have direct := r.direct _ small
  have occ := r.occurs _ small
  have walk := r.walks _ small
  obtain ⟨p,place,file,num,sp⟩ := place_of occ (direct.size ▸ valid) use global rfl
  have spelled := sp.trans nm
  obtain ⟨h,s,here,rank,d,hf,hj⟩ := direct.walk occ walk r.gnu place row spelled one defn lt sole
  have inside : p.1 < us.length := by rw [file,← direct.length,← direct.rows.size]; exact valid
  have hit := r.finished.row small occ walk place (List.getElem?_eq_getElem inside) here rank d
  rw [num,file,spelled,hf,hj] at hit
  exact hit

#print axioms finish
#print axioms Finish.single
#print axioms Finish.row
#print axioms Run.cover
end DriverResolvedStrong
