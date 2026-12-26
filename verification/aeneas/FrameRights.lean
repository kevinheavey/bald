import FrameDrawn
import FrameOwn
import FramePlt

/-! All fragments that the collector passes on are what `FrameTaken.taken_lists` asks for, if each comes from a record of the inputs as `Comes` says. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open SystemLink.Meaning (Case)
open FrameBody (Frag)
open SystemLink.Frames (Piece)
open FrameGather (isFde Item)
open FrameServed (frag ident)
open FrameTaken FrameOwn
open FrameDrawn (Got)
namespace FrameRights
variable {σ : Type} [_root_.bald_eh_frame_collect.Foreign σ] {K : Type} [DecidableEq K]
variable {τ : Type} [Foreign τ] [Calls τ]
variable {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := σ)} {out : List (Item K × Nat)}

/-- The record of the inputs that a fragment is taken from. For a description, its header and the relocation of its code, too. -/
structure Origin where
  input : Nat
  record : SystemLink.Frames.Record
  header : SystemLink.Frames.Record
  code : SystemLink.Reloc

/-- The collector has the record `o` as `x`. `Says k i h` means that `k` is the key of the header `h` in input `i`. -/
structure Comes (cs : Case) (c : FragContext (σ := τ)) (Says : K → Nat → SystemLink.Frames.Record → Prop) (x : Item K) (o : Origin) : Prop where
  read : ∃ (s : InputFrames (σ := τ)) (all : Array SystemLink.Frames.Record), Read cs c o.input s ∧ s.id = ident x.file ∧ SystemLink.Frames.records (cs.data o.input) = .ok all ∧
    o.record ∈ all ∧ o.header ∈ all ∧ Reaches cs c o.input s o.record
  start : x.record.in_off.val = o.record.start
  size : x.record.len.val = o.record.size
  header : o.header.cie = none ∧ Says x.key o.input o.header
  cie : isFde x.record = false → x.record.kind = .Cie ∧ o.header = o.record
  fde : isFde x.record = true → x.record.pc_enc = 0x1b#u8 ∧ Usual cs o.input o.record o.header o.code ∧ SystemLink.Frames.extent (cs.data o.input).data 0x1b (o.record.start+8) ≠ .ok 0

/-- What the layout does with the section. -/
structure Placed (cs : Case) (c : FragContext (σ := τ)) (base : Nat) (frags : List Frag) : Prop where
  address : c.osec.addr.val+c.layout.eh.base.val = base
  carried : c.layout.eh.frags.val = frags
  near : ∀ f ∈ frags, f.out_off.val+f.len.val < 2^32-4 ∧ base+f.out_off.val+f.len.val < 2^64
  fixed : ∀ f ∈ frags, cs.constant (base+f.out_off.val) f.len.val 4 = true

variable {cs : Case} {c : FragContext (σ := τ)} {base : Nat} {Says : K → Nat → SystemLink.Frames.Record → Prop}

/-- What `info` says about a description. -/
structure Tells (cs : Case) (k : Known τ) (o : Origin) (y : FrameTaken.Says) : Prop where
  entry : k.entry = some y
  input : k.input = o.input
  record : k.record = o.record
  header : y.header = o.header
  encoding : y.encoding = 0x1b
  size : SystemLink.Frames.extent (cs.data o.input).data 0x1b (o.record.start+8) = .ok y.size
  code : ∃ symbol : Nat, (y.start.val : Int) = ((symbol : Int)+o.code.addend) % 2^64 ∧
    cs.stands (cs.link.key cs.program.atoms[o.input]!.file o.code.symbol) symbol o.code.addend (cs.plan.kind (cs.link.key cs.program.atoms[o.input]!.file o.code.symbol) != 3) = true

/-- **Each fragment is a header or a description of the inputs.** -/
theorem rights (made : FrameGather.Collected eh out) (linked : FrameGather.Linked out) (placed : Placed cs c base (eh.frags.val.map frag))
    (twins : ∀ k i h j t, Says k i h → Says k j t → FrameTwins.Twin cs i h j t) {origin : Item K → Origin} (comes : ∀ e ∈ out, Comes cs c Says e.1 (origin e.1))
    (some_ : out ≠ []) :
    ∃ info : Frag → Known τ, (∀ f ∈ eh.frags.val.map frag, Known.Right cs c base info f) ∧
      ∀ (n : Nat) x m g, out[n]? = some (x,m) → eh.frags.val[n]? = some g →
        if isFde x.record then ∃ y, Tells cs (info (frag g)) (origin x) y else (info (frag g)).entry = none ∧ (info (frag g)).input = (origin x).input ∧ (info (frag g)).record = (origin x).record := by
  have len := made.frags.length_eq
  have pair {n : Nat} {x : Item K} {m : Nat} {g : Got} (hx : out[n]? = some (x,m)) (hg : eh.frags.val[n]? = some g) : FrameGather.Draws g (x,m) := by
    obtain ⟨a,ha⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp hg
    have := (List.forall₂_iff_get.mp made.frags).2 n b a
    simpa [ha,hb] using this
  have mem {n : Nat} {g : Got} (hg : eh.frags.val[n]? = some g) : frag g ∈ eh.frags.val.map frag := List.mem_map_of_mem (List.mem_of_getElem? hg)
  have from_ {n : Nat} {x : Item K} {m : Nat} (hx : out[n]? = some (x,m)) : Comes cs c Says x (origin x) := comes _ (List.mem_of_getElem? hx)
  -- No two fragments are the same.
  have once {n m : Nat} {g h : Got} (hg : eh.frags.val[n]? = some g) (hh : eh.frags.val[m]? = some h) (same : frag g = frag h) : n = m := by
    have positive {n : Nat} {g : Got} (hg : eh.frags.val[n]? = some g) : 0 < g.len.val := by
      have lt := (List.getElem?_eq_some_iff.mp hg).1
      obtain ⟨⟨x,m⟩,hx⟩ : ∃ x, out[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      have co := from_ hx
      generalize origin x = o at co
      obtain ⟨_,all,_,_,run,mo,_⟩ := co.read
      have := (SystemLink.Frames.sizes run _ mo).1
      have : g.len.val = x.record.len.val := congrArg UScalar.val (pair hx hg).2.2.1
      have := co.size
      omega
    have off : g.out_off.val = h.out_off.val := congrArg (fun f : Frag => f.out_off.val) same
    have := positive hg
    have := positive hh
    rcases Nat.lt_trichotomy n m with lt | e | gt
    · have := FrameDrawn.before made lt hg hh; omega
    · exact e
    · have := FrameDrawn.before made gt hh hg; omega
  have fact {n : Nat} {x : Item K} {m : Nat} {g : Got} {o : Origin} (hx : out[n]? = some (x,m)) (hg : eh.frags.val[n]? = some g) (co : Comes cs c Says x o) :
      (frag g).in_off.val = o.record.start ∧ (frag g).len.val = o.record.size := by
    have d := pair hx hg
    exact ⟨(congrArg UScalar.val d.2.1).trans co.start,(congrArg UScalar.val d.2.2.1).trans co.size⟩
  have one {n : Nat} {x : Item K} {m : Nat} {g : Got} (hx : out[n]? = some (x,m)) (hg : eh.frags.val[n]? = some g) (no : isFde x.record = false) :
      ∃ k : Known τ, k.entry = none ∧ Header cs c base k.input (frag g) k.record k.data ∧ Says x.key k.input k.record ∧ k.input = (origin x).input ∧ k.record = (origin x).record := by
    have co := from_ hx
    generalize origin x = o at co ⊢
    obtain ⟨s,all,read,sid,run,mo,_,reaches⟩ := co.read
    obtain ⟨a,b⟩ := fact hx hg co
    obtain ⟨plain,same⟩ := co.cie no
    have d := pair hx hg
    have near := placed.near _ (mem hg)
    have kind : (frag g).kind = .Cie 0#u32 := by
      have := d.2.2.2
      simp only [no,Bool.false_eq_true,ite_false] at this
      obtain ⟨z,isz,zero⟩ := this
      have := zero plain
      subst this
      simp only [frag,isz,FrameServed.kind]
    obtain ⟨data,_,header⟩ := FrameOwn.header read run mo reaches (same ▸ co.header.1) (f := frag g) (sid.trans (congrArg ident d.1.symm)) kind a b placed.address (by omega)
      (placed.fixed _ (mem hg))
    exact ⟨⟨o.input,o.record,data,none⟩,rfl,header,same ▸ co.header.2,rfl,rfl⟩
  obtain ⟨blank⟩ : Nonempty (Known τ) := by
    obtain ⟨⟨x,m⟩,hx⟩ : ∃ e, out[0]? = some e := ⟨_,List.getElem?_eq_getElem (List.length_pos_of_ne_nil some_)⟩
    have no : isFde x.record = false := by
      cases h : isFde x.record with
      | false => rfl
      | true => have := (linked 0 x m hx).2; rw [h] at this; simp at this
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨k,_⟩ := one hx (List.getElem?_eq_getElem (by omega)) no
    exact ⟨k⟩
  have headers : ∀ f : Frag, ∃ k : Known τ, ∀ (n : Nat) x m g, out[n]? = some (x,m) → eh.frags.val[n]? = some g → f = frag g → isFde x.record = false →
      k.entry = none ∧ Header cs c base k.input f k.record k.data ∧ Says x.key k.input k.record ∧ k.input = (origin x).input ∧ k.record = (origin x).record := by
    intro f
    by_cases any : ∃ (n : Nat) (x : Item K) (m : Nat) (g : Got), out[n]? = some (x,m) ∧ eh.frags.val[n]? = some g ∧ f = frag g ∧ isFde x.record = false
    · obtain ⟨n,x,m,g,hx,hg,rfl,no⟩ := any
      obtain ⟨k,facts⟩ := one hx hg no
      refine ⟨k,fun n' x' m' g' hx' hg' e _ => ?_⟩
      obtain rfl := once hg hg' e
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hx'))
      exact facts
    · exact ⟨blank,fun n x m g a b c d => absurd ⟨n,x,m,g,a,b,c,d⟩ any⟩
  choose hd hds using headers
  have entries : ∀ f : Frag, ∃ k : Known τ, ∀ (n : Nat) x m g, out[n]? = some (x,m) → eh.frags.val[n]? = some g → f = frag g → isFde x.record = true →
      ∃ (y : FrameTaken.Says) (q : Nat) (z : Item K) (l : Nat) (h : Got), Tells cs k (origin x) y ∧ out[q]? = some (z,l) ∧ eh.frags.val[q]? = some h ∧ isFde z.record = false ∧
        Entry cs c base k.input f k.record k.data (frag h) y.header (hd (frag h)).data y.back y.start y.size y.encoding 4 := by
    intro f
    by_cases any : ∃ (n : Nat) (x : Item K) (m : Nat) (g : Got), out[n]? = some (x,m) ∧ eh.frags.val[n]? = some g ∧ f = frag g ∧ isFde x.record = true
    · obtain ⟨n,x,m,g,hx,hg,rfl,yes⟩ := any
      have co := from_ hx
      generalize same_ : origin x = o at co
      obtain ⟨s,all,read,sid,run,mo,mh,reaches⟩ := co.read
      obtain ⟨a,b⟩ := fact hx hg co
      obtain ⟨enc,usual,_⟩ := co.fde yes
      have d := pair hx hg
      have near := placed.near _ (mem hg)
      obtain ⟨z,h,g',hz,no,key,hh,_,hg',order⟩ := FrameDrawn.owner made linked hx yes
      obtain rfl : g = g' := Option.some.inj (hg.symm.trans hg')
      obtain ⟨_,header,said,_⟩ := hds (frag h) m z m h hz hh rfl no
      have twin := twins _ _ _ _ _ co.header.2 (key ▸ said)
      obtain ⟨id,kind,is⟩ : ∃ id : Std.U32, (frag g).kind = .Fde id 0x1b#u8 ∧ id.val = m := by
        have := d.2.2.2
        simp only [yes,ite_true] at this
        obtain ⟨id,isId,is⟩ := this
        exact ⟨id,by simp only [frag,isId,FrameServed.kind,enc],is⟩
      have named : c.layout.eh.frags.val[id.val]? = some (frag h) := by rw [placed.carried,is,List.getElem?_map,hh]; rfl
      have positive := (SystemLink.Frames.sizes run _ mo).1
      obtain ⟨data,back,start,size,symbol,_,entry,extent,code,stands⟩ := FrameOwn.entry read run mo mh co.header.1 usual reaches (f := frag g) (sid.trans (congrArg ident d.1.symm)) kind named order
        (by omega) a b placed.address (by omega) (placed.fixed _ (mem hg)) header twin
      subst same_
      refine ⟨⟨(origin x).input,(origin x).record,data,some ⟨back,start,size,(origin x).header,0x1b⟩⟩,fun n' x' m' g'' hx' hg'' e _ => ?_⟩
      obtain rfl := once hg hg'' e
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hx'))
      exact ⟨_,m,z,m,h,⟨rfl,rfl,rfl,rfl,rfl,extent,symbol,code,stands⟩,hz,hh,no,entry⟩
    · exact ⟨blank,fun n x m g a b c d => absurd ⟨n,x,m,g,a,b,c,d⟩ any⟩
  choose fd fds using entries
  let info : Frag → Known τ := fun f => match f.kind with | .Cie _ => hd f | .Fde .. => fd f
  have pick {n : Nat} {x : Item K} {m : Nat} {g : Got} (hx : out[n]? = some (x,m)) (hg : eh.frags.val[n]? = some g) :
      info (frag g) = if isFde x.record then fd (frag g) else hd (frag g) := by
    have := (pair hx hg).2.2.2
    by_cases yes : isFde x.record = true
    · simp only [yes,ite_true] at this ⊢
      obtain ⟨id,isId,_⟩ := this
      have : (frag g).kind = .Fde id x.record.pc_enc := by simp only [frag,isId,FrameServed.kind]
      simp only [info,this]
    · simp only [yes,Bool.false_eq_true,ite_false] at this ⊢
      obtain ⟨z,isz,_⟩ := this
      have : (frag g).kind = .Cie z := by simp only [frag,isz,FrameServed.kind]
      simp only [info,this]
  refine ⟨info,fun f mf => ?_,fun n x m g hx hg => ?_⟩
  · obtain ⟨n,x,m,g,hx,hg,rfl,_⟩ := FrameDrawn.drawn made mf
    unfold Known.Right
    rw [pick hx hg]
    by_cases yes : isFde x.record = true
    · obtain ⟨y,q,z,l,h,tells,hz,hh,no,entry⟩ := fds _ n x m g hx hg rfl yes
      simp only [yes,ite_true,tells.entry]
      have there := pick hz hh
      simp only [no,Bool.false_eq_true,ite_false] at there
      refine ⟨frag h,by rw [placed.carried]; exact mem hh,by rw [there]; exact (hds _ q z l h hz hh rfl no).1,4,?_⟩
      rw [there]; exact entry
    · have no : isFde x.record = false := by simpa using yes
      obtain ⟨a,b,_⟩ := hds _ n x m g hx hg rfl no
      simp only [no,Bool.false_eq_true,ite_false,a]
      exact b
  · rw [pick hx hg]
    by_cases yes : isFde x.record = true
    · obtain ⟨y,_,_,_,_,tells,_⟩ := fds _ n x m g hx hg rfl yes
      simp only [yes,ite_true]; exact ⟨y,tells⟩
    · have no : isFde x.record = false := by simpa using yes
      simp only [no,Bool.false_eq_true,ite_false]
      obtain ⟨a,_,_,b,d⟩ := hds _ n x m g hx hg rfl no
      exact ⟨a,b,d⟩

/-- The kept function `d` of the claim is the description `o`. -/
structure Kept (cs : Case) (d : SystemLink.Stages.Described) (o : Origin) : Prop where
  input : o.input = d.atom
  record : o.record = d.record
  header : o.header = d.header
  encoding : d.encoding = 0x1b
  size : SystemLink.Frames.extent (cs.data d.atom).data 0x1b (d.record.start+8) = .ok d.size
  some_ : 0 < d.size
  /-- The symbol that the record names is in the code of `d`, which has no other address for its callers. -/
  code : ∀ symbol : Nat, cs.stands (cs.link.key cs.program.atoms[o.input]!.file o.code.symbol) symbol o.code.addend
      (cs.plan.kind (cs.link.key cs.program.atoms[o.input]!.file o.code.symbol) != 3) = true →
    SystemLink.Stages.Listing.codeOf cs d = some (((symbol : Int)+o.code.addend) % 2^64).toNat

theorem rules (b : ByteArray) (cie p : Nat) : ∃ n, SystemLink.Frames.instructions b cie 0x1b p = .ok n := by
  refine ⟨if Relr.Elf.bytes b (cie+9) == 0 then p+8+2*4-p else (SystemLink.Frames.leb b (p+8+2*4)).2+(SystemLink.Frames.leb b (p+8+2*4)).1-p,?_⟩
  change (if Relr.Elf.bytes b (cie+9) == 0 then Except.ok (p+8+2*4-p) else Except.ok ((SystemLink.Frames.leb b (p+8+2*4)).2+(SystemLink.Frames.leb b (p+8+2*4)).1-p)) = _
  split <;> rfl

omit [DecidableEq K] in
theorem found {info : Frag → Known τ} {frags : List Frag} {d : SystemLink.Stages.Described} {o : Origin} {x : Item K} (kept : Kept cs d o) (comes : Comes cs c Says x o)
    (fde : isFde x.record = true) {f : Frag} (mem : f ∈ frags) {y : FrameTaken.Says} (tells : Tells cs (info f) o y) {a : Nat} (at_ : a = base+f.out_off.val) :
    Found cs base info frags d a f y := by
  have usual := (comes.fde fde).2.1
  have owner := usual.owner
  have size := tells.size
  rw [kept.input,kept.record,kept.size] at size
  rw [kept.record,kept.header] at owner
  refine ⟨mem,tells.entry,at_,tells.input.trans kept.input,tells.record.trans kept.record,tells.header.trans kept.header,tells.encoding.trans kept.encoding.symm,
    (Except.ok.inj size).symm,kept.some_,owner,?_,?_⟩
  · rw [kept.encoding]; exact rules _ _ _
  · obtain ⟨symbol,is,stands⟩ := tells.code
    rw [kept.code symbol stands,← is]; rfl

omit [DecidableEq K] in
/-- The search table has a row for each description. -/
theorem counted (made : FrameGather.Collected eh out) {info : Frag → Known τ} {origin : Item K → Origin} (comes : ∀ e ∈ out, Comes cs c Says e.1 (origin e.1))
    (tells : ∀ (n : Nat) x m g, out[n]? = some (x,m) → eh.frags.val[n]? = some g →
      if isFde x.record then ∃ y, Tells cs (info (frag g)) (origin x) y else (info (frag g)).entry = none ∧ (info (frag g)).input = (origin x).input ∧ (info (frag g)).record = (origin x).record) :
    ((eh.frags.val.map frag).flatMap fun f => (info f).rows).length = eh.fde_count.val := by
  rw [made.fdes]
  have len := made.frags.length_eq
  have both : List.Forall₂ (fun g (e : Item K × Nat) => (info (frag g)).rows.length = if isFde e.1.record then 1 else 0) eh.frags.val out := by
    refine List.forall₂_iff_get.mpr ⟨len,fun n a b => ?_⟩
    have hx : out[n]? = some ((out[n]).1,(out[n]).2) := List.getElem?_eq_getElem b
    have := tells n _ _ _ hx (List.getElem?_eq_getElem a)
    have co := comes _ (List.getElem_mem b)
    simp only [List.get_eq_getElem]
    by_cases yes : isFde (out[n]).1.record = true
    · simp only [yes,ite_true] at this ⊢
      obtain ⟨y,ts⟩ := this
      have some_ : y.size ≠ 0 := fun h => (co.fde yes).2.2 (h ▸ ts.size)
      simp [Known.rows,ts.entry,FrameWriter.row,some_]
    · simp only [yes,Bool.false_eq_true,ite_false] at this ⊢
      simp [Known.rows,this.1]
  clear len tells comes made
  generalize eh.frags.val = gs at both
  induction both with
  | nil => rfl
  | @cons g e gs es one more ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,ih,one,List.filter_cons]
    split <;> simp [Nat.add_comm]

section
open FrameSections (bytes place)
open FrameStored (IsFile)
open bald_output_apply_eh (write_eh_frame)
open SystemLink.Stages (Described Listing Starts Disjoint spans Span)
/-- `x` is what the claim calls the fragment `g`, which the collector has as `y`. -/
def Called (cs : Case) (base : Nat) (o : Origin) (fde : Bool) (g : Got) (x : Piece) : Prop := x.size = g.len.val ∧
  if fde then ∃ (size symbol : Nat), x.row = some ⟨(((symbol : Int)+o.code.addend) % 2^64).toNat,size,base+g.out_off.val⟩ ∧
    SystemLink.Frames.extent (cs.data o.input).data 0x1b (o.record.start+8) = .ok size ∧
    cs.stands (cs.link.key cs.program.atoms[o.input]!.file o.code.symbol) symbol o.code.addend (cs.plan.kind (cs.link.key cs.program.atoms[o.input]!.file o.code.symbol) != 3) = true
  else x.row = none

variable {ρ : Type} [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ]

theorem lined_join : ∀ {a b : List Frag} {n : Nat}, FrameFilled.Lined n a → FrameFilled.Lined (n+(a.map (·.len.val)).sum) b → FrameFilled.Lined n (a ++ b)
  | [], _, _, _, h => by simpa using h
  | f :: a, b, n, ⟨at_,rest⟩, h => ⟨at_,lined_join rest (by rw [List.map_cons,List.sum_cons,← Nat.add_assoc] at h; exact h)⟩

theorem among {α β : Type} {R : α → β → Prop} {as_ : List α} {bs : List β} (h : List.Forall₂ R as_ bs) : ∀ b ∈ bs, ∃ a ∈ as_, R a b := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro b m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨a,ma,h⟩ := ih b m
      exact ⟨a,List.mem_cons_of_mem _ ma,h⟩

/-- A header of the inputs without relocations that has the bytes of the usual one keeps them. -/
theorem usual {cs : Case} {c : FragContext (σ := τ)} {base i : Nat} {f : Frag} {r : SystemLink.Frames.Record} {d : Data τ} (h : Header cs c base i f r d) (none_ : r.relocs = #[])
    (size : r.size = 24) (same : ∀ q (lt : q < 24), Relr.Elf.bytes (cs.data i).data (r.start+q) = (PltRecord.header false)[q].val) {o : List Std.U8} (is : isHeader f d o) :
    o = PltRecord.header false := by
  have long_ := h.sized
  refine List.ext_getElem? fun q => ?_
  rw [is.other q (fun h => h) fun j y row k at_ v n what => by
    obtain ⟨x,m,_⟩ := h.none_else j y row k at_ v n what
    rw [none_] at m; simp at m]
  by_cases lt : q < 24
  · have := h.input q (by omega)
    rw [same q lt] at this
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem lt]
    exact congrArg some (UScalar.eq_of_val_eq this.symm)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (Nat.le_of_not_lt lt)]

/-- Bald's own records for its PLT, behind those of the inputs (`n`). `ps` are the plans in the layout, the last one first. A link without a PLT has none. A plan without a header
of its own uses one of the inputs that has the usual bytes and no relocations. -/
structure Plt (cs : Case) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)) (osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ))
    (eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := σ)) (out : List (Item K × Nat)) (origin : Item K → Origin) (ps : List FramePlans.Plan) : Prop where
  linked : ps ≠ [] → FramePlt.Linked ρ
  chain : FramePlans.Chain layout.eh.generated ps
  stack : FramePlt.Stack (eh.size.val-4) ps.reverse
  attached : ∀ p ∈ ps, FramePlt.Attached layout.eh osec layout.outsecs p
  reuse : ∀ p ∈ ps, p.fde.val = 0 → ∃ (n : Nat) (y : Item K) (m : Nat) (g : Got), out[n]? = some (y,m) ∧ eh.frags.val[n]? = some g ∧ isFde y.record = false ∧ g.out_off.val = p.cie.val ∧
    (origin y).record.relocs = #[] ∧ (origin y).record.size = 24 ∧
      ∀ q (_ : q < 24), Relr.Elf.bytes (cs.data (origin y).input).data ((origin y).record.start+q) = (PltRecord.header false)[q].val

open Classical in
/-- **From the collector to the claim about unwind data**: `made` and `linked` are what Bald's collector returns, whatever the sizes of the link. If each of its records
comes from the inputs as `Comes` says, and each kept function has one, the claim holds for the file after `write_eh_frame`. `ys` are Bald's own records for its PLT. -/
theorem rights_lists {par : bald_par.Par} {cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := ρ)} {preserve : Bool} {out_ image : FrameSections.Image}
    {files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := ρ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)}
    (given : FrameBody.Given par cache out_ files layout osec hdr c) (stored : FrameFields.Stored τ) (fixed : FrameWriter.Static c) (collect : FrameWriteRun.collects c = true)
    (made : FrameGather.Collected eh out) (linked : FrameGather.Linked out) (some_ : out ≠ []) {origin : Item K → Origin} {ps : List FramePlans.Plan} (plt : Plt cs layout osec eh out origin ps)
    (sizes : layout.eh.size.val = eh.size.val+FramePlt.total_ ps ∧ layout.eh.fde_count.val = eh.fde_count.val+ps.length)
    (placed : Placed cs c (osec.addr.val+layout.eh.base.val) (eh.frags.val.map frag)) (twins : ∀ k i h j t, Says k i h → Says k j t → FrameTwins.Twin cs i h j t)
    (comes : ∀ e ∈ out, Comes cs c Says e.1 (origin e.1)) (short : layout.eh.fde_count.val < 2^32)
    (low : osec.addr.val+layout.eh.base.val+layout.eh.size.val < 2^63 ∧ hdr.addr.val+4 < 2^63)
    (ran : write_eh_frame par cache preserve out_ files layout = ok (.Ok (),image)) (file : IsFile cs.bytes (bytes image))
    (mapped : FrameFilled.Mapped cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) layout.eh.size.val hdr.addr.val (place hdr) layout.eh.fde_count.val) :
    ∃ xs ys : List Piece, xs.length = out.length ∧ (∀ (n : Nat) y m g x, out[n]? = some (y,m) → eh.frags.val[n]? = some g → xs[n]? = some x →
        Called cs (osec.addr.val+layout.eh.base.val) (origin y) (isFde y.record) g x) ∧ List.Forall₂ (FramePlt.Spans layout.eh osec layout.outsecs) ps.reverse (spans ys) ∧
      SystemLink.Frames.total (xs ++ ys)+4 = layout.eh.size.val ∧ ∀ (_ : Disjoint (spans (xs ++ ys))) (_ : ∀ x ∈ spans (xs ++ ys), x.code < 2^63) {l : Listing} {ds : List Described} (_ : l.length = ds.length)
      (_ : ∀ x ∈ ds.zip l, ∃ (n : Nat) (y : Item K) (m : Nat) (g : Got), out[n]? = some (y,m) ∧ eh.frags.val[n]? = some g ∧ isFde y.record = true ∧
        x.2 = osec.addr.val+layout.eh.base.val+g.out_off.val ∧ Kept cs x.1 (origin y))
      (_ : cs.options.static = true → ∀ x ∈ cs.present, SystemLink.Frames.named (cs.data x.1) = true →
        Starts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) (xs ++ ys) (ds.zip l) x.1 x.2), l.Lists cs ds := by
  obtain ⟨info,right,tells⟩ := rights made linked placed twins comes some_
  obtain ⟨lined,length⟩ := FrameDrawn.sized made some_
  have len := made.frags.length_eq
  have carried := placed.carried
  have ends : ∀ f ∈ eh.frags.val.map frag, f.out_off.val+f.len.val ≤ eh.size.val-4 := fun f m => by
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    have := (FrameDrawn.ends made.tight).2 g mg
    have size := made.size
    rw [ite_eq_right some_] at size
    simp only [frag]; omega
  obtain ⟨rs,ys,strip,long_,many,spans_,owned,records_⟩ := FramePlt.owns plt.linked plt.chain plt.stack plt.attached (by omega) ends (cs := cs)
    (fun k m le => FramePlt.constant_part mapped.fixed (by omega) (by omega) (mapped.still k m le))
  have mine := FramePlt.strip_own strip
  have cut := FramePlt.strip_cut strip
  -- What each record is to be, for those of the inputs and for Bald's own.
  let S : Frag → List Std.U8 → Prop := fun f => if f ∈ eh.frags.val.map frag then (info f).shape f else FramePlt.says_ rs f
  let new : Frag → FrameBody.Rows := fun f => if f ∈ eh.frags.val.map frag then (info f).rows else FramePlt.rows_ rs f
  have agree : ∀ f ∈ eh.frags.val.map frag, S f = (info f).shape f ∧ new f = (info f).rows := fun f m => ⟨ite_eq_left m,ite_eq_left m⟩
  have apart : ∀ f ∈ rs.map FramePlt.Rec.frag, S f = FramePlt.says_ rs f ∧ new f = FramePlt.rows_ rs f := fun f m => by
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    have no : x.frag ∉ eh.frags.val.map frag := fun h => by have := ends _ h; have := cut x mx; omega
    exact ⟨ite_eq_right no,ite_eq_right no⟩
  have ownRecords := records_ (S := S) (new := new) (frags := eh.frags.val.map frag ++ rs.map FramePlt.Rec.frag) (fun r m => by
      obtain ⟨a,b⟩ := apart _ (List.mem_map_of_mem m)
      obtain ⟨x,y⟩ := mine r m
      exact ⟨List.mem_append_right _ (List.mem_map_of_mem m),fun o is => (x o).mp (by rwa [a] at is),b.trans y⟩) fun p m zero => by
    obtain ⟨n,y,k,g,hy,hg,no,at_,none_,size,same⟩ := plt.reuse p m zero
    have has : frag g ∈ eh.frags.val.map frag := List.mem_map_of_mem (List.mem_of_getElem? hg)
    refine ⟨frag g,List.mem_append_left _ has,at_,fun o is _ => ?_⟩
    have := tells n y k g hy hg
    simp only [no,Bool.false_eq_true,ite_false] at this
    obtain ⟨e,i,r⟩ := this
    have header := right _ has
    unfold Known.Right at header
    rw [e] at header
    rw [(agree _ has).1] at is
    unfold Known.shape at is
    rw [e] at is
    exact usual header (by rw [r]; exact none_) (by rw [r]; exact size) (by rw [i,r]; exact same) is
  have records := List.rel_append (Known.records (p := place osec+layout.eh.base.val) (all := eh.frags.val.map frag ++ rs.map FramePlt.Rec.frag) collect
    (by rw [carried]; exact fun f m => List.mem_append_left _ m) (by rw [carried]; exact agree) (by rw [carried]; exact right)) ownRecords
  rw [carried] at records
  have codes := FrameFilled.rows_of records
  have all_sum : ((eh.frags.val.map frag ++ rs.map FramePlt.Rec.frag).map (·.len.val)).sum = ((eh.frags.val.map frag).map (·.len.val)).sum+FramePlt.total_ ps := by
    rw [List.map_append,List.sum_append,FramePlt.strip_sum strip,long_]
  have each : ∀ {fs : List Frag} {zs : List Piece}, List.Forall₂ (fun f (z : Piece) => z.size = f.len.val) fs zs → SystemLink.Frames.total zs = (fs.map (·.len.val)).sum := by
    intro fs zs h
    induction h with
    | nil => rfl
    | cons a _ ih => simp only [SystemLink.Frames.total,List.map_cons,List.sum_cons] at ih ⊢; rw [a,ih]
  have whole := each (records.imp fun _ _ h => h.size)
  have lens : ∀ f ∈ eh.frags.val.map frag, ((info f).piece (osec.addr.val+layout.eh.base.val) f).size = f.len.val := by
    have := (Known.records (p := place osec+layout.eh.base.val) (all := eh.frags.val.map frag ++ rs.map FramePlt.Rec.frag) collect
      (by rw [carried]; exact fun f m => List.mem_append_left _ m) (by rw [carried]; exact agree) (by rw [carried]; exact right)).imp fun _ _ h => h.size
    rw [carried,List.forall₂_map_right_iff,List.forall₂_same] at this
    exact this
  refine ⟨(eh.frags.val.map frag).map fun f => (info f).piece (osec.addr.val+layout.eh.base.val) f,ys,by simp [len],fun n y m g x hy hg hx => ?_,spans_,by rw [whole,all_sum]; omega,fun disjoint small l ds list kept starts => ?_⟩
  · rw [List.getElem?_map,List.getElem?_map,hg] at hx
    simp only [Option.map_some,Option.some.injEq] at hx
    subst hx
    have := tells n y m g hy hg
    refine ⟨lens _ (List.mem_map_of_mem (List.mem_of_getElem? hg)),?_⟩
    split at this
    · rename_i yes
      obtain ⟨z,t⟩ := this
      obtain ⟨symbol,is,stands⟩ := t.code
      rw [ite_eq_left yes]
      refine ⟨z.size,symbol,?_,t.size,stands⟩
      simp only [Known.piece,t.entry,Option.map_some]
      rw [← is]; rfl
    · rename_i no
      rw [ite_eq_right no]
      simp only [Known.piece,this.1,Option.map_none]
  refine FrameTaken.taken_lists given stored fixed collect (by rw [carried]; exact right) (by rw [carried]; exact agree) (by rw [carried]; exact FramePlt.own_same owned apart)
    (by rw [carried]; exact ownRecords) ?_ short ⟨by omega,low.2,?_⟩ ran file mapped
    (by rw [carried]; exact lined_join lined (by have a := FramePlt.strip_lined strip; rw [length,Nat.add_sub_cancel] at a; rw [Nat.zero_add]; exact a)) (by rw [carried,all_sum]; omega) (by rw [carried]) disjoint list ?_ starts
  · rw [carried,List.flatMap_append,List.length_append,List.flatMap_congr fun f m => (agree f m).2,counted made comes tells,List.flatMap_congr fun f m => (apart f m).2,
      FramePlt.strip_rows strip,many]
    exact sizes.2.symm
  · intro r m
    rw [carried] at m
    have : (r.1.val,r.2.val) ∈ (spans ((eh.frags.val.map frag).map (fun f => (info f).piece (osec.addr.val+layout.eh.base.val) f) ++ ys)).map Span.row := by
      rw [← codes]; exact List.mem_map_of_mem (f := fun r : Std.U64 × Std.U64 => (r.1.val,r.2.val)) m
    obtain ⟨sp,msp,e⟩ := List.mem_map.mp this
    have a := small sp msp
    refine ⟨by have := congrArg Prod.fst e; simp only [Span.row] at this; omega,?_⟩
    have e := congrArg Prod.snd e
    simp only [Span.row] at e
    rw [SystemLink.Stages.spans_append] at msp
    rcases List.mem_append.mp msp with msp | msp
    · unfold spans at msp
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp (List.mem_filter.mp msp).1
      obtain ⟨x,mx,isx⟩ := List.mem_filterMap.mp mw
      obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mx
      obtain ⟨says_,_,rfl⟩ := Option.map_eq_some_iff.mp isx
      have := ends f mf
      simp only [SystemLink.Stages.spanOf] at e
      omega
    · obtain ⟨p,mp,code,site,rfl⟩ := among spans_ sp msp
      obtain ⟨_,hi⟩ := FramePlt.stack_in plt.stack p mp
      have total : FramePlt.total_ ps.reverse = FramePlt.total_ ps := by unfold FramePlt.total_; rw [List.map_reverse,List.sum_reverse]
      obtain ⟨own,e',a,b,ready⟩ := (plt.attached p (List.mem_reverse.mp mp)).ready
      have := ready.within
      simp only at e
      omega
  · intro x m
    obtain ⟨n,y,m',g,hx,hg,fde,at_,k⟩ := kept x m
    have := tells n y m' g hx hg
    simp only [fde,ite_true] at this
    obtain ⟨z,t⟩ := this
    exact ⟨frag g,z,by rw [carried]; exact found k (comes _ (List.mem_of_getElem? hx)) fde (List.mem_map_of_mem (List.mem_of_getElem? hg)) t at_⟩
end

#print axioms rights
#print axioms counted
#print axioms rights_lists
end FrameRights
