import DynRuntimeElf

/-! Materialize static TLS from the post-relocation image, including
pointers in .tdata. Bytes beyond p_filesz come from zero-fill even when
other file data or relocations follow the template. -/
namespace Relr.Dynamic.Runtime
open Mapping Elf Store Mixed

def postTemplate (m : File) (bias : Nat) (s : Segment) : List Nat :=
  read m (bias+s.vaddr) s.filesz ++ List.replicate (s.memsz-s.filesz) 0

theorem post_size (m : File) (bias : Nat) (s : Segment) (h : s.filesz ≤ s.memsz) :
    (postTemplate m bias s).length = s.memsz := by
  simp only [postTemplate,List.length_append,List.length_replicate,read_length]
  omega

theorem post_byte (m : File) (bias : Nat) (s : Segment) (i : Nat) (hi : i < s.memsz) :
    (postTemplate m bias s)[i]? =
      some (if i < s.filesz then m (bias+s.vaddr+i) else 0) := by
  by_cases h : i < s.filesz
  · have len : i < (read m (bias+s.vaddr) s.filesz).length := by simpa
    rw [postTemplate,List.getElem?_append_left len,List.getElem?_eq_getElem len,read_at,if_pos h]
  · rw [postTemplate,List.getElem?_append_right (by simp; omega),read_length,
      List.getElem?_replicate,if_pos (by omega),if_neg h]

variable {cfg : Config} {root : Image} {files : List Image}

namespace Group

def refreshBlock (g : Group cfg root files) (pair : NameBytes × Tls.Block) :
    Except String Tls.Block :=
  match g.os.find? (fun o => o.dir.soname == pair.1) with
  | none => .error "missing PT_TLS owner"
  | some o =>
    match o.dir.ss.find? (fun s => s.kind == 7) with
    | none => .error "missing TLS template"
    | some s =>
      if s.filesz ≤ s.memsz ∧ s.memsz = pair.2.init.length ∧ pair.2.tp = cfg.tp ∧
          cfg.tls pair.1 = some (pair.2.id,pair.2.delta) then
        .ok {pair.2 with init := postTemplate (g.mem []) o.src.bias s}
      else .error "inconsistent static TLS placement"

def blocks (g : Group cfg root files) : Except String (List Tls.Block) := do
  let bs ← g.tlsRows.reduceOption.mapM g.refreshBlock
  if Tls.layout bs then return bs else throw "invalid post-relocation TLS layout"

variable {g : Group cfg root files} {bs : List Tls.Block} {x old : Tls.Block}
    {owner : NameBytes}

theorem checked_blocks (ok : g.blocks = .ok bs) :
    Tls.layout bs ∧ g.tlsRows.reduceOption.mapM g.refreshBlock = .ok bs := by
  unfold blocks at ok
  obtain ⟨ys,hy,ok⟩ := Dir.bound ok
  split at ok
  · cases ok; exact ⟨by assumption,hy⟩
  · cases ok

structure Physical (g : Group cfg root files) (owner : NameBytes)
    (old x : Tls.Block) : Prop where
  tp : x.tp = cfg.tp
  place : cfg.tls owner = some (x.id,x.delta)
  same : x.tp = old.tp ∧ x.id = old.id ∧ x.delta = old.delta ∧ x.init.length = old.init.length
  source : ∃ o ∈ g.os, o.dir.soname = owner ∧ ∃ s ∈ o.dir.ss, s.kind = 7 ∧
    s.filesz ≤ s.memsz ∧ x.init.length = s.memsz ∧ x.init = postTemplate (g.mem []) o.src.bias s

private theorem refreshed (ok : g.refreshBlock (owner,old) = .ok x) :
    Physical g owner old x := by
  unfold refreshBlock at ok
  split at ok
  · cases ok
  rename_i o ho
  split at ok
  · cases ok
  rename_i s hs
  split at ok
  · rename_i h
    cases ok
    obtain ⟨name,pre,post,ord,_⟩ := List.find?_eq_some.mp ho
    obtain ⟨kind,before,after,segs,_⟩ := List.find?_eq_some.mp hs
    have len := post_size (g.mem []) o.src.bias s h.1
    exact ⟨h.2.2.1,h.2.2.2,⟨rfl,rfl,rfl,len.trans h.2.1⟩,
      ⟨o,by rw [ord]; simp,eq_of_beq name,s,by rw [segs]; simp,eq_of_beq kind,h.1,len,rfl⟩⟩
  · cases ok

/-- Every accepted block reads the full initialized prefix from relocated
memory, with the remainder zeroed. Installation preserves every byte. -/
theorem initialized (ok : g.blocks = .ok bs) (hx : x ∈ bs) (m : File) :
    ∃ name original, (name,original) ∈ g.tlsRows.reduceOption ∧ Physical g name original x ∧
      read (Tls.initialMemory m bs) x.base x.init.length = x.init := by
  obtain ⟨layout,trace⟩ := checked_blocks ok
  obtain ⟨len,index⟩ := Dir.mapped trace
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  have h : i < g.tlsRows.reduceOption.length := by
    rw [← len]
    exact (List.getElem?_eq_some.mp hi).choose
  obtain ⟨⟨name,y⟩,he⟩ : ∃ z, g.tlsRows.reduceOption[i]? = some z :=
    ⟨_,List.getElem?_eq_getElem h⟩
  obtain ⟨z,hz,actual⟩ := index _ _ he
  rw [hi] at hz
  cases hz
  exact ⟨name,y,List.mem_iff_getElem?.mpr ⟨i,he⟩,refreshed actual,Tls.initialized layout hx m⟩

/-- An ordinary pointer relocated inside the initialized prefix is copied
byte-for-byte into the installed thread block. -/
theorem pointer (ok : g.blocks = .ok bs) (hx : x ∈ bs) (m : File)
    {bias off value : Nat} {s : Segment}
    (init : x.init = postTemplate (g.mem []) bias s)
    (fit : off+8 ≤ s.filesz)
    (slot : Cell.mk (bias+s.vaddr+off) (.data (word value)) ∈ g.batches.join) :
    read (Tls.initialMemory m bs) (x.base+off) 8 = word value := by
  have wr := effect g.safe (mapped g.os) (if cfg.policy == .noCache then [] else []) _ slot
  simp only [Cell.size,width,content] at wr
  change read (g.mem []) (bias+s.vaddr+off) 8 = word value at wr
  rw [← wr]
  have inst := Tls.initialized (checked_blocks ok).1 hx m
  rw [init] at inst
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [read_length] at hi
  have pos : off+i < (read (g.mem []) (bias+s.vaddr) s.filesz).length := by simp; omega
  have pos' : off+i < (postTemplate (g.mem []) bias s).length := by
    simp only [postTemplate,List.length_append]; omega
  have h := congrArg (fun ys => ys[off+i]?) inst
  dsimp only at h
  rw [List.getElem?_eq_getElem (by rw [read_length]; exact pos'),read_at,
    postTemplate,List.getElem?_append_left pos,List.getElem?_eq_getElem pos,read_at,
    Option.some.injEq] at h
  simpa only [read_at,Nat.add_assoc] using h

private theorem lookup_mem {mods : Modules} (ok : mods.lookup owner = some old) :
    (owner,old) ∈ mods := by
  induction mods with
  | nil => cases ok
  | cons p ps ih =>
    rcases p with ⟨n,x⟩
    rw [List.lookup_cons] at ok
    cases h : owner == n with
    | false => exact List.mem_cons_of_mem _ (ih (by simpa [h] using ok))
    | true =>
      rw [h] at ok
      cases ok
      exact List.mem_cons.mpr (.inl (by rw [eq_of_beq h]))

private theorem placed (ok : g.blocks = .ok bs)
    (sym : g.tlsRows.reduceOption.lookup owner = some old) :
    ∃ x ∈ bs, Physical g owner old x := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (lookup_mem sym)
  obtain ⟨x,hx,he⟩ := (Dir.mapped (checked_blocks ok).2).2 _ _ hi
  exact ⟨x,List.mem_iff_getElem?.mpr ⟨i,hx⟩,refreshed he⟩

def encoding (cfg : Config) (x : Tls.Block) (r : Record) (v : Nat) :=
  if r.kind == 16 then word (Tls.dtpmod x)
  else if r.kind == 17 then word (Tls.dtpoff v r.addend)
  else if r.kind == 18 then word (Tls.tpoff x v r.addend)
  else word cfg.descriptor ++ word (Tls.tpoff x v r.addend)

private theorem need_ok {b : Bool} {msg : String} {u : Unit} (h : need b msg = .ok u) : b := by
  cases b
  · cases h
  · rfl

private theorem action {mods : Modules} {r : Record} {v : Nat} {a : Action}
    (h : tlsAction cfg mods r owner v = .ok a) :
    ∃ y, mods.lookup owner = some y ∧ a = .data (encoding cfg y r v) ∧
      (r.kind = 16 ∨ Tls.dtpoff v r.addend < y.init.length) := by
  unfold tlsAction at h
  split at h
  · rename_i y hy
    refine ⟨y,hy,?_⟩
    dsimp only at h
    split at h
    · rename_i k
      obtain ⟨_,_,h⟩ := Dir.bound h
      cases h
      exact ⟨by simp [encoding,k],.inl (eq_of_beq k)⟩
    · rename_i k
      obtain ⟨_,_,h⟩ := Dir.bound h
      obtain ⟨_,fit,h⟩ := Dir.bound h
      refine ⟨?_,.inr (of_decide_eq_true (need_ok fit))⟩
      split at h
      · rename_i b
        cases h
        simp [encoding,k,b]
      · rename_i b
        obtain ⟨_,_,h⟩ := Dir.bound h
        split at h
        · rename_i c
          cases h
          simp [encoding,k,b,c]
        · rename_i c
          obtain ⟨_,_,h⟩ := Dir.bound h
          obtain ⟨_,_,h⟩ := Dir.bound h
          cases h
          simp [encoding,k,b,c]
  · cases h

private theorem tls_lower {os : List Image} {mods : Modules} {o : Image} {r : Record} {a : Action}
    (kind : [16,17,18,36].contains r.kind) (h : lower cfg os mods o r = .ok a) :
    ∃ name v, tlsAction cfg mods r name v = .ok a := by
  have cases' : r.kind = 16 ∨ r.kind = 17 ∨ r.kind = 18 ∨ r.kind = 36 := by simpa using kind
  have ne : (r.kind == 8 || r.kind == 37) = false := by simp; omega
  have noCopy : (r.kind == 5) = false := by simp; omega
  unfold lower at h
  obtain ⟨_,_,h⟩ := Dir.bound h
  simp only [ne,noCopy,kind,Bool.false_eq_true,if_false,if_true] at h
  obtain ⟨_,_,h⟩ := Dir.bound h
  split at h
  · obtain ⟨x,hx,h⟩ := Dir.bound h
    cases h
    exact ⟨_,_,hx⟩
  · obtain ⟨_,_,h⟩ := Dir.bound h
    split at h
    · obtain ⟨_,_,h⟩ := Dir.bound h
      obtain ⟨_,_,h⟩ := Dir.bound h
      split at h
      · obtain ⟨_,_,h⟩ := Dir.bound h
        obtain ⟨_,_,h⟩ := Dir.bound h
        split at h
        · obtain ⟨_,_,h⟩ := Dir.bound h
          obtain ⟨x,hx,h⟩ := Dir.bound h
          cases h
          exact ⟨_,_,hx⟩
        · cases h
      · obtain ⟨_,_,h⟩ := Dir.bound h
        split at h
        · obtain ⟨_,_,h⟩ := Dir.bound h
          obtain ⟨x,hx,h⟩ := Dir.bound h
          cases h
          exact ⟨_,_,hx⟩
        · cases h
    · cases h

/-- At every physical TLS relocation in every object of the group, the
bytes returned by the mixed runtime encoder refer to the refreshed block.
DTPMOD alone selects a module and does not constrain an offset. Every
offset-bearing record resolves to the same address under GD, IE and
static TLSDESC, including after unrelated lazy bindings. -/
theorem tls_record (ok : g.blocks = .ok bs) {o : Image} (ho : o ∈ g.os)
    {rs : List Record} (raw : records o = .ok rs) {r : Record} (hr : r ∈ rs)
    (kind : [16,17,18,36].contains r.kind) :
    ∃ name v original x, x ∈ bs ∧ Physical g name original x ∧
      g.tlsRows.reduceOption.lookup name = some original ∧
      tlsAction cfg g.tlsRows.reduceOption r name v = .ok (.data (encoding cfg x r v)) ∧
      (∀ h, read (g.mem h) (o.src.bias+r.offset) (encoding cfg x r v).length =
        encoding cfg x r v) ∧
      (r.kind = 16 ∨
       (Tls.dtpoff v r.addend < x.init.length ∧
        Tls.gd bs x.tp (Tls.dtpmod x) (Tls.dtpoff v r.addend) =
          some (x.base + Tls.dtpoff v r.addend) ∧
        Tls.ie x.tp (Tls.tpoff x v r.addend) = x.base + Tls.dtpoff v r.addend ∧
        Tls.runDesc cfg.descriptor x.tp (Tls.desc cfg.descriptor x v r.addend) =
          some (x.base + Tls.dtpoff v r.addend))) := by
  obtain ⟨rows,_,source,_,_,each⟩ := complete g o ho
  rw [raw] at source
  cases source
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨c,_,op,site,bytes⟩ := each i r hi
  obtain ⟨name,v,act⟩ := tls_lower kind op
  obtain ⟨original,sym,wordEq,bound⟩ := action act
  obtain ⟨x,hx,physical⟩ := placed ok sym
  obtain ⟨_,id,delta,len⟩ := physical.same
  have eq : c.action = .data (encoding cfg x r v) := by
    rw [wordEq]
    simp only [encoding,Tls.dtpmod,Tls.tpoff,id,delta]
  refine ⟨name,v,original,x,hx,physical,sym,by rw [act,eq],?_,?_⟩
  · intro h
    simpa only [site,Cell.size,content,eq] using bytes h
  · rcases bound with k|fit
    · exact .inl k
    · rw [← len] at fit
      exact .inr ⟨fit,Tls.addresses (checked_blocks ok).1 hx _ _ _ fit⟩

end Group
end Relr.Dynamic.Runtime
