import DynHeadersAlloc

/-! Use the actual last file cursor and prove noninterference with
section writes throughout the LOAD walk. -/
namespace Relr.Dynamic.Headers
open Place
set_option maxHeartbeats 800000

def finish : List Load → Nat
  | [] => 0
  | [l] => l.endPos.f
  | _ :: l :: ls => finish (l :: ls)

theorem last_load {ls : List Load} (pw : ls.Pairwise Load.apart) :
    high ls = finish ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases ls with
    | nil => simp [high,finish]
    | cons k ks =>
      obtain ⟨h,p⟩ := List.pairwise_cons.mp pw
      have a := (h k (by simp)).2
      have b := limit (k::ks) k (by simp)
      change max (l.f+l.bytes) (high (k::ks)) = finish (k::ks)
      have := ih p; omega

def table (small : Bool) (n : Nat) (l : Load) :=
  (ehdr small,l.v+(ehdr small-l.f),n*phdr small)

theorem address {small : Bool} {ls : List Load} {page base flags : Nat}
    {f : Features} {gs : List Group} {xs : List Input}
    (layout : loads page ⟨base,0⟩ (first small f gs flags xs :: gs) = some ls)
    (mode : policy f) (num : normalCount (count f (gs.length+1))) :
    let n := (ordered f ls.length).length
    high ls = finish ls ∧
    ∃ l, ls.find? (covers small n) = some l ∧
      table small n l = (ehdr small,base+ehdr small,n*phdr small) ∧
      base + reserve small n ≤ l.v + l.mem ∧ l.v+l.mem < bound ∧
      reserve small n ≤ l.bytes := by
  obtain ⟨pw,len,_⟩ := loads_sound layout
  refine ⟨last_load pw,?_⟩
  rw [List.length_cons] at len
  cases h : one page ⟨base,0⟩ (first small f gs flags xs) with
  | none => simp [loads,h] at layout
  | some l =>
    cases k : loads page l.endPos gs with
    | none => simp [loads,h,k] at layout
    | some rest =>
      simp [loads,h,k] at layout
      subst ls
      obtain ⟨v,z,ge,_⟩ := seeded h
      obtain ⟨_,_,_,sz,fit,_⟩ := one_sound h
      rw [counted f _ mode,←len]
      have hit : covers small (count f (gs.length+1)) l :=
        (maps _ _ _ num).mpr ⟨by omega,by omega⟩
      exact ⟨l,by simp [hit],by simp [table,v,z],by omega,fit,ge⟩

def InData (gs : List Group) (ls : List Load) (w : Store.Write) :=
  ∃ g l x r, (g,l) ∈ gs.zip ls ∧ (x,r) ∈ g.sections.zip l.rows ∧
    x.nobits = false ∧ x.removed = false ∧ r.f ≤ w.offset ∧ w.offset+w.bytes.length ≤ r.f+x.size

theorem separated {t : Tail} {ls : List Load} {extra : List Extra} {slack : Bool}
    {cut stop page base flags : Nat} {f : Features} {gs : List Group} {xs : List Input}
    (ok : allocate t ls slack extra = some (cut,stop)) (mode : policy f)
    (layout : loads page ⟨base,0⟩ (first t.small f gs flags xs :: gs) = some ls)
    {w : Store.Write} (write : InData (first t.small f gs flags xs :: gs) ls w) :
    let n := (ordered f ls.length).length
    reserve t.small n ≤ w.offset ∧ w.offset+w.bytes.length ≤ cut ∧ cut ≤ stop := by
  obtain ⟨g,l,x,r,mem,input,fb,live,low,up⟩ := write
  obtain ⟨hi,lim⟩ := member ok layout mem input fb live
  refine ⟨?_,by omega,lim⟩
  obtain ⟨pw,len,sound,_⟩ := loads_sound layout
  rw [List.length_cons] at len
  rw [counted f _ mode,←len]
  cases h : one page ⟨base,0⟩ (first t.small f gs flags xs) with
  | none => simp [loads,h] at layout
  | some head =>
    cases k : loads page head.endPos gs with
    | none => simp [loads,h,k] at layout
    | some rest =>
      simp [loads,h,k] at layout
      subst ls
      obtain ⟨_,z,ge,above⟩ := seeded h
      have a : l.f ≤ r.f := (((sound _ mem).2.2.2.2.2.2 _ input).2.2 fb).1
      rw [List.zip_cons_cons,List.mem_cons] at mem
      rcases mem with eq|mem
      · cases eq; exact Nat.le_trans (above x r input fb) low
      · have gap := ((List.pairwise_cons.mp pw).1 l (List.of_mem_zip mem).2).2
        omega

theorem tls_in_file {t : Tail} {ls : List Load} {extra : List Extra} {slack : Bool}
    {cut stop page base flags : Nat} {f : Features} {gs : List Group} {xs : List Input}
    (elf64 : t.small = false) (ok : allocate t ls slack extra = some (cut,stop))
    (mode : policy f) (tls : f.tls) (num : normalCount (count f (gs.length+1)))
    (layout : loads page ⟨base,0⟩ (first t.small f gs flags xs :: gs) = some ls)
    {sections : List TlsLayout.Mir.Section} {h : TlsLayout.Mir.Header}
    (result : TlsLayout.Mir.layout f.lld sections = some h)
    (checked : ∀ s ∈ sections, TlsLayout.eligible f.lld s →
      s.addr+s.size < TlsLayout.Mir.limit ∧ s.lma < TlsLayout.Mir.limit ∧
      s.offset < TlsLayout.Mir.limit ∧ s.align < TlsLayout.Mir.limit ∧ ∃ k, s.align = 2^k)
    (file : Store.File) (before after : List Store.Write)
    (inBounds : ∀ w ∈ after, InData (first t.small f gs flags xs :: gs) ls w ∨
      (cut ≤ w.offset ∧ w.offset+w.bytes.length ≤ stop)) :
    let loc := tlsSlot f ls.length
    let write : Store.Write := ⟨loc,TlsLayout.Mir.programHeader h⟩
    let bs := Store.read (Store.queue file (before ++ write :: after)) loc 56
    loc + 56 ≤ cut ∧ cut ≤ stop ∧ stop < 2^63 ∧
    readWords 4 false 2 (bs.take 8) = [7,4] ∧
    readWords 8 false 6 (bs.drop 8) = [h.offset,h.vaddr,h.paddr,h.filesz,h.memsz,h.align] := by
  obtain ⟨lo,hi,host,_⟩ := composed ok mode num layout
  rw [elf64,counted f _ mode] at lo
  have bound := (slot false (tls_index f ls.length mode tls).1).2.2
  change tlsSlot f ls.length + 56 ≤ _ at bound
  have lim := Nat.le_trans bound lo
  refine ⟨lim,hi,host,(tls_bytes f ls.length mode tls result checked file before after ?_).2⟩
  intro w mem
  right
  rcases inBounds w mem with data|tailWrite
  · have a := (separated ok mode layout data).1
    rw [elf64,counted f _ mode] at a
    exact Nat.le_trans bound a
  · exact Nat.le_trans lim tailWrite.1

end Relr.Dynamic.Headers
