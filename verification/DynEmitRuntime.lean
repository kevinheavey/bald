import DynEmit
import DynRuntimeElf

/-! Connect the physical writer to the mixed loader. The input identifies
a table by the object's own DT_RELA or DT_JMPREL mapping. -/
namespace Relr.Dynamic.Emit
open Store Elf Relr.Dynamic.Runtime

def requested (x : Request) (plt : Bool) : Record :=
  let r := expected x
  ⟨r.site,r.kind,r.sym,r.addend,plt⟩

private theorem lowBound (b : ByteArray) (p : Nat) : number b p 4 < 2^32 := by
  have small (i : Nat) : bytes b i < 256 := by
    unfold bytes
    split
    · exact (b.get i (by assumption)).toNat_lt_size
    · decide
  have e : number b p 4 = value [bytes b p,bytes b (p+1),bytes b (p+2),bytes b (p+3)] := rfl
  rw [e]
  simp only [value]
  have := small p
  have := small (p+1)
  have := small (p+2)
  have := small (p+3)
  omega

private theorem decoded (b : ByteArray) (p : Nat) (x : Request) (plt : Bool)
    (ok : Tls.row b p (expected x).site (expected x).sym (expected x).kind (expected x).addend) :
    record b p plt = requested x plt := by
  simp only [Tls.row,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,k⟩,a⟩ := ok
  have small : (expected x).kind < 2^32 := by cases x <;> simp only [expected] <;> decide
  have lo := lowBound b (p+8)
  have split : number b (p+8) 8 = number b (p+8) 4 + 2^32*number b (p+12) 4 := by
    simp [number,Store.read,List.range_succ,value,Nat.add_assoc]
    omega
  unfold record requested
  rw [s,a,show number b (p+8) 4 = (expected x).kind by omega,
    show number b (p+12) 4 = (expected x).sym by omega]

def directoryTable (o : Mixed.Image) (plt : Bool) :=
  if plt then pltTable o.src o.dir else table o.src.bytes o.dir.ss o.dir.ts 7 8 9 24

private theorem included (o : Mixed.Image) (plt : Bool) (t : Table) (rs : List Record)
    (source : directoryTable o plt = .ok (some t))
    (ok : records o = .ok rs) :
    ∃ pre post, rs = pre ++ recordsAt o.src.bytes (some t) plt ++ post := by
  unfold records at ok
  obtain ⟨packed,_,ok⟩ := Dir.bound ok
  obtain ⟨main,hm,ok⟩ := Dir.bound ok
  obtain ⟨jump,hj,ok⟩ := Dir.bound ok
  split at ok
  · rename_i sites hs
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    cases ok
    cases plt
    · change table _ _ _ 7 8 9 24 = .ok (some t) at source
      rw [source] at hm
      cases hm
      exact ⟨_,_,rfl⟩
    · change pltTable _ _ = .ok (some t) at source
      rw [source] at hj
      cases hj
      exact ⟨_,[],by rw [List.append_nil]⟩
  · cases ok

/-- No hand-supplied record or lower result. Every emitted constructor in
the mapped table has a cell at its original ordinal, after any preceding
RELR or main rows. All call histories use that cell's specified content. -/
theorem emittedEffects {cfg : Config} {root : Mixed.Image} {files : List Mixed.Image}
    (g : Group cfg root files) (o : Mixed.Image) (member : o ∈ g.os)
    (plt : Bool) (t : Table) (source : directoryTable o plt = .ok (some t))
    (first : Nat) (xs : List Request) (extent : 24*(first+xs.length) ≤ t.size)
    (f : File) (after : List Write)
    (apart : ∀ w ∈ after, w.offset + w.bytes.length ≤ (t.offset + 24*first) ∨
      (t.offset + 24*first) + 24*xs.length ≤ w.offset)
    (written : read (bytes o.src.bytes) (t.offset + 24*first) (24*xs.length) =
      read (queue f (Writer.stores (Mir.stores (t.offset + 24*first) xs) ++ after)) (t.offset + 24*first) (24*xs.length))
    (fit : ∀ x ∈ xs, (expected x).valid) :
    ∃ (base : Nat) (cs : List Cell), cs ∈ g.batches ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ c, cs[base+i]? = some c ∧
      lower cfg g.os g.tlsRows.reduceOption o (requested x plt) = .ok c.action ∧
      c.site = o.src.bias + (expected x).site ∧
      ∀ h, read (g.mem h) c.site c.size = content (relocated (mapped g.os) g.batches.flatten)
        (if cfg.policy == .noCache then [] else h) c := by
  obtain ⟨rs,cs,hr,memberCs,_,effects⟩ := complete g o member
  obtain ⟨pre,post,split⟩ := included o plt t rs source hr
  refine ⟨pre.length+first,cs,memberCs,?_⟩
  intro i x hit
  have bound : i < xs.length := by
    by_cases le : xs.length ≤ i
    · rw [List.getElem?_eq_none le] at hit
      cases hit
    · omega
  have count : first+i < t.size / 24 := by omega
  have h := relocations o.src.bytes (t.offset + 24*first) xs f after apart written fit i x hit
  apply effects (pre.length+first+i) (requested x plt)
  rw [Nat.add_assoc pre.length,split,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp only [recordsAt,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [List.getElem?_append_left (by simpa using count),List.getElem?_map,
    List.getElem?_range count]
  rw [show t.offset + 24*first + 24*i = t.offset + 24*(first+i) by omega] at h
  exact congrArg some (decoded _ _ _ _ h)

private theorem sequence (b : ByteArray) (p n : Nat) :
    (List.range n).map (fun i => (number b (p+i*16) 8,number b (p+i*16+8) 8)) =
      Emit.entries b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map, Emit.entries, ← ih]
    simp only [Function.comp_def,Nat.succ_mul,Nat.zero_mul,Nat.add_zero,
      Nat.add_comm 16,Nat.add_assoc]

private theorem untilNull (ts rest : Tags) (extra : Nat)
    (valid : ∀ t ∈ ts, t.1 ≠ 0) :
    (ts ++ (0,extra)::rest).takeWhile (fun t => t.1 != 0) = ts := by
  rw [List.takeWhile_append_of_pos (by simpa using valid)]
  simp

private theorem contiguous (o : Mixed.Image) (ds rest : Tags)
    (valid : ∀ t ∈ ds, t.1 ≠ 0)
    (xs : Tags) (layout : xs = ds ++ (0,0)::rest)
    (fit : ∀ d ∈ xs, d.1 < 2^64 ∧ d.2 < 2^64)
    (extent : o.dir.dyn.filesz = 16*xs.length)
    (written : read (bytes o.src.bytes) o.dir.dyn.offset (16*xs.length) = Mir.dynamic xs) :
    o.dir.ts = ds := by
  obtain ⟨extra,pad,eq,nonzero⟩ := (header_sound o.directory).pairs
  rw [Dir.rows,extent,Nat.mul_div_cancel_left _ (by decide),sequence,directory _ _ xs written fit,
      layout] at eq
  rw [← untilNull _ pad extra nonzero,← eq,untilNull _ rest 0 valid]

private theorem lookupAppend (ts us : Tags) (k : Nat) :
    (ts ++ us).lookup k = (ts.lookup k).or (us.lookup k) := by
  induction ts with
  | nil => rfl
  | cons d ds ih =>
    rw [List.cons_append,List.lookup_cons,List.lookup_cons]
    cases k == d.1
    · exact ih
    · rfl

def hookKeys : List Nat := [12,13,32,33,25,27,26,28]

def hookArray (o : Mixed.Image) (m : File) : Option (Nat × Nat) → List Nat
  | none => []
  | some (p,n) => (List.range (n/8)).map fun i => peek 8 m (o.src.bias+p+8*i)

private theorem installed (o : Mixed.Image) (m : File) (t n : Nat)
    (x : Option (Nat × Nat)) (xs : List Nat)
    (ptr : o.dir.ts.lookup t = x.map Prod.fst) (len : o.dir.ts.lookup n = x.map Prod.snd)
    (ok : Runtime.array o m t n = .ok xs) : xs = hookArray o m x := by
  unfold Runtime.array at ok
  rw [ptr,len] at ok
  cases x with
  | none => cases ok; rfl
  | some v =>
    dsimp at ok
    split at ok
    · cases ok; rfl
    · cases ok

/-- Recover hooks from the directory as a whole, including ordinary tags
on both sides and any padding after DT_NULL. Read callback pointers in
the caller's relocated virtual memory, reversing only the fini array. -/
theorem emittedCallbacks (o : Mixed.Image) (h : Hooks) (pre post rest xs : Tags)
    (separate : ∀ k ∈ hookKeys, pre.lookup k = none ∧ post.lookup k = none)
    (valid : ∀ t ∈ pre ++ Mir.hooks h ++ post, t.1 ≠ 0)
    (layout : xs = (pre ++ Mir.hooks h ++ post) ++ (0,0)::rest)
    (fit : ∀ d ∈ xs, d.1 < 2^64 ∧ d.2 < 2^64)
    (extent : o.dir.dyn.filesz = 16*xs.length)
    (written : read (bytes o.src.bytes) o.dir.dyn.offset (16*xs.length) = Mir.dynamic xs)
    (m : File) (item : Lifecycle.Item) (ok : callbacks o m = .ok item) :
    item.hooks = ⟨hookArray o m h.pre,
      h.init.toList.map (o.src.bias + ·) ++ hookArray o m h.ctors,
      (hookArray o m h.dtors).reverse ++ h.fini.toList.map (o.src.bias + ·)⟩ := by
  have dir := contiguous o _ rest valid xs layout fit extent written
  have lookup (k : Nat) (hk : k ∈ hookKeys) : o.dir.ts.lookup k = (Mir.hooks h).lookup k := by
    rw [dir,lookupAppend,lookupAppend,(separate k hk).1,(separate k hk).2]
    cases (Mir.hooks h).lookup k <;> rfl
  have exactHooks : matchesHooks o.dir.ts h := by
    unfold matchesHooks
    rw [lookup 12 (by decide),lookup 13 (by decide),lookup 32 (by decide),lookup 33 (by decide),
      lookup 25 (by decide),lookup 27 (by decide),lookup 26 (by decide),lookup 28 (by decide)]
    exact hookLookup h
  obtain ⟨i,f,p,pn,c,cn,d,dn⟩ := exactHooks
  unfold callbacks at ok
  obtain ⟨a,ha,ok⟩ := Dir.bound ok
  obtain ⟨b,hb,ok⟩ := Dir.bound ok
  obtain ⟨z,hz,ok⟩ := Dir.bound ok
  cases ok
  rw [← installed _ _ _ _ _ _ p pn ha,← installed _ _ _ _ _ _ c cn hb,
    ← installed _ _ _ _ _ _ d dn hz,← i,← f]
end Relr.Dynamic.Emit
