import DriverCacheLoadMir
import ParseRun

/-! The first four exits of the Unix load call. The caller may choose
any storage and post-header processing. No error of the translation
is identified with an ordinary Option::None. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverCacheLoad
open bald_input_cache_writer.bald_input_cache_format
variable {τ : Type} [bald_input_cache_writer.Foreign τ] [bald_input_cache_writer.Calls τ]
  {σ : Type} [bald_input_cache_store.Foreign σ]
  {io : OS} {storage : io.Storage} {path : String} {suffix : Suffix io σ}
  {fs : CoreLink.Files}

theorem open_error {e} (h : io.openFile path = .error e) :
    load (τ := τ) io storage path suffix = ok none := by
  rw [load,h]

theorem map_error {f e} (opened : io.openFile path = .ok f) (h : io.mmap f = .error e) :
    load (τ := τ) io storage path suffix = ok none := by
  simp only [load,opened,h]

theorem missing (stable : Stable io fs path) (absent : fs.read path = none) :
    load (τ := τ) io storage path suffix = ok none := by
  cases h : io.openFile path with
  | error e => exact open_error h
  | ok file =>
    cases m : io.mmap file with
    | error e => exact map_error h m
    | ok mapping =>
      have eq := stable _ h _ m
      rw [absent] at eq
      cases eq

theorem metadata_error {f m e} (opened : io.openFile path = .ok f)
    (mapped : io.mmap f = .ok m) (h : io.metadata f = .error e) :
    load (τ := τ) io storage path suffix = ok none := by
  simp only [load,opened,mapped,h]

/-- After all three successful OS calls the decoder is the next
effect. Its errors propagate and an absent header cannot reach the
suffix. No verdict on these bytes is required. -/
theorem afterMap {f m md} (opened : io.openFile path = .ok f)
    (mapped : io.mmap f = .ok m) (stat : io.metadata f = .ok md) :
    ∃ k : Option Header → Result (Option (Record σ)),
      load (τ := τ) io storage path suffix =
        (CacheHeader.decode_prefix (σ := τ) (io.view m) (io.view m).len >>= k) ∧
      k none = ok none := by
  simp only [load,opened,mapped,stat,decode]
  exact ⟨_,rfl,rfl⟩

theorem truncated (stable : Stable io fs path)
    (small : ∀ b, fs.read path = some b → b.size < 8456) :
    load (τ := τ) io storage path suffix = ok none := by
  cases a : io.openFile path with
  | error e => exact open_error a
  | ok f =>
    cases b : io.mmap f with
    | error e => exact map_error a b
    | ok m =>
      cases c : io.metadata f with
      | error e => exact metadata_error a b c
      | ok md =>
        have lt := small _ (stable _ a _ b)
        rw [LinkBytes.bytes_size] at lt
        obtain ⟨k,eq,miss⟩ := afterMap (τ := τ) (storage := storage) (suffix := suffix) a b c
        rw [eq,DriverPollFresh.short _ lt,bind_tc_ok,miss]

/-- Successful return traces the File handle, mapping, metadata, exact
slice and its own length into the header read. The same slice supplies
the returned entries and base. -/
theorem returned {record} (h : load (τ := τ) io storage path suffix = ok (some record)) :
    ∃ f m md header fields stop,
      io.openFile path = .ok f ∧ io.mmap f = .ok m ∧ io.metadata f = .ok md ∧
      CacheHeader.decode_prefix (σ := τ) (io.view m) (io.view m).len = ok (some header) ∧
      suffix storage m (io.view m) header = some fields ∧
      CacheHeader.data_offset header.entry_count = ok (some stop) ∧
      8456 ≤ stop.val ∧ stop.val ≤ (io.view m).val.length ∧
      record.entries.val = CacheImage.part (io.view m).val 8456 (stop.val - 8456) ∧
      record.base = io.address m ∧ record.file = io.identity md ∧
      record.generation = header.generation ∧ record.args_hash = header.args_hash := by
  cases a : io.openFile path with
  | error e => rw [open_error a] at h; simp at h
  | ok f =>
    cases b : io.mmap f with
    | error e => rw [map_error a b] at h; simp at h
    | ok m =>
      cases c : io.metadata f with
      | error e => rw [metadata_error a b c] at h; simp at h
      | ok md =>
        simp only [load,a,b,c] at h
        obtain ⟨_ | header,read,h⟩ := ParseRun.bind_ok.mp h
        · simp at h
        cases d : suffix storage m (io.view m) header with
        | none => simp [d] at h
        | some fields =>
          simp only [d,CacheFields.entries_offset,bind_tc_ok] at h
          obtain ⟨_ | stop,offset,h⟩ := ParseRun.bind_ok.mp h
          · simp at h
          obtain ⟨o,get,slice⟩ := CacheFields.get_exact (io.view m) 8456#usize stop
          split at slice
          · rename_i bound
            obtain ⟨entries,rfl,eq⟩ := slice
            simp [get] at h
            subst record
            exact ⟨f,m,md,header,fields,stop,rfl,b,c,read,d,offset,bound.1,bound.2,eq,
              rfl,rfl,rfl,rfl⟩
          · simp [get,slice] at h

/-- Expose the returned byte interval on the very disk used for the
poll guard. Metadata and the interval come from the same open file. -/
theorem onDisk {record} (stable : Stable io fs path)
    (h : load (τ := τ) io storage path suffix = ok (some record)) :
    ∃ f m md bytes header stop,
      io.openFile path = .ok f ∧ io.mmap f = .ok m ∧ io.metadata f = .ok md ∧
      fs.read path = some bytes ∧ LinkBytes.bytes (io.view m).val = bytes ∧
      CacheHeader.decode_prefix (σ := τ) (io.view m) (io.view m).len = ok (some header) ∧
      CacheHeader.data_offset header.entry_count = ok (some stop) ∧
      8456 ≤ stop.val ∧ stop.val ≤ bytes.size ∧
      LinkBytes.bytes record.entries.val = bytes.extract 8456 stop.val ∧
      record.base = io.address m ∧ record.file = io.identity md := by
  obtain ⟨f,m,md,header,_,stop,a,b,c,read,_,offset,lo,hi,entries,base,file,_⟩ := returned h
  refine ⟨f,m,md,_,header,stop,a,b,c,stable _ a _ b,rfl,read,offset,lo,
    by rw [LinkBytes.bytes_size]; exact hi,?_,base,file⟩
  rw [entries]
  apply ByteArray.ext
  simp [LinkBytes.bytes,CacheImage.part,Stub.field,ByteArray.data_extract]

#print axioms onDisk
#print axioms open_error
#print axioms missing
#print axioms map_error
#print axioms metadata_error
#print axioms afterMap
#print axioms truncated
#print axioms returned
end LinkReference.Equivalence.DriverCacheLoad
