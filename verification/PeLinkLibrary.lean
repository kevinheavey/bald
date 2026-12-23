import PeLinkReadArchive
import PeLinkImage
import PeLinkDelay

/-! Write an import library: an archive with a short record for each export
of a DLL. The three objects in front of them hold the ends of the import
tables, for linkers that do not make those themselves.

The library is only written if reading it, as the next link will, gives
back the records. -/
namespace PeLink
deriving instance DecidableEq for ImportFile
end PeLink

namespace PeLink.Link
open CoreLink

/-- What importers see of an export. -/
def Offered.record (m : Machine) (library path : String) (e : Offered) : Option ImportFile :=
  if e.hidden then none else
    some { path := s!"{path}({Archive.readable library})", machine := m, library, symbol := e.link, kind := e.kind
           source := if e.nameless then .ordinal (e.ordinal.getD 0) else .named e.name 0 }

/-- The records of the library at `path`. -/
def Job.records (j : Job) (library path : String) : List ImportFile := j.exports.toList.filterMap (·.record j.target library path)

namespace Library

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def ended (s : String) : ByteArray := plain s ++ zeros 1

private def record (i : ImportFile) : ByteArray :=
  let kind := match i.kind with | .code => 0 | .data => 1 | .const => 2
  -- The exported name comes from the symbol if one of the first types allows it.
  let (type,hint,other) := match i.source with
    | .ordinal n => (0,n,.empty)
    | .named name hint => match [1,2,3].find? fun type => (exportedName type i.symbol none).toOption == some name with
      | some type => (type,hint,.empty)
      | none => (4,hint,ended name)
  let names := ended i.symbol ++ ended i.library ++ other
  join [le 2 0,le 2 0xffff,le 2 0,le 2 i.machine.code,le 4 0,le 4 names.size,le 2 hint,le 2 (kind+4*type),names]

private structure Piece where
  name : String
  align : Nat
  data : ByteArray
  /-- Position and symbol of each field that holds an address relative to the image. -/
  addresses : List (Nat × Nat) := []

/-- An object with the given sections, and symbols with their section and class. -/
private def object (m : Machine) (pieces : List Piece) (symbols : List (String × Nat × Nat)) : ByteArray :=
  let first := 20+40*pieces.length
  let (heads,bodies) := pieces.foldl (init := (ByteArray.empty,ByteArray.empty)) fun (heads,bodies) p =>
    let start := first+bodies.size
    let head := join [plain p.name,zeros (8-p.name.length),le 8 0,le 4 p.data.size,le 4 start,
      le 4 (if p.addresses.isEmpty then 0 else start+p.data.size),le 4 0,le 2 p.addresses.length,le 2 0,
      le 4 (0xc0000040+(p.align.log2+1)*2^20)]
    (heads ++ head,bodies ++ p.data ++ join (p.addresses.map fun a => le 4 a.1 ++ le 4 a.2 ++ le 2 (addressRva m)))
  let (rows,names) := symbols.foldl (init := (ByteArray.empty,ByteArray.empty)) fun (rows,names) (name,place,storage) =>
    let (spelled,names) := if name.length ≤ 8 then (plain name ++ zeros (8-name.length),names)
      else (le 4 0 ++ le 4 (4+names.size),names ++ ended name)
    (rows ++ join [spelled,le 4 0,le 2 place,le 2 0,le 1 storage,le 1 0],names)
  join [le 2 m.code,le 2 pieces.length,le 4 0,le 4 (first+bodies.size),le 4 symbols.length,le 2 0,le 2 0,
    heads,bodies,rows,le 4 (4+names.size),names]

/-- The objects in front, with the names that each defines. -/
private def furniture (m : Machine) (library : String) : List (List String × ByteArray) :=
  let stem := match (library.splitOn ".").dropLast with
    | [] => library
    | parts => ".".intercalate parts
  let row := "__IMPORT_DESCRIPTOR_" ++ stem
  let last := "__NULL_IMPORT_DESCRIPTOR"
  let stop := "\x7f" ++ stem ++ "_NULL_THUNK_DATA"
  [([row],object m [⟨".idata$2",4,zeros 20,[(0,3),(12,2),(16,4)]⟩,⟨".idata$6",2,ended library,[]⟩]
      [(row,1,2),(".idata$2",1,104),(".idata$6",2,3),(".idata$4",0,104),(".idata$5",0,104),(last,0,2),(stop,0,2)]),
   ([last],object m [⟨".idata$3",4,zeros 20,[]⟩] [(last,1,2)]),
   ([stop],object m [⟨".idata$5",m.width,zeros m.width,[]⟩,⟨".idata$4",m.width,zeros m.width,[]⟩] [(stop,1,2)])]

private def column (width : Nat) (s : String) : ByteArray := plain (s.take width).toString ++ ⟨Array.replicate (width-s.length) 32⟩

private def member (name : String) (data : ByteArray) : ByteArray :=
  join [column 16 name,column 12 "0",column 6 "0",column 6 "0",column 8 "644",column 10 (toString data.size),plain "`\n",data,
    ⟨Array.replicate (data.size%2) 10⟩]

private def big (n : Nat) : ByteArray := ⟨(le 4 n).data.reverse⟩

/-- The archive. Its index comes first and gives the member of each name. -/
def bytes (m : Machine) (library : String) (records : List ImportFile) : ByteArray :=
  let long := 15 < library.length
  let title := if long then "/0" else library ++ "/"
  let entries := furniture m library ++ records.map fun i =>
    (("__imp_" ++ i.symbol) :: (if i.kind == .data then [] else [i.symbol]),record i)
  let members := entries.map fun e => (e.1,member title e.2)
  let table := if long then member "//" (plain library ++ plain "/\n") else .empty
  let names := join (entries.flatMap fun e => e.1.map ended)
  let count := (entries.map (·.1.length)).sum
  let size := 4+4*count+names.size
  let first := 8+60+size+size%2+table.size
  let (_,rows) := members.foldl (init := (first,ByteArray.empty)) fun (at_,rows) m =>
    (at_+m.2.size,rows ++ join (m.1.map fun _ => big at_))
  join [plain "!<arch>\n",member "/" (big count ++ rows ++ names),table,join (members.map (·.2))]

/-- The members of an archive that holds their contents. -/
def members (path : String) (b : ByteArray) : Result (Array Member) := do
  (← label path (Archive.read b)).toArray.mapM fun e =>
    match e.data with
    | some data => .ok ⟨e.name,s!"{path}({Archive.readable e.name})",e.offset,data⟩
    | none => .error "a member without contents"

/-- An object that only holds parts of import tables. -/
def isFurniture : Input → Bool
  | .object o => o.sections.all fun s => s.name.startsWith ".idata$"
  | _ => false

/-- Reading the archive gives the objects in front and then the records. -/
structure Holds (path : String) (b : ByteArray) (records : List ImportFile) : Prop where
  archive : Archive.recognizes b = true
  read : ∃ ms front, members path b = .ok ms ∧ front.all isFurniture = true ∧
    readMembers ms = .ok (front ++ records.map .import).toArray

private def split : List Input → List ImportFile → Bool
  | xs, [] => xs.all isFurniture
  | x::xs, r::rs => match x with
    | .import i => i == r && same xs rs
    | _ => isFurniture x && split xs (r::rs)
  | [], _::_ => false
where
  same : List Input → List ImportFile → Bool
    | [], [] => true
    | .import i::xs, r::rs => i == r && same xs rs
    | _, _ => false

private theorem same_exact : ∀ {xs : List Input} {rs : List ImportFile}, split.same xs rs = true → xs = rs.map .import
  | [], [], _ => rfl
  | [], _::_, h => by simp [split.same] at h
  | x::xs, [], h => by cases x <;> simp [split.same] at h
  | x::xs, r::rs, h => by
    cases x <;> simp only [split.same,Bool.and_eq_true,beq_iff_eq,Bool.false_eq_true] at h
    rw [h.1,same_exact h.2]; rfl

private theorem split_exact : ∀ {xs : List Input} {rs : List ImportFile}, split xs rs = true →
    ∃ front, front.all isFurniture = true ∧ xs = front ++ rs.map .import
  | xs, [], h => ⟨xs,by simpa [split] using h,by simp⟩
  | [], _::_, h => by simp [split] at h
  | x::xs, r::rs, h => by
    unfold split at h
    split at h
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨[],rfl,by rw [h.1,same_exact h.2]; rfl⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨front,all,e⟩ := split_exact h.2
      exact ⟨x::front,by simp [h.1,all],by rw [e]; rfl⟩

/-- The library that will be read from `path`. -/
def write (m : Machine) (library path : String) (records : List ImportFile) : Result {b : ByteArray // Holds path b records} := do
  let b := bytes m library records
  let known ← rule (Archive.recognizes b = true) "not an archive"
  match hm : members path b with
  | .error e => throw e
  | .ok ms =>
    match hx : readMembers ms with
    | .error e => throw e
    | .ok xs =>
      let ok ← rule (split xs.toList records = true) "the import library does not have the exports"
      return ⟨b,known.down,by
        obtain ⟨front,all,e⟩ := split_exact ok.down
        exact ⟨ms,front,hm,all,by rw [hx,← e]⟩⟩

private theorem same_run {x y : Snapshot α} (h : ∀ files, x.run files = y.run files) : x = y := by
  obtain ⟨f,_⟩ := x
  obtain ⟨g,_⟩ := y
  cases (funext h : f = g)
  rfl

private instance : LawfulMonad Snapshot := .mk'
  (id_map := fun x => same_run fun files => by
    change (x.run files >>= fun v => Except.ok (id v)) = _
    cases x.run files <;> rfl)
  (pure_bind := fun _ _ => same_run fun _ => rfl)
  (bind_assoc := fun x f g => same_run fun files => by
    change ((x.run files >>= fun v => (f v).run files) >>= fun v => (g v).run files) =
      (x.run files >>= fun v => (f v).run files >>= fun v => (g v).run files)
    cases x.run files <;> rfl)

private theorem mapM_lift {f : α → Result β} {g : α → Snapshot β} {files : Files}
    (same : ∀ a b, f a = .ok b → (g a).run files = .ok b) : ∀ {l : List α} {bs : List β}, l.mapM f = .ok bs →
      (l.mapM g : Snapshot (List β)).run files = .ok bs
  | [], _, h => by cases h; rfl
  | a::l, bs, h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨c,hc,h⟩ := bind_ok.mp h
    obtain ⟨cs,hs,h⟩ := bind_ok.mp h
    cases h
    exact bind_ok.mpr ⟨c,same a c hc,bind_ok.mpr ⟨cs,mapM_lift same hs,rfl⟩⟩

/-- A later link that reads the library finds these records in it. -/
theorem read_exact {path : String} {b : ByteArray} {records : List ImportFile} (h : Holds path b records) (files : Files) :
    ∃ front sorted, front.all isFurniture = true ∧
      (readInput path b : Snapshot Input).run files = .ok (.archive path (front ++ records.map .import).toArray false sorted) := by
  obtain ⟨ms,front,hm,all,hx⟩ := h.read
  refine ⟨front,secondIndex b,all,?_⟩
  obtain ⟨es,he,hm⟩ := bind_ok.mp hm
  have load : (Archive.load path b : Snapshot (Array Member)).run files = .ok ms := by
    unfold Archive.load
    refine bind_ok.mpr ⟨es,by rw [he]; rfl,?_⟩
    dsimp only
    rw [Array.mapM_eq_mapM_toList] at hm ⊢
    generalize c : List.mapM (m := Result) _ es.toArray.toList = found at hm
    cases found with
    | error e => cases hm
    | ok xs =>
      refine (congrArg (Except.map List.toArray) (mapM_lift ?_ c)).trans hm
      intro a m ok
      split at ok
      · rename_i d hd; cases ok; simp only [Archive.fetch,hd]; rfl
      · cases ok
  unfold readInput
  simp only [h.archive,ite_true]
  exact bind_ok.mpr ⟨ms,load,bind_ok.mpr ⟨_,by rw [hx]; rfl,rfl⟩⟩

end Library

/-- Where the import library goes, if there is to be one. -/
def Job.library? (j : Job) : Option String :=
  if j.noImportLibrary then none
  else if j.importLibrary.isSome then j.importLibrary
  else if j.style == .microsoft && (j.library || !j.exports.isEmpty) then
    some ((System.FilePath.mk j.output).withExtension "lib").toString
  else none

end PeLink.Link
