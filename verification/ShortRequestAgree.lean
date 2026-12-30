import ShortLoaderAgree

/-! Whether the settings of a command are the same for both descriptions: a test for one link. -/
namespace Short.Agree
open SystemLink.Meaning
open CoreLink (letters)

/-- The last of `-z now` and `-z lazy` counts, and so does the last of `-z unique` and `-z nounique`. -/
def last (r : Request) (yes no : String) : Bool := (r.settings.filter fun s => s == yes || s == no).getLast? == some yes

/-- What a request says about the dynamic section, each with what it is about. -/
def dynamicSettings (r : Request) (c : Case) : List (String × Bool) :=
  let o := c.options
  let paths := if r.paths = [] then none else some ([58].intercalate r.paths)
  let given := fun new => if o.runpaths.isEmpty || o.newTags != new then none else some (letters (":".intercalate o.runpaths))
  [("the loader",r.shared || (o.interp.any fun s => r.loader == some (letters s) && (s.toUTF8.push 0).toList.map UInt8.toNat == letters s ++ [0] && !(letters s).contains 0 && s != SystemLink.nominalLoader)),
   ("-soname",o.soname.map letters == r.soname),
   ("-rpath",given true == (if r.oldPaths then none else paths) && given false == if r.oldPaths then paths else none),
   ("-z",r.settings.all fun s => Short.settings.contains s || s.startsWith "max-page-size=" || s.startsWith "common-page-size="),
   ("-Bsymbolic",(!r.shared || o.symbolic != .all || o.exportData || !o.patterns.isEmpty || r.symbolic) && (r.shared || !itselfFirst c.bytes || r.symbolic)),
   ("-z now",o.now == last r "now" "lazy"),
   ("-z unique",o.lone == (r.lld != some true && last r "unique" "nounique")),
   ("flags for the loader",!r.shared || loaderFlags.all (fun f => (o.flags1 &&& f.2 == f.2) == r.settings.contains f.1) && (tag c.bytes 0x6ffffffb).getD 0 &&& 0x08000000 == 0),
   ("scripts",(readRules r.script.toList).isSome && (readRules r.lists).isSome && !(r.shared && (!r.lists.isEmpty || !r.shown.isEmpty) && r.symbolic))]

/-- Both read the same name of a library, by which programs ask for it, and the same versions. A library that the command insists on isn't optional. -/
def versioned (o : Object) (l : SystemLink.SharedFile) : Bool :=
  o.needed == letters l.soname && (o.member || !l.optional) &&
    l.versions.all fun n => (versions o.bytes).any fun w => w.library.isNone && w.version == (sysvHash (letters n),letters n)

/-- The same for all libraries of the link. -/
def sameVersions (x : Inputs) (c : Case) : Bool :=
  let libraries := once (Short.libraries x)
  libraries.length == c.link.source.libraries.size && (libraries.zip c.link.source.libraries.toList).all fun (o,l) => versioned o l

end Short.Agree
