//! Puts the resources of several files into one directory. The proof that
//! none is lost is in `verification/aeneas/ResourceMerge.lean`.
#![expect(clippy::needless_range_loop, reason = "the Lean proof reads the loops by index")]

use crate::names::Name;
use crate::strings::merge_strings;
use crate::tree::{Leaf, Named, Typed, write};
use std::cmp::Ordering;

/// A resource of the input `source`.
pub struct Piece<'a> {
    pub typ: &'a Name,
    pub name: &'a Name,
    pub language: u32,
    pub data: &'a [u8],
    pub codepage: u32,
    pub source: usize,
}

/// What `piece` makes of each resource, by its input and its index there:
/// all of the first input, then of the next. `count` has their number, and
/// `total` is that of all.
pub fn gather<T>(
    inputs: usize,
    total: usize,
    count: impl Fn(usize) -> usize,
    piece: impl Fn(usize, usize) -> T,
) -> Vec<T> {
    let mut pieces = Vec::with_capacity(total);
    for input in 0..inputs {
        for index in 0..count(input) {
            pieces.push(piece(input, index));
        }
    }
    pieces
}

/// Whose rules decide about resources with the same key.
#[derive(Clone, Copy)]
pub struct Rules {
    pub gnu: bool,
    pub mingw: bool,
}

/// The resource that a key keeps. `joined` replaces its data if several
/// inputs have strings of one block.
struct Kept {
    first: usize,
    joined: Option<Vec<u8>>,
}

pub struct Merged {
    /// The directory, and the places in it that hold the address of data.
    pub tree: Option<(Vec<u8>, Vec<usize>)>,
    /// Pieces that lost against an earlier one, which comes second.
    pub clashes: Vec<(usize, usize)>,
    /// lld's MinGW mode allows one manifest beside the default. These are
    /// the first and the last if there are more.
    pub manifests: Option<(usize, usize)>,
}

fn units(a: &[u16], b: &[u16]) -> Ordering {
    let mut at = 0;
    while at < a.len() && at < b.len() {
        if a[at] != b[at] {
            return if a[at] < b[at] { Ordering::Less } else { Ordering::Greater };
        }
        at += 1;
    }
    numbers(a.len(), b.len())
}

fn numbers(a: usize, b: usize) -> Ordering {
    if a < b {
        Ordering::Less
    } else if a == b {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

/// Windows looks for an exact name with a binary search: strings by their
/// units, then numbers. So names that differ only in case stay apart. GNU ld
/// joins them under the first spelling and sorts them without case, which
/// can hide resources from `FindResource`.
fn by_name(a: &Name, b: &Name) -> Ordering {
    match a {
        Name::String(x) => match b {
            Name::String(y) => units(x, y),
            Name::Id(_) => Ordering::Less,
        },
        Name::Id(x) => match b {
            Name::String(_) => Ordering::Greater,
            Name::Id(y) => numbers(*x as usize, *y as usize),
        },
    }
}

fn by_key(a: &Piece<'_>, b: &Piece<'_>) -> Ordering {
    match by_name(a.typ, b.typ) {
        Ordering::Equal => match by_name(a.name, b.name) {
            Ordering::Equal => numbers(a.language as usize, b.language as usize),
            other @ (Ordering::Less | Ordering::Greater) => other,
        },
        other @ (Ordering::Less | Ordering::Greater) => other,
    }
}

fn is(name: &Name, number: u32) -> bool {
    match name {
        Name::String(_) => false,
        Name::Id(id) => *id == number,
    }
}

/// CREATEPROCESS_MANIFEST_RESOURCE_ID (1), of type RT_MANIFEST.
fn manifest(piece: &Piece<'_>) -> bool {
    is(piece.typ, 24) && is(piece.name, 1)
}

/// Whether there is a manifest with a language, in `source` or at all.
fn localized(pieces: &[Piece<'_>], source: Option<usize>) -> bool {
    for index in 0..pieces.len() {
        let piece = &pieces[index];
        let counts = match source {
            None => true,
            Some(source) => piece.source == source,
        };
        if counts && piece.language != 0 && manifest(piece) {
            return true;
        }
    }
    false
}

/// GNU ld leaves out the default manifests of inputs that have no other, if
/// some input has.
fn superseded(pieces: &[Piece<'_>], piece: &Piece<'_>) -> bool {
    piece.language == 0 && manifest(piece) && !localized(pieces, Some(piece.source))
}

fn chosen(pieces: &[Piece<'_>], rules: Rules) -> Vec<usize> {
    let drops = rules.gnu && localized(pieces, None);
    let mut order = Vec::with_capacity(pieces.len());
    for index in 0..pieces.len() {
        if !(drops && superseded(pieces, &pieces[index])) {
            order.push(index);
        }
    }
    order
}

/// What another resource with the key of `kept` changes. False if it clashes.
fn repeat(kept: &mut Kept, pieces: &[Piece<'_>], rules: Rules, piece: &Piece<'_>) -> bool {
    // GNU ld and lld's MinGW mode drop a repeated default manifest.
    if (rules.gnu || rules.mingw) && piece.language == 0 && manifest(piece) {
        return true;
    }
    if !rules.gnu || !is(piece.typ, 6) {
        return false;
    }
    let joined = match &kept.joined {
        Some(block) => merge_strings(block, piece.data),
        None => merge_strings(pieces[kept.first].data, piece.data),
    };
    match joined {
        None => false,
        Some(block) => {
            kept.joined = Some(block);
            true
        }
    }
}

fn follows(kept: &[Kept], pieces: &[Piece<'_>], piece: &Piece<'_>) -> bool {
    if kept.is_empty() {
        return false;
    }
    matches!(by_key(&pieces[kept[kept.len() - 1].first], piece), Ordering::Equal)
}

/// The first of each key. Pieces with one key are neighbors in `order`.
fn first_of_each(pieces: &[Piece<'_>], rules: Rules, order: &[usize], clashes: &mut Vec<(usize, usize)>) -> Vec<Kept> {
    let mut kept: Vec<Kept> = Vec::new();
    for index in 0..order.len() {
        let at = order[index];
        if !follows(&kept, pieces, &pieces[at]) {
            kept.push(Kept { first: at, joined: None });
        } else {
            let last = kept.len() - 1;
            if !repeat(&mut kept[last], pieces, rules, &pieces[at]) {
                clashes.push((at, kept[last].first));
            }
        }
    }
    kept
}

/// lld's cleanUpManifests: the default goes if the next is one too.
fn without_default(pieces: &[Piece<'_>], kept: Vec<Kept>) -> Vec<Kept> {
    let mut out = Vec::with_capacity(kept.len());
    let mut kept = kept;
    while let Some(last) = kept.pop() {
        let piece = &pieces[last.first];
        if !(piece.language == 0 && manifest(piece) && ends_with_manifest(pieces, &out)) {
            out.push(last);
        }
    }
    out.reverse();
    out
}

fn ends_with_manifest(pieces: &[Piece<'_>], kept: &[Kept]) -> bool {
    !kept.is_empty() && manifest(&pieces[kept[kept.len() - 1].first])
}

fn several_manifests(pieces: &[Piece<'_>], kept: &[Kept]) -> Option<(usize, usize)> {
    let mut found = None;
    for index in 0..kept.len() {
        let at = kept[index].first;
        if manifest(&pieces[at]) {
            found = match found {
                None => Some((at, at)),
                Some((first, _)) => Some((first, at)),
            };
        }
    }
    match found {
        Some((first, last)) if first != last => found,
        _ => None,
    }
}

/// The end of those from `at` that have its type, and its name if `named`.
fn run(pieces: &[Piece<'_>], kept: &[Kept], at: usize, named: bool) -> usize {
    let head = &pieces[kept[at].first];
    let mut end = at + 1;
    while end < kept.len() && alike(head, &pieces[kept[end].first], named) {
        end += 1;
    }
    end
}

fn alike(a: &Piece<'_>, b: &Piece<'_>, named: bool) -> bool {
    matches!(by_name(a.typ, b.typ), Ordering::Equal) && (!named || matches!(by_name(a.name, b.name), Ordering::Equal))
}

/// LLD writes strings in the order in which it meets them.
fn earliest(kept: &[Kept], at: usize, to: usize) -> usize {
    let mut least = kept[at].first;
    for index in at..to {
        if kept[index].first < least {
            least = kept[index].first;
        }
    }
    least
}

fn leaf<'a>(pieces: &[Piece<'a>], kept: &'a Kept) -> Leaf<'a> {
    let piece = &pieces[kept.first];
    let data = match &kept.joined {
        Some(block) => block,
        None => piece.data,
    };
    Leaf { language: piece.language, data, codepage: piece.codepage, order: kept.first }
}

fn leaves<'a>(pieces: &[Piece<'a>], kept: &'a [Kept], at: usize, to: usize) -> Vec<Leaf<'a>> {
    let mut leaves = Vec::with_capacity(to - at);
    for index in at..to {
        leaves.push(leaf(pieces, &kept[index]));
    }
    leaves
}

fn names<'a>(pieces: &[Piece<'a>], kept: &'a [Kept], from: usize, to: usize) -> Vec<Named<'a>> {
    let mut names = Vec::new();
    let mut at = from;
    while at < to {
        let end = run(pieces, kept, at, true);
        let order = earliest(kept, at, end);
        names.push(Named { name: pieces[kept[at].first].name, order, leaves: leaves(pieces, kept, at, end) });
        at = end;
    }
    names
}

fn types<'a>(pieces: &[Piece<'a>], kept: &'a [Kept]) -> Vec<Typed<'a>> {
    let mut types = Vec::new();
    let mut at = 0;
    while at < kept.len() {
        let end = run(pieces, kept, at, false);
        let order = earliest(kept, at, end);
        types.push(Typed { name: pieces[kept[at].first].typ, order, names: names(pieces, kept, at, end) });
        at = end;
    }
    types
}

/// Earlier pieces count before later ones with the same key.
pub fn merge(pieces: &[Piece<'_>], rules: Rules) -> Merged {
    let mut order = chosen(pieces, rules);
    order.sort_by(|&a, &b| by_key(&pieces[a], &pieces[b]));
    let mut clashes = Vec::new();
    let mut kept = first_of_each(pieces, rules, &order, &mut clashes);
    let mut manifests = None;
    if rules.mingw {
        kept = without_default(pieces, kept);
        manifests = several_manifests(pieces, &kept);
    }
    Merged { tree: write(&types(pieces, &kept), rules.gnu), clashes, manifests }
}
