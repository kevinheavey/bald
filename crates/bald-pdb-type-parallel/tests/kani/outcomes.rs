type Result<T> = std::result::Result<T, u8>;
trait Diagnostic<T> {
    fn with_context(self, message: impl FnOnce() -> String) -> Self;
}
impl<T> Diagnostic<T> for Result<T> {
    fn with_context(self, _message: impl FnOnce() -> String) -> Self {
        self
    }
}
enum Input<'a> {
    Server(()),
    Embedded(&'a [u8]),
}
struct Source<'a> {
    name: &'a str,
    input: Input<'a>,
    id: u8,
    state: u8,
}
struct SourceBuffers<'a>(&'a u8);
struct Buffers<'a> {
    sources: Vec<SourceBuffers<'a>>,
}
#[derive(Default)]
struct Scratch;

// Return unconstrained per-source parser outcomes. The production caller
// must decide whether the source permits fallback and which error wins.
fn parse_source<'a>(_: &Par, source: &'a Source<'a>, _: &mut Scratch, _: bool) -> Result<Option<SourceBuffers<'a>>> {
    match source.state {
        0 => Ok(Some(SourceBuffers(&source.id))),
        1 => Ok(None),
        _ => Err(source.id),
    }
}

use bald_pdb_type_giant as giant;
mod rayon {
    pub fn current_num_threads() -> usize {
        2
    }
}
struct Par([usize; 3]);
struct Tasks<'p, 'a>(&'p Par, &'a [Source<'a>]);
impl Par {
    fn iter<'a>(&self, sources: &'a [Source<'a>]) -> Tasks<'_, 'a> {
        Tasks(self, sources)
    }
}
impl<'a> Tasks<'_, 'a> {
    // Workers may finish in any order. Indexed collection yields results
    // in input order, including errors and unusable inputs.
    fn map_init_par<T>(
        self,
        init: impl Fn() -> Scratch,
        mut work: impl FnMut(&Par, &mut Scratch, &'a Source<'a>) -> T,
    ) -> impl Iterator<Item = T> {
        let mut scratch = init();
        let mut slots = [None, None, None];
        for at in self.0.0 {
            assert!(slots[at].is_none());
            slots[at] = Some(work(self.0, &mut scratch, &self.1[at]));
        }
        slots.into_iter().map(Option::unwrap)
    }
}

include!("../../src/outcomes.rs");

#[kani::proof]
#[kani::unwind(5)]
fn source_order_beats_worker_completion() {
    let order: [usize; 3] = kani::any();
    let [a, b, c] = order;
    kani::assume(a < 3 && b < 3 && c < 3 && a != b && b != c && a != c);
    let states: [u8; 3] = kani::any();
    let server = kani::any_where(|s: &usize| *s < 3);
    let sources = [0, 1, 2].map(|i| Source {
        name: "source",
        id: i as u8,
        state: states[i],
        input: if i == server { Input::Server(()) } else { Input::Embedded(&[4, 0, 0, 0]) },
    });
    let first_error = (0..3).find(|&i| i != server && states[i] >= 2);
    let all_ok = states == [0; 3];
    match Buffers::parse(&Par(order), &sources) {
        Err(id) => assert!(first_error == Some(id as usize)),
        Ok(None) => assert!(first_error.is_none() && !all_ok),
        Ok(Some(buffers)) => {
            assert!(all_ok && buffers.sources.len() == 3);
            for i in 0..3 {
                assert!(*buffers.sources[i].0 == i as u8);
            }
        }
    }
    kani::cover!(all_ok && a == 2 && b == 1 && c == 0, "reverse successful writes");
    kani::cover!(states == [2, 2, 2] && server == 1 && a == 2 && b == 1 && c == 0, "two competing errors");
    kani::cover!(states == [0, 2, 0] && server == 1, "type server error becomes fallback");
    kani::cover!(states == [1, 0, 2] && server == 1, "later error beats fallback");
}
