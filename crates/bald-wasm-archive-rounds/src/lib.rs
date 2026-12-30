//! The rounds in which archive resolution loads members.
#![forbid(unsafe_code)]
pub mod arrange;
pub mod meet;
pub mod offers;
pub mod state;

use anyhow::Result;
use bald_wasm_object::object::Object;
use hashbrown::HashMap;
use meet::Known;
use state::{Context, State};

/// What code generation did.
pub enum Generated<Done> {
    /// There was nothing to compile.
    Nothing,
    /// The inputs have changed.
    Again,
    Done(Done),
}

/// What archive resolution does in its rounds, which own the state. Each
/// step gets just what it can change: the proofs rely on that.
pub trait Steps<'a> {
    /// The order of the inputs, as wasm-ld would load them.
    type Order;
    type Done;
    /// Reject COMDAT groups of the objects from `processed` on that code
    /// generation has decided on.
    fn reject<'s>(&'s mut self, objects: &mut [Object<'a>], processed: usize)
    where
        'a: 's;
    /// The result, if no archive member can matter.
    fn direct(&mut self, state: &State<'a>) -> Result<Option<Self::Done>>;
    fn context(&self) -> Context<'_>;
    /// The next member that a name needs, if one does.
    fn choose<'s>(
        &'s mut self,
        known: &mut Known<'a>,
        stubs: &mut HashMap<String, Vec<String>>,
    ) -> Result<Option<usize>>
    where
        'a: 's;
    /// The object of a member, unless it is bitcode.
    fn load<'s>(
        &'s mut self,
        member: usize,
        objects: &[Object<'a>],
        active: &[bool],
        known: &mut Known<'a>,
    ) -> Result<Option<Object<'a>>>
    where
        'a: 's;
    /// Whether the link may need more names than it did.
    fn widen<'s>(&'s mut self, objects: &[Object<'a>], active: &[bool], known: &mut Known<'a>) -> bool
    where
        'a: 's;
    /// Compile the bitcode.
    fn generate<'s>(&'s mut self, state: &mut State<'a>) -> Result<Generated<Self::Done>>
    where
        'a: 's;
    /// Ask for the order of the inputs. There is none while it needs members
    /// that are not loaded.
    fn order(&mut self, state: &State<'a>) -> Result<Option<Self::Order>>;
    fn finish<'s>(&'s mut self, state: &mut State<'a>, order: Self::Order) -> Result<Self::Done>
    where
        'a: 's;
}

/// Go on until every member that the link needs is loaded.
pub fn rounds<'s, 'a: 's, S: Steps<'a>>(steps: &'s mut S, state: &mut State<'a>) -> Result<S::Done> {
    loop {
        steps.reject(&mut state.objects, state.processed);
        state.select();
        if let Some(done) = steps.direct(state)? {
            return Ok(done);
        }
        state.record(&steps.context())?;
        if let Some(member) = steps.choose(&mut state.known, &mut state.stubs)? {
            if let Some(object) = steps.load(member, &state.objects, &state.active, &mut state.known)? {
                state.load(member, object);
            }
        } else if !steps.widen(&state.objects, &state.active, &mut state.known) {
            match steps.generate(state)? {
                Generated::Nothing => {
                    if let Some(order) = steps.order(state)? {
                        return steps.finish(state, order);
                    }
                }
                Generated::Again => {}
                Generated::Done(done) => return Ok(done),
            }
        }
    }
}
