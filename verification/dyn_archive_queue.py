"""Extract seed filtering, admission and speculative archive worker decisions."""
import argparse
from copy import deepcopy
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_archive import branch, pins
from relr_encode_mir import ROOT, functions, check

DEST = Path(__file__).with_name('DynArchiveQueueMir.lean')
FILES = {'queue': ('definition_state', 'settled'), 'worklist': ('queue_file_seeds', 'keeps_seed'),
         'chosen': ('scan_pick', 'strong_before', 'admits', 'claim_name'),
         'speculate': ('claim_segment', 'drop_defined_earlier', 'speculate'),
         'table': ('raise_definition_shared', 'raise_definition', 'raise_definition_state'),
         'symbols': ('raise_with', 'raise_shared_definitions'),
         'seed-inputs': ('apply',)}
PINS = {'admits': '3d4856f30204b1716690ae40',
 'admits::promoted[0]: &Claim =': '2e44de6690b5bdcb404a6933',
 'admits::promoted[1]: &Definition =': '21a549c93ee4a1a8dcb6b6c7',
 'apply': '9173b55913c5e263f13633bd',
 'claim_name': '6656d529cbee84e8261bef11',
 'claim_name::promoted[0]: &Claim =': 'c3f78b9ae4c93e080547e49f',
 'claim_segment': 'c25a1ae2bbe3482c1ef2d453',
 'claim_segment::{closure#0}': '2ddf5b98c31f403c34dbb4bf',
 'claim_segment::{closure#1}': '008aba8c0363fe6d36c6a774',
 'claim_segment::{closure#2}': '07fa03fb55110c523f3f2a61',
 'claim_segment::{closure#2}::{closure#0}': '1472532b3b1424ec18277add',
 'claim_segment::{closure#3}': '5b971a3d0dc587d57531499d',
 'claim_segment::{closure#3}::{closure#0}': '327d629a82aca4925846a75a',
 'definition_state': '9a5fa9bb73109f2504ce16d3',
 'drop_defined_earlier': 'ebe6e9179f67c4d20d2ef566',
 'drop_defined_earlier::{closure#0}': '9ff04d8519b7e4d35f70bb94',
 'drop_defined_earlier::{closure#0}::{closure#0}': '907406dc0ca2b4455804a98b',
 'drop_defined_earlier::{closure#0}::{closure#0}::promoted[0]: &Definition =': '21a549c93ee4a1a8dcb6b6c7',
 'drop_defined_earlier::{closure#0}::{closure#1}': 'e8011ec46ad70b2f0c444a20',
 'drop_defined_earlier::{closure#1}': '6200b95b9582c8139e7dbaf5',
 'drop_defined_earlier::{closure#1}::{closure#0}': '25a71f09af5b7a953cb5083c',
 'drop_defined_earlier::{closure#2}': 'eb93bdaf314de378e9cb54bb',
 'drop_defined_earlier::{closure#2}::{closure#0}': '25a71f09af5b7a953cb5083c',
 'drop_defined_earlier::{closure#3}': '27c8e9dcfbd69fc00f4ca48a',
 'drop_defined_earlier::{closure#3}::{closure#0}': '198ce5221032d986257411a7',
 'drop_defined_earlier::{closure#3}::{closure#0}::{closure#0}': 'ed28c4bf3be88d75d5d00d2d',
 'drop_defined_earlier::{closure#3}::{closure#1}': '3b053e3ad562a065a930f89c',
 'keeps_seed': '82b65909f080e177a1ea7981',
 'keeps_seed::promoted[0]: &bald_resolve_lazy_table::Definition =': '21a549c93ee4a1a8dcb6b6c7',
 'keeps_seed::promoted[1]: &bald_resolve_lazy_table::Definition =': '1fe022100c74e49ac42610a4',
 'keeps_seed::promoted[2]: &bald_resolve_lazy_table::Definition =': '21a549c93ee4a1a8dcb6b6c7',
 'queue_file_seeds': 'dfbadd0f90e5895c9a15d7e7',
 'queue_file_seeds::{closure#0}': 'dda97f24fdb754a5b7788ef0',
 'queue_file_seeds::{closure#1}': '16271e47476fe891bed6c882',
 'queue_file_seeds::{closure#2}': 'f73c9fa6f0167c3d3a4eafa5',
 'queue_file_seeds::{closure#2}::{closure#0}': 'c2a0d11a6d38a36aeff6a378',
 'queue_file_seeds::{closure#2}::{closure#1}': '453691ac2dc8346c6c303532',
 'queue_file_seeds::{closure#2}::{closure#1}::promoted[0]: &bald_resolve_lazy_table::Definition =': '10c4383b87217bb5f2b2f579',
 'queue_file_seeds::{closure#2}::{closure#1}::{closure#0}': '0329db542980c93ab7415495',
 'queue_file_seeds::{closure#3}': '91da39d47368129c6fe1da59',
 'raise_definition_shared': '6ae8f16b0b6ba8c65259821a',
 'raise_shared_definitions': 'd74bbb473c0a5924b82930dd',
 'raise_shared_definitions::{closure#0}': '971471bb3c05a3945ff8c01a',
 'raise_definition': '516bc59e8acde9d4ad5a1abb',
 'raise_definition_state': '64f69e0149f5413766e5e21f',
 'raise_with': 'e56b76d61d4fe20290d3108f',
 'raise_with::{closure#0}': 'eff3886cba861f11c5384aca',
 'scan_pick': 'd44a54ac6952e4e4fdcdeadc',
 'settled': '91b14150feb040194b58197d',
 'speculate': '3b9649f2faccfadbffb9c556',
 'speculate::{closure#0}': '24dfe2843d3119b52713df64',
 'speculate::{closure#1}': '77217b856b7edd0440d91776',
 'speculate::{closure#1}::{closure#0}': '705f086060a975906ae7908b',
 'speculate::{closure#1}::{closure#1}': 'd187805d99e7cf7de98f47ae',
 'speculate::{closure#1}::{closure#1}::{closure#0}': '3ede022bc93bc974b07cc657',
 'speculate::{closure#2}': 'f6d9478686bd99bdfa2048db',
 'speculate::{closure#3}': '93a56e2a19ddafd8126f2bcc',
 'strong_before': '652b8520708888cc1c925499',
 'strong_before::{closure#0}': '9d8045acbd2e6b0d1c89a5fb'}


def read(tmp):
    result = {}
    for crate, names in FILES.items():
        for h, g in functions((tmp / f'aq-{crate}.mir').read_text()).items():
            f = re.sub(r'^(?:fn|const) (<impl at .+?>::)?', '', h.split('(')[0])
            if f.split('::')[0] in names:
                check(f not in result, f)
                result[f] = g
    return result


def atomic(gs):
    # Only Real can use a conditional store in a shared segment.
    worker = [stmt for name, g in gs.items() if name.startswith('speculate::')
              for block in g.values() for stmt in block if ' = raise_' in stmt]
    check(len(worker) == 1 and ' = raise_shared_definitions(' in worker[0], 'speculative writer')
    check("raise_with::<'_, true," in gs['raise_shared_definitions'][0][0], 'shared mode')
    g = gs['raise_with']
    check(g[24][-1] == 'switchInt(const SHARED) -> [0: bb30, otherwise: bb25]', 'shared branch')
    check(g[25] == ['_35 = discriminant(_26)', 'switchInt(move _35) -> [3: bb27, otherwise: bb26]'],
          'maximum definition discriminator')
    check(g[26] == ['_34 = const false', 'goto -> bb28'] and g[27] == ['_34 = const true', 'goto -> bb28'],
          'maximum definition predicate')
    check(g[28][-1] == 'switchInt(move _34) -> [0: bb29, otherwise: bb30]', 'maximum writer selection')
    check('::raise_definition_shared(' in g[29][-1] and '::raise_definition(' in g[30][-1],
          'worker definition writers')
    for pc in (1, 7):
        check(' = raise_definition_state(' in gs['raise_definition'][pc][-1], 'maximum alias publication')
    strong = gs['raise_definition_state']
    check('Atomic::<u8>::load(' in strong[0][-1] and '_5 = Gt(copy _6, copy _3)' in strong[1]
          and strong[1][-1] == 'switchInt(move _5) -> [0: bb3, otherwise: bb2]'
          and 'Atomic::<u8>::store(copy _1, copy _8,' in strong[2][-1], 'maximum conditional store')
    for f, pc in [('raise_definition_shared', 1), ('raise_definition_shared', 7), ('apply', 0)]:
        check('Atomic::<u8>::fetch_max(' in gs[f][pc][-1], 'atomic maximum required')


def projection(gs):
    atomic(gs)
    def emit(f, start, cond, leaves):
        return branch(gs[f], start, cond, leaves)

    state = emit('definition_state', 0, {'_3':'hidden','_4':'upgrade','_5':'lld'}, {5:'regular',6:'merged'})
    settled = emit('settled', 1, {'_4':'blocked','_5':'shadow','_8':'late','_9':'expr'},
                   {5:'true',9:'false',8:'hasDef'})
    keeps = emit('keeps_seed', 0, {'_3':'hidden','_9':'upgrade'},
                 {1:'regular == 0',5:'state != 3',6:'state == 0'})
    seed = emit('queue_file_seeds::{closure#2}::{closure#1}', 8,
                {'_14':'held','_15':'expr','_16':'kept','_17':'hidden','_18':'isCommon','_23':'reopen',
                 '_28':'shadow','_33':'dso','_34':'expr','_35':'lld'}, {24:'false',29:'true',28:'!conditional'})
    before = emit('strong_before', 3, {'_5':'before','_12':'lld'}, {4:'true',7:'false',8:'shared'})
    pick = emit('scan_pick', 0, {'_4':'upgrade','_5':'multi'}, {4:'false',6:'!first'})
    admit = emit('admits', 8, {'_15':'upgrade','_16':'multi','_27':'same','_32':'wasLld'},
                 {12:'true',16:'true',20:'false',21:'!scan'})
    tentative = emit('claim_segment::{closure#0}', 2, {'_7':'settled'}, {3:'false',5:'!live'})
    take = emit('claim_segment::{closure#3}', 2, {'_8':'taken','_11':'allowed'}, {6:'true',7:'false'})
    earlier = gs['drop_defined_earlier::{closure#3}::{closure#0}::{closure#0}'][0][-2]
    cmp = {'Gt':'>', 'Ge':'≥'}[re.fullmatch(r'_0 = (\w+)\(copy _3, move _4\)', earlier)[1]]
    return f"""-- Generated from the production archive queue and worker MIR.
import DynArchive

namespace Relr.Dynamic.Archive.Queue.Mir

def merge (hidden upgrade lld : Bool) (regular merged : Nat) := {state}
def settled (blocked shadow late expr hasDef : Bool) := {settled}
def keeps (hidden upgrade : Bool) (regular state : Nat) := {keeps}
def seed (held expr kept hidden isCommon reopen shadow dso lld conditional : Bool) :=
  {seed}
def prior (before lld shared : Bool) := {before}
def scan (upgrade multi first : Bool) := {pick}
def admits (upgrade multi same wasLld scan : Bool) := {admit}
def tentative (settled live : Bool) := {tentative}
def claim (taken allowed : Bool) := {take}
def retain (definer position : Nat) := decide (definer {cmp} position)
def publish (a b : Nat) := max a b

end Relr.Dynamic.Archive.Queue.Mir
"""


def run(generate):
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        for crate in FILES:
            package = 'bald-resolve-lazy-table' if crate == 'table' else 'bald-resolve-extract-'+crate
            subprocess.run(['cargo', 'rustc', '--locked', '-p', package, '--lib', '--',
                            '--emit=mir='+str(tmp/f'aq-{crate}.mir')], cwd=ROOT, check=True)
        gs = read(tmp)
    check(pins(gs) == PINS, 'changed archive queue MIR')
    text = projection(gs)
    if generate:
        DEST.write_text(text)
        return
    check(text == DEST.read_text(), 'stale queue decisions')
    edits = 0
    for f, pc, old, new in [
            ('raise_shared_definitions', 0, 'true', 'false'),
            ('raise_with', 24, 'otherwise: bb25', 'otherwise: bb30'),
            ('raise_with', 25, '3: bb27', '2: bb27'),
            ('raise_with', 28, 'otherwise: bb30', 'otherwise: bb29'),
            ('raise_definition_state', 1, 'Gt(', 'Lt('),
            ('raise_definition_state', 2, 'copy _8', 'copy _3'),
            ('raise_definition_shared', 1, 'fetch_max', 'store'),
            ('raise_definition_shared', 7, 'fetch_max', 'store'),
            ('apply', 0, 'fetch_max', 'store')]:
        mutant = deepcopy(gs)
        mutant[f][pc] = [line.replace(old,new) for line in mutant[f][pc]]
        try:
            atomic(mutant)
        except ValueError:
            edits += 1
        else:
            raise ValueError(f'worker mutation escaped at {f} bb{pc}')
    print(f'Archive queue checked {len(gs)} MIR graphs, rejected {edits} atomic publication changes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--generate', action='store_true')
    mode.add_argument('--native', action='store_true')
    args = parser.parse_args()
    if args.native:
        subprocess.run(['cargo', 'test', '--locked', '-p', 'bald-resolve-extract-drain',
                        '--test', 'equivalence'], cwd=ROOT, check=True)
    else:
        run(args.generate)
