"""Build a small-import Lean module for checking the arithmetic certificate."""

from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent


def between(name, start, stop):
    source = (BASE / f'Unitary625{name}.lean').read_text(encoding='utf-8')
    return source[source.index(start):source.index(stop, source.index(start))].rstrip()


def numerical_definitions():
    return [
        between('Search', 'def subProds', '/-- A candidate'),
        between('Least', 'def composite', 'theorem prime_passes'),
        between('Least', 'def powerCandidates', 'theorem mem_powerCandidates'),
        between('Factors', 'def chooseDivisor', 'end Unitary625Search'),
        between('Fast', 'structure Totals', 'theorem smallTail_eq'),
        between('Fast', 'def possibilities', 'theorem least_mem_possibilities'),
        between('Fast', 'def fastAudit', 'theorem fast_sound'),
        between('Fast', 'def cutAudit', 'theorem combine'),
        between('Blocks', 'structure Row', 'theorem heavy_of_children'),
        between('Table', 'private def page0', 'end Unitary625Search'),
    ]


def write_numeric_module(folder):
    contents = ['import Std', 'namespace Unitary625Search',
                *numerical_definitions(), 'end Unitary625Search']
    (folder / 'Unitary625Core.lean').write_text(
        ('\n\n'.join(contents) + '\n').replace('ℕ', 'Nat'), encoding='utf-8')

    content = ['import Unitary625Core', 'namespace Unitary625Search',
               between('Fast', 'def heavyCases', 'def cutAudit'),
               between('Fast', 'theorem combine', 'end Unitary625Search'),
               between('Blocks', 'theorem heavy_of_children', 'end Unitary625Search'),
               'end Unitary625Search']
    (folder / 'Unitary625Glue.lean').write_text(
        ('\n\n'.join(content) + '\n').replace('ℕ', 'Nat'), encoding='utf-8')

def row_certificates(folder, size=7054):
    """Each theorem accounts for all rows in a contiguous range."""
    groups = []
    for lo in range(0, size, 64):
        name = f'Unitary625Rows{lo // 64:03d}'
        declarations = []
        for start in range(lo, min(lo + 64, size), 8):
            width = min(8, size - start)
            declarations.append(
                'set_option maxHeartbeats 0 in\n'
                f'theorem rows{start} : rangeOk {start} {width} = true := by decide +kernel')
        contents = ['import Unitary625Range', 'namespace Unitary625Search',
                    *declarations, 'end Unitary625Search']
        (folder / f'{name}.lean').write_text('\n\n'.join(contents)+'\n', encoding='utf-8')
        groups.append(name)
    commands = [
        'set -eu', 'cd "$(dirname "$0")"',
        'export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"',
        "for name in " + ' '.join(groups) + '; do',
        '  if test -f "$name.olean"; then continue; fi',
        '  lean -M2048 -j1 -o "$name.olean" "$name.lean"',
        '  echo "checked $name"', 'done',
    ]
    (folder / 'run-rows625.sh').write_text('\n'.join(commands)+'\n', encoding='utf-8', newline='\n')

def module_body(name):
    return (BASE / f'Unitary625{name}.lean').read_text(encoding='utf-8').split('\n', 1)[1].strip()


def balanced_proof(names):
    if len(names) == 1:
        return names[0]
    i = len(names) // 2
    return f'(range_join {balanced_proof(names[:i])} {balanced_proof(names[i:])})'


def certified_ranges(folder):
    names = sorted(folder.glob('Unitary625Rows*.lean'))
    step = 8
    size = 7054
    blocks = []
    for start in range(0, size, 64):
        refs = [f'rows{i}' for i in range(start, min(start+64, size), step)]
        blocks.append(f'theorem group{start} : rangeOk {start} {min(64, size-start)} = true :=\n  '
                      + balanced_proof(refs))
    whole = balanced_proof([f'group{x}' for x in range(0, size, 64)])
    proof = [
        'namespace Unitary625Search', *blocks,
        'theorem all_checks : rangeOk 0 7054 = true :=\n  ' + whole,
        'theorem root_check : fastAudit 42 (totals [79,157,313]) 3 = true := by\n'
        '  refine blocks_sound table 7054 ?_ (by decide) (by decide)\n'
        '  intro i hi\n  exact rangeOk_get all_checks i (Nat.zero_le i) hi',
        'end Unitary625Search',
    ]
    return names, '\n\n'.join(proof)


def assembly(folder):
    names, aggregate = certified_ranges(folder)
    imports = [f'import {f.stem}' for f in names]
    (folder / 'Unitary625Result.lean').write_text('\n'.join(['import Unitary625Glue', 'import Unitary625Join',
        *imports, '', aggregate, '', '#print axioms Unitary625Search.root_check', '']), encoding='utf-8')
    parent = 'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1'
    finish = ('theorem OMA.solution : '
              'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=\n'
              '  Unitary625Search.checked_step Unitary625Search.root_check')
    math = ['Search', 'Least', 'Audit', 'Factors', 'Fast', 'Blocks', 'Table', 'Range', 'Join', 'FastStep']
    single = [f'import {parent}', *(module_body(name) for name in math),
              *(f.read_text(encoding='utf-8').split('\n', 1)[1].strip() for f in names), aggregate, finish]
    (folder / 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean').write_text(
        '\n\n'.join(single)+'\n', encoding='utf-8', newline='\n')

    # The row files import only the arithmetic definitions.  Share exactly those
    # declarations with the mathematical proof when stitching compiled modules.
    source = '\n\n'.join(module_body(name) for name in ('Search', 'Least', 'Audit', 'Fast', 'FastStep'))
    for part in numerical_definitions():
        source = source.replace(part, '')
    source = source.replace(between('Fast', 'def heavyCases', 'def cutAudit'), '')
    source = source.replace(between('Fast', 'theorem combine', 'end Unitary625Search'), '')
    (folder / 'Unitary625Math.lean').write_text(
        f'import {parent}\nimport Unitary625Glue\n\n{source}\n', encoding='utf-8')
    (folder / 'Unitary625Solution.lean').write_text(
        'import Unitary625Math\nimport Unitary625Result\n\n'+finish+'\n\n#print axioms OMA.solution\n',
        encoding='utf-8')


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[2] == 'rows':
        row_certificates(Path(sys.argv[1]))
    elif len(sys.argv) > 2 and sys.argv[2] == 'assemble':
        assembly(Path(sys.argv[1]))
    else:
        write_numeric_module(Path(sys.argv[1]))
