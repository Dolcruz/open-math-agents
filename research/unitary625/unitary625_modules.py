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


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[2] == 'rows':
        row_certificates(Path(sys.argv[1]))
    else:
        write_numeric_module(Path(sys.argv[1]))
