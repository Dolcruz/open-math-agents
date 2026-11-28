"""Verify contiguous certificate ranges in fresh Lean kernels, preserving each checked range."""

import os
from pathlib import Path
import subprocess
import sys


def replay(folder, lean):
    environment = dict(os.environ, LEAN_PATH=str(folder))

    def compile_file(name, code):
        source = folder / f'{name}.lean'
        output = folder / f'{name}.olean'
        if output.is_file():
            return None
        source.write_text(code, encoding='utf-8')
        result = subprocess.run(
            [lean, '-M2048', '-j1', '-o', output.name, source.name], cwd=folder,
            env=environment, text=True, encoding='utf-8', errors='replace', capture_output=True)
        return result.stdout + result.stderr if result.returncode else None

    def check(lo, width, theorem):
        name = 'Unitary625Part' + theorem
        base = 'import Unitary625Join\nimport Unitary625Strict\n'
        start = '\nnamespace Unitary625Search\n'
        statement = f'theorem {theorem} : rangeOk {lo} {width} = true :='
        end = '\nend Unitary625Search\n'
        code = (base + start + 'set_option maxHeartbeats 0 in\n' + statement
                + f' by\n  rw [← valueRange_eq {lo} {width}]\n  decide +kernel\n' + end)
        divided = (folder / f'{name}L.olean').is_file()
        error = 'excessive memory consumption' if divided else compile_file(name, code)
        if error is None:
            return name
        if 'excessive memory consumption' not in error or width < 2:
            raise RuntimeError(f'{name}: {error}')
        a = width // 2
        print(f'Dividing rows {lo}..{lo+width-1}', flush=True)
        left = check(lo, a, theorem+'L')
        right = check(lo+a, width-a, theorem+'R')
        code = base + f'import {left}\nimport {right}\n' + start + statement + (
            f' @range_join {lo} {a} {width-a} {theorem}L {theorem}R\n' + end)
        error = compile_file(name, code)
        if error:
            raise RuntimeError(error)
        return name

    for lo in range(0, 7054, 64):
        name = f'Unitary625Rows{lo//64:03d}'
        if (folder / f'{name}.olean').is_file():
            continue
        imports = []
        for start in range(lo, min(lo+64, 7054), 8):
            imports.append('import '+check(start, min(8, 7054-start), f'rows{start}'))
        error = compile_file(name, '\n'.join(imports)+'\n')
        if error:
            raise RuntimeError(error)
        print('Checked', name, flush=True)


if __name__ == '__main__':
    replay(Path(sys.argv[1]).resolve(), sys.argv[2])
