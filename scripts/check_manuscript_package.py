#!/usr/bin/env python3
"""Replay the existing manifest and build manuscript packages at a pinned local Git ref.

No network, CI, submission or Agda invocation. Outputs are local build evidence,
not a mathematical, kernel or publication acceptance receipt.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile

PAPERS = 'Docs/papers'
HIST = PAPERS + '/drafts/PaperDraftWorkingFolder'
MANIFEST = PAPERS + '/generated'
GENERATOR = 'scripts/generate_paper_proof_manifest.py'
NAMES = ('core_papers_theorem_var_manifest', 'paper1_paper3_theorem_var_manifest')
STANDALONE = PAPERS + '/ResidualDirectionalArithmeticManuscript20261206.tex'
TEX = HIST + '/Paper1_Manuscript.tex'
BIB = HIST + '/Paper1_References.bib'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo-root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--ref', default='HEAD')
    parser.add_argument('--out-dir', type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=90)
    parser.add_argument('--manifest-only', action='store_true')
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error('--timeout must be positive')
    repo = args.repo_root.resolve()
    out = args.out_dir.resolve()
    out.mkdir(parents=True, exist_ok=False)
    stage = out / 'pinned-source'
    stage.mkdir()
    receipt = {'status': 'failed', 'kernel_accepted': False, 'submission': False,
               'stages': {}, 'inputs': {}}

    def git(*argv):
        return subprocess.run(['git', '-C', str(repo), *argv], check=True,
                              capture_output=True, timeout=args.timeout).stdout

    def run(name, cmd, cwd):
        log = out / (name + '.log')
        receipt['stages'][name] = 'running'
        try:
            with log.open('wb') as handle:
                subprocess.run(cmd, cwd=cwd, stdout=handle, stderr=subprocess.STDOUT,
                               check=True, timeout=args.timeout)
        except (OSError, subprocess.SubprocessError):
            receipt['stages'][name] = 'failed'
            raise
        receipt['stages'][name] = 'passed'

    def read(path):
        rel = PurePosixPath(path)
        if rel.is_absolute() or '..' in rel.parts or ':' in path:
            raise ValueError(f'unsafe source path: {path}')
        data = git('show', sha + ':' + path)
        target = stage / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        receipt['inputs'][path] = digest(data)
        return data

    def build(name, cwd, source):
        dest = out / name
        dest.mkdir()
        run(name, ['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error',
                   '-outdir=' + str(dest), source], cwd)
        stem = Path(source).stem
        pdf, log = dest / (stem + '.pdf'), dest / (stem + '.log')
        text = log.read_text(errors='replace')
        bad = re.findall(r'(?im)^.*(?:undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Missing character:|Rerun to get cross-references right).*$' , text)
        if bad or not pdf.is_file():
            receipt['stages'][name] = 'failed-log-review'
            raise RuntimeError(f'{name}: {bad or "missing PDF"}')
        receipt['stages'][name] = {'status': 'passed', 'pdf_sha256': digest(pdf.read_bytes()),
                                   'overfull_boxes': len(re.findall(r'Overfull \\hbox', text)),
                                   'warnings': [line for line in text.splitlines() if 'Warning:' in line]}

    try:
        sha = git('rev-parse', '--verify', args.ref + '^{commit}').decode().strip()
        receipt['commit'] = sha
        read(GENERATOR)
        canonical = json.loads(read(f'{MANIFEST}/{NAMES[0]}.json'))
        for path in sorted({row['agda_file'] for row in canonical['rows']}):
            read(path)
        expected = {}
        for name in NAMES:
            for ext in ('json', 'md', 'tsv'):
                filename = name + '.' + ext
                expected[filename] = read(f'{MANIFEST}/{filename}')
        generated = out / 'replayed-manifests'
        run('manifest-replay', [sys.executable, str(stage / GENERATOR), '--repo-root', str(stage),
                                '--out-dir', str(generated)], stage)
        mismatches = [name for name, data in expected.items()
                      if not (generated / name).is_file() or (generated / name).read_bytes() != data]
        if mismatches:
            receipt['stages']['manifest-replay'] = 'failed-byte-parity'
            raise RuntimeError('manifest byte mismatch: ' + ', '.join(mismatches))
        receipt['manifest_rows'] = len(canonical['rows'])
        receipt['manifest_files_matched'] = len(expected)
        if args.manifest_only:
            receipt['status'] = 'manifest-replay-passed-only'
            return 0
        read(STANDALONE)
        build('directional-pdf', stage, STANDALONE)
        source = read(TEX).decode('utf-8')
        bib = read(BIB)
        figures = sorted(set(re.findall(r'\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}', source)))
        flat = out / 'flattened-source'
        flat.mkdir()
        bundle = {'Paper1_References.bib': bib}
        flat_tex = source
        for path in figures:
            if not path.startswith(HIST + '/figures/'):
                raise RuntimeError('unexpected figure path: ' + path)
            data = read(path)
            flat_path = path.removeprefix(HIST + '/')
            bundle[flat_path] = data
            flat_tex = flat_tex.replace('{' + path + '}', '{' + flat_path + '}')
        old_bib = r'\bibliography{' + BIB.removesuffix('.bib') + '}'
        if flat_tex.count(old_bib) != 1:
            raise RuntimeError('unexpected bibliography path')
        flat_tex = flat_tex.replace(old_bib, r'\bibliography{Paper1_References}')
        bundle['Paper1_Manuscript.tex'] = flat_tex.encode('utf-8')
        for path, data in bundle.items():
            target = flat / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        build('historical-pdf', stage, TEX)
        build('flattened-pdf', flat, 'Paper1_Manuscript.tex')
        archive = out / 'paper1-source-review.tar.gz'
        with archive.open('wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode='w') as tar:
                for path, data in sorted(bundle.items()):
                    info = tarfile.TarInfo(path)
                    info.size, info.mode, info.mtime = len(data), 0o644, 0
                    tar.addfile(info, io.BytesIO(data))
        receipt['archive_sha256'] = digest(archive.read_bytes())
        receipt['archive_members'] = sorted(bundle)
        receipt['status'] = 'build-checks-passed-review-required'
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        receipt['error'] = str(exc)
        print(str(exc), file=sys.stderr)
        return 1
    finally:
        (out / 'build-receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    raise SystemExit(main())
